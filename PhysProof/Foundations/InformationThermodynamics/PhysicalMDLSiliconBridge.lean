import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Foundations.InformationThermodynamics.LandauerSiliconBridge
import PhysProof.Foundations.InformationThermodynamics.PhysicalDescriptionLength
import PhysProof.Foundations.AlgorithmicInfo.AsymptoticTwoPartMDL
import PhysProofSoC.LandauerTile
import Mathlib.Data.Fintype.BigOperators

/-! Physical MDL-to-Silicon Vertical Bridge — Couples PP-0246 and C_twoPart_TR to LandauerTile. -/

set_option linter.style.longLine false

namespace PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge

open Finset
open PhysProof.InformationTheory PhysProof.Interpretability
open PhysProof.CanonicalFeedback
open PhysProof.LandauerErasure
open PhysProof.LandauerSiliconBridge
open PhysProof.InformationThermodynamics.PhysicalDescriptionLength
open PhysProof.AlgorithmicInfo.AsymptoticTwoPartMDL
open PhysProof.InformationTheory.VariationalMDL
open PhysProofSoC.LandauerTile
open scoped BigOperators

def natMin (a b : ℕ) : ℕ :=
  match a with
  | 0 => 0
  | a' + 1 =>
    match b with
    | 0 => 0
    | b' + 1 => natMin a' b' + 1

theorem natAddLeRight {a b : ℕ} (h : a ≤ b) : ∀ (c : ℕ), a + c ≤ b + c
  | 0 => h
  | c + 1 => Nat.succ_le_succ (natAddLeRight h c)

theorem natAddLeLeft (a : ℕ) {c d : ℕ} (h : c ≤ d) : a + c ≤ a + d := by
  induction h with
  | refl => exact Nat.le.refl
  | step _ ih => exact Nat.le.step ih

theorem natAddLeAdd {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  Nat.le_trans (natAddLeRight hab c) (natAddLeLeft b hcd)

def listBitErasures (a b : List Bool) : ℕ :=
  match a with
  | [] => 0
  | x :: xs =>
    match b with
    | [] => 0
    | y :: ys =>
      match x with
      | true =>
        match y with
        | false => listBitErasures xs ys + 1
        | true => listBitErasures xs ys
      | false => listBitErasures xs ys

def listBitToggles (a b : List Bool) : ℕ :=
  match a with
  | [] => 0
  | x :: xs =>
    match b with
    | [] => 0
    | y :: ys =>
      match x with
      | true =>
        match y with
        | false => listBitToggles xs ys + 1
        | true => listBitToggles xs ys
      | false =>
        match y with
        | true => listBitToggles xs ys + 1
        | false => listBitToggles xs ys

theorem listBitErasures_le_toggles (a b : List Bool) :
    listBitErasures a b ≤ listBitToggles a b :=
  match a with
  | [] => Nat.le.refl
  | x :: xs =>
    match b with
    | [] => Nat.le.refl
    | y :: ys =>
      match x with
      | true =>
        match y with
        | false => Nat.succ_le_succ (listBitErasures_le_toggles xs ys)
        | true => listBitErasures_le_toggles xs ys
      | false =>
        match y with
        | true => Nat.le.step (listBitErasures_le_toggles xs ys)
        | false => listBitErasures_le_toggles xs ys

theorem listBitToggles_le_min_length (a b : List Bool) :
    listBitToggles a b ≤ natMin a.length b.length :=
  match a with
  | [] => Nat.le.refl
  | x :: xs =>
    match b with
    | [] => Nat.le.refl
    | y :: ys =>
      match x with
      | true =>
        match y with
        | false => Nat.succ_le_succ (listBitToggles_le_min_length xs ys)
        | true => Nat.le.step (listBitToggles_le_min_length xs ys)
      | false =>
        match y with
        | true => Nat.succ_le_succ (listBitToggles_le_min_length xs ys)
        | false => Nat.le.step (listBitToggles_le_min_length xs ys)

theorem listBitErasures_idle (xs : List Bool) :
    listBitErasures xs xs = 0 :=
  match xs with
  | [] => rfl
  | x :: rest =>
    match x with
    | true => listBitErasures_idle rest
    | false => listBitErasures_idle rest

def bankListErasures : List (List Bool × List Bool) → ℕ
  | [] => 0
  | (a, b) :: rest => listBitErasures a b + bankListErasures rest

def bankListToggles : List (List Bool × List Bool) → ℕ
  | [] => 0
  | (a, b) :: rest => listBitToggles a b + bankListToggles rest

def bankListBitCapacity : List (List Bool × List Bool) → ℕ
  | [] => 0
  | (a, b) :: rest => natMin a.length b.length + bankListBitCapacity rest

def idleBank : List (List Bool) → List (List Bool × List Bool)
  | [] => []
  | w :: rest => (w, w) :: idleBank rest

theorem bankListErasures_le_toggles : ∀ (bank : List (List Bool × List Bool)),
    bankListErasures bank ≤ bankListToggles bank
  | [] => Nat.le.refl
  | (a, b) :: rest =>
      natAddLeAdd (listBitErasures_le_toggles a b) (bankListErasures_le_toggles rest)

theorem bankListToggles_le_capacity : ∀ (bank : List (List Bool × List Bool)),
    bankListToggles bank ≤ bankListBitCapacity bank
  | [] => Nat.le.refl
  | (a, b) :: rest =>
      natAddLeAdd (listBitToggles_le_min_length a b) (bankListToggles_le_capacity rest)

theorem bankListErasures_idle : ∀ (regs : List (List Bool)),
    bankListErasures (idleBank regs) = 0
  | [] => rfl
  | w :: rest => by
    change listBitErasures w w + bankListErasures (idleBank rest) = 0
    rw [listBitErasures_idle w, bankListErasures_idle rest]

def replicateBool (n : ℕ) (b : Bool) : List Bool :=
  match n with
  | 0 => []
  | k + 1 => b :: replicateBool k b

def zeroizeByte64Old : List Bool :=
  replicateBool 56 false ++ replicateBool 8 true

def zeroizeByte64New : List Bool :=
  replicateBool 64 false

theorem zeroizeByte64_cic0_witness :
    listBitErasures zeroizeByte64Old zeroizeByte64New = 8 ∧
    listBitToggles zeroizeByte64Old zeroizeByte64New = 8 ∧
    natMin zeroizeByte64Old.length zeroizeByte64New.length = 64 :=
  ⟨rfl, rfl, rfl⟩

theorem hardware_encoder_erasure_envelope_cic0 (bank : List (List Bool × List Bool))
    (idleRegs : List (List Bool)) :
    bankListErasures bank ≤ bankListToggles bank ∧
    bankListToggles bank ≤ bankListBitCapacity bank ∧
    bankListErasures (idleBank idleRegs) = 0 :=
  ⟨bankListErasures_le_toggles bank, bankListToggles_le_capacity bank, bankListErasures_idle idleRegs⟩

assert_zero_axioms listBitErasures_le_toggles
assert_zero_axioms listBitToggles_le_min_length
assert_zero_axioms listBitErasures_idle
assert_zero_axioms bankListErasures_le_toggles
assert_zero_axioms bankListToggles_le_capacity
assert_zero_axioms bankListErasures_idle
assert_zero_axioms zeroizeByte64_cic0_witness
assert_zero_axioms hardware_encoder_erasure_envelope_cic0

def bitVec64ToBitsPrefix (k : ℕ) (x : BitVec 64) : List Bool :=
  match k with
  | 0 => []
  | j + 1 => x.getLsbD j :: bitVec64ToBitsPrefix j x

def bitVec64ToBits (x : BitVec 64) : List Bool :=
  bitVec64ToBitsPrefix 64 x

theorem bitVec64ToBitsPrefix_length (k : ℕ) (x : BitVec 64) :
    (bitVec64ToBitsPrefix k x).length = k := by
  induction k with
  | zero => rfl
  | succ j ih => simp [bitVec64ToBitsPrefix, ih]

theorem bitVec64ToBits_length (x : BitVec 64) :
    (bitVec64ToBits x).length = 64 :=
  bitVec64ToBitsPrefix_length 64 x

theorem natMin_self (n : ℕ) : natMin n n = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natMin, ih]

theorem listBitErasures_bitVec64ToBitsPrefix (k : ℕ) (hk : k ≤ 64) (old new : BitVec 64) :
    listBitErasures (bitVec64ToBitsPrefix k old) (bitVec64ToBitsPrefix k new) =
      popcountPrefix k (old &&& ~~~new) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hj : j < 64 := hk
    have ih' := ih (Nat.le_of_lt hj)
    simp only [bitVec64ToBitsPrefix, listBitErasures, popcountPrefix, BitVec.getLsbD_and,
      BitVec.getLsbD_not, hj, decide_true, Bool.true_and]
    cases old.getLsbD j <;> cases new.getLsbD j <;> simp [ih']

theorem listBitToggles_bitVec64ToBitsPrefix (k : ℕ) (hk : k ≤ 64) (old new : BitVec 64) :
    listBitToggles (bitVec64ToBitsPrefix k old) (bitVec64ToBitsPrefix k new) =
      popcountPrefix k (old ^^^ new) := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hj : j < 64 := hk
    have ih' := ih (Nat.le_of_lt hj)
    simp only [bitVec64ToBitsPrefix, listBitToggles, popcountPrefix, BitVec.getLsbD_xor]
    cases old.getLsbD j <;> cases new.getLsbD j <;> simp [ih']

theorem listBitErasures_bitVec64ToBits (old new : BitVec 64) :
    listBitErasures (bitVec64ToBits old) (bitVec64ToBits new) = bitErasures old new :=
  listBitErasures_bitVec64ToBitsPrefix 64 le_rfl old new

theorem listBitToggles_bitVec64ToBits (old new : BitVec 64) :
    listBitToggles (bitVec64ToBits old) (bitVec64ToBits new) = bitToggles old new :=
  listBitToggles_bitVec64ToBitsPrefix 64 le_rfl old new

theorem bitVec64ToBits_zeroizeByte :
    bitVec64ToBits 0x00000000000000FF#64 = zeroizeByte64Old ∧
    bitVec64ToBits 0#64 = zeroizeByte64New := by
  constructor <;> decide

structure EncoderHardwareTrace (vocabSize R_t R_s : ℕ) where
  oldReg : Fin (R_t + 2) → Fin (vocabSize + R_s + 3) → BitVec 64
  newReg : Fin (R_t + 2) → Fin (vocabSize + R_s + 3) → BitVec 64

def traceToBankList {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) : List (List Bool × List Bool) :=
  ((List.finRange (R_t + 2)).map fun l =>
    (List.finRange (vocabSize + R_s + 3)).map fun r =>
      (bitVec64ToBits (T.oldReg l r), bitVec64ToBits (T.newReg l r))).flatten

def traceTotalBitErasures {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) : ℕ :=
  ∑ l : Fin (R_t + 2), ∑ r : Fin (vocabSize + R_s + 3),
    bitErasures (T.oldReg l r) (T.newReg l r)

def traceTotalBitToggles {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) : ℕ :=
  ∑ l : Fin (R_t + 2), ∑ r : Fin (vocabSize + R_s + 3),
    bitToggles (T.oldReg l r) (T.newReg l r)

private theorem bankListErasures_append (xs ys : List (List Bool × List Bool)) :
    bankListErasures (xs ++ ys) = bankListErasures xs + bankListErasures ys := by
  induction xs with
  | nil => simp [bankListErasures]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [bankListErasures, ih, Nat.add_assoc]

private theorem bankListToggles_append (xs ys : List (List Bool × List Bool)) :
    bankListToggles (xs ++ ys) = bankListToggles xs + bankListToggles ys := by
  induction xs with
  | nil => simp [bankListToggles]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [bankListToggles, ih, Nat.add_assoc]

private theorem bankListBitCapacity_append (xs ys : List (List Bool × List Bool)) :
    bankListBitCapacity (xs ++ ys) = bankListBitCapacity xs + bankListBitCapacity ys := by
  induction xs with
  | nil => simp [bankListBitCapacity]
  | cons p rest ih =>
    rcases p with ⟨a, b⟩
    simp [bankListBitCapacity, ih, Nat.add_assoc]

private theorem bankListErasures_flatten (ls : List (List (List Bool × List Bool))) :
    bankListErasures ls.flatten = (ls.map bankListErasures).sum := by
  induction ls with
  | nil => rfl
  | cons x rest ih => simp [List.flatten, bankListErasures_append, ih]

private theorem bankListToggles_flatten (ls : List (List (List Bool × List Bool))) :
    bankListToggles ls.flatten = (ls.map bankListToggles).sum := by
  induction ls with
  | nil => rfl
  | cons x rest ih => simp [List.flatten, bankListToggles_append, ih]

private theorem bankListBitCapacity_flatten (ls : List (List (List Bool × List Bool))) :
    bankListBitCapacity ls.flatten = (ls.map bankListBitCapacity).sum := by
  induction ls with
  | nil => rfl
  | cons x rest ih => simp [List.flatten, bankListBitCapacity_append, ih]

private theorem bankListErasures_map {α : Type*} (l : List α) (f : α → List Bool × List Bool) :
    bankListErasures (l.map f) = (l.map fun x => listBitErasures (f x).1 (f x).2).sum := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [bankListErasures, ih]

private theorem bankListToggles_map {α : Type*} (l : List α) (f : α → List Bool × List Bool) :
    bankListToggles (l.map f) = (l.map fun x => listBitToggles (f x).1 (f x).2).sum := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [bankListToggles, ih]

private theorem bankListBitCapacity_map {α : Type*} (l : List α) (f : α → List Bool × List Bool) :
    bankListBitCapacity (l.map f) =
      (l.map fun x => natMin (f x).1.length (f x).2.length).sum := by
  induction l with
  | nil => rfl
  | cons x rest ih => simp [bankListBitCapacity, ih]

theorem bankListErasures_traceToBankList {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) :
    bankListErasures (traceToBankList T) = traceTotalBitErasures T := by
  unfold traceToBankList traceTotalBitErasures
  rw [bankListErasures_flatten, List.map_map]
  simp only [Function.comp_def, bankListErasures_map, listBitErasures_bitVec64ToBits]
  simp only [← Fin.sum_univ_def]

theorem bankListToggles_traceToBankList {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) :
    bankListToggles (traceToBankList T) = traceTotalBitToggles T := by
  unfold traceToBankList traceTotalBitToggles
  rw [bankListToggles_flatten, List.map_map]
  simp only [Function.comp_def, bankListToggles_map, listBitToggles_bitVec64ToBits]
  simp only [← Fin.sum_univ_def]

theorem bankListBitCapacity_traceToBankList {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) :
    bankListBitCapacity (traceToBankList T) = 64 * ((R_t + 2) * (vocabSize + R_s + 3)) := by
  unfold traceToBankList
  rw [bankListBitCapacity_flatten, List.map_map]
  simp only [Function.comp_def, bankListBitCapacity_map, bitVec64ToBits_length, natMin_self]
  simp only [← Fin.sum_univ_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  ring

noncomputable def traceHardwareBathHeat {B : Type} [Fintype B] {vocabSize R_t R_s : ℕ}
    (E : B → ℝ)
    (U : Fin (R_t + 2) → Fin (vocabSize + R_s + 3) → Fin 64 → (Bool × B) ≃ (Bool × B))
    (T : EncoderHardwareTrace vocabSize R_t R_s) (q : FinDist B) : ℝ :=
  ∑ l : Fin (R_t + 2), ∑ r : Fin (vocabSize + R_s + 3),
    registerBathHeat E (U l r) (T.oldReg l r) (T.newReg l r) q

theorem traceTotalBitErasures_le_toggles_le_capacity {vocabSize R_t R_s : ℕ}
    (T : EncoderHardwareTrace vocabSize R_t R_s) :
    traceTotalBitErasures T ≤ traceTotalBitToggles T ∧
    traceTotalBitToggles T ≤ 64 * ((R_t + 2) * (vocabSize + R_s + 3)) := by
  rw [← bankListErasures_traceToBankList T, ← bankListToggles_traceToBankList T,
    ← bankListBitCapacity_traceToBankList T]
  exact ⟨bankListErasures_le_toggles (traceToBankList T),
    bankListToggles_le_capacity (traceToBankList T)⟩

theorem log_two_sub_binEntropy_nonneg (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    0 ≤ Real.log 2 - Real.binEntropy ε := by
  have hε' : ε ≤ (2⁻¹ : ℝ) := by linarith
  have h1 : Real.binEntropy ε ≤ Real.binEntropy (2⁻¹ : ℝ) :=
    Real.binEntropy_strictMonoOn.monotoneOn
      ⟨hε0.le, hε'⟩ ⟨by norm_num, le_rfl⟩ hε'
  have h2 : Real.binEntropy (2⁻¹ : ℝ) = Real.log 2 :=
    Real.binEntropy_eq_log_two.mpr rfl
  linarith

theorem overwriteErasureFloor_nonneg (P : PhysicalEncoderThermoSpec)
    (nErase : ℕ) (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2) :
    0 ≤ overwriteErasureFloor P nErase ε := by
  unfold overwriteErasureFloor
  exact mul_nonneg (Nat.cast_nonneg nErase)
    (mul_nonneg (mul_pos P.hkB P.htemp).le (log_two_sub_binEntropy_nonneg ε hε0 hε))

theorem trace_hardware_landauer_heat_bound {B : Type} [Fintype B] [Nonempty B]
    {vocabSize R_t R_s : ℕ}
    (β : ℝ) (E : B → ℝ)
    (T : EncoderHardwareTrace vocabSize R_t R_s)
    (U : Fin (R_t + 2) → Fin (vocabSize + R_s + 3) → Fin 64 → (Bool × B) ≃ (Bool × B))
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hIdle : ∀ l r (i : Fin 64),
      i ∉ erasedLanes (T.oldReg l r) (T.newReg l r) → U l r i = Equiv.refl (Bool × B))
    (hErr : ∀ l r, ∀ i ∈ erasedLanes (T.oldReg l r) (T.newReg l r),
      erasureError (U l r i) fairCoin (gibbs β E) ≤ ε) :
    0 ≤ (traceTotalBitErasures T : ℝ) * (Real.log 2 - Real.binEntropy ε) ∧
    (traceTotalBitErasures T : ℝ) * (Real.log 2 - Real.binEntropy ε) ≤
      β * traceHardwareBathHeat E U T (gibbs β E) := by
  constructor
  · exact mul_nonneg (Nat.cast_nonneg _) (log_two_sub_binEntropy_nonneg ε hε0 hε)
  · unfold traceTotalBitErasures traceHardwareBathHeat
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ => ?_
    exact register_landauer_erasure_bound β E (T.oldReg l r) (T.newReg l r) (U l r) ε hε
      (hIdle l r) (hErr l r)

theorem trace_hardware_idle_zero_erasure_and_heat {B : Type} [Fintype B] [Nonempty B]
    {vocabSize R_t R_s : ℕ}
    (β : ℝ) (E : B → ℝ)
    (T : EncoderHardwareTrace vocabSize R_t R_s)
    (U : Fin (R_t + 2) → Fin (vocabSize + R_s + 3) → Fin 64 → (Bool × B) ≃ (Bool × B))
    (hSame : ∀ l r, T.newReg l r = T.oldReg l r)
    (hIdle : ∀ l r (i : Fin 64),
      i ∉ erasedLanes (T.oldReg l r) (T.newReg l r) → U l r i = Equiv.refl (Bool × B)) :
    traceTotalBitErasures T = 0 ∧
    traceHardwareBathHeat E U T (gibbs β E) = 0 := by
  constructor
  · unfold traceTotalBitErasures
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => ?_
    rw [hSame l r, bitErasures_self]
  · unfold traceHardwareBathHeat
    refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun r _ => ?_
    have h0 := register_landauer_idle_zero_dissipation β E (T.oldReg l r) (U l r)
      (by simpa only [hSame l r] using hIdle l r)
    simpa only [hSame l r] using h0.2

def zeroizeByteTrace (vocabSize R_t R_s : ℕ) : EncoderHardwareTrace vocabSize R_t R_s where
  oldReg := fun l r =>
    if l.val = 0 ∧ r.val = 0 then 0x00000000000000FF#64 else 0#64
  newReg := fun _ _ => 0#64

def zeroizeByteCoupling (vocabSize R_t R_s : ℕ) :
    Fin (R_t + 2) → Fin (vocabSize + R_s + 3) → Fin 64 → (Bool × Bool) ≃ (Bool × Bool) :=
  fun l r =>
    swapBank ((zeroizeByteTrace vocabSize R_t R_s).oldReg l r)
      ((zeroizeByteTrace vocabSize R_t R_s).newReg l r)

theorem trace_hardware_zeroize_byte_positive_witness (vocabSize R_t R_s : ℕ) :
    traceTotalBitErasures (zeroizeByteTrace vocabSize R_t R_s) = 8 ∧
    traceHardwareBathHeat binaryEnergy (zeroizeByteCoupling vocabSize R_t R_s)
      (zeroizeByteTrace vocabSize R_t R_s) (gibbs 1 binaryEnergy) = 2 * Real.log 3 ∧
    0 < traceHardwareBathHeat binaryEnergy (zeroizeByteCoupling vocabSize R_t R_s)
      (zeroizeByteTrace vocabSize R_t R_s) (gibbs 1 binaryEnergy) := by
  let l0 : Fin (R_t + 2) := ⟨0, Nat.zero_lt_succ _⟩
  let r0 : Fin (vocabSize + R_s + 3) := ⟨0, Nat.zero_lt_succ _⟩
  have h00 : l0.val = 0 ∧ r0.val = 0 := ⟨rfl, rfl⟩
  have hbyte := swapBank_zeroize_byte_witness
  have her : traceTotalBitErasures (zeroizeByteTrace vocabSize R_t R_s) = 8 := by
    unfold traceTotalBitErasures
    rw [Finset.sum_eq_single l0]
    · rw [Finset.sum_eq_single r0]
      · simp only [zeroizeByteTrace, h00]
        exact hbyte.1
      · intro r _ hr
        have hne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
        simp only [zeroizeByteTrace, hne, and_false, ↓reduceIte, bitErasures_self]
      · intro h; exact absurd (Finset.mem_univ r0) h
    · intro l _ hl
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : l.val ≠ 0 := fun hv => hl (Fin.ext hv)
      simp only [zeroizeByteTrace, hne, false_and, ↓reduceIte, bitErasures_self]
    · intro h; exact absurd (Finset.mem_univ l0) h
  have hheat : traceHardwareBathHeat binaryEnergy (zeroizeByteCoupling vocabSize R_t R_s)
      (zeroizeByteTrace vocabSize R_t R_s) (gibbs 1 binaryEnergy) = 2 * Real.log 3 := by
    unfold traceHardwareBathHeat
    rw [Finset.sum_eq_single l0]
    · rw [Finset.sum_eq_single r0]
      · simp only [zeroizeByteCoupling, zeroizeByteTrace, h00]
        exact hbyte.2.1
      · intro r _ hr
        have hne : r.val ≠ 0 := fun hv => hr (Fin.ext hv)
        have hidle : ∀ i : Fin 64, i ∉ erasedLanes 0#64 0#64 →
            swapBank 0#64 0#64 i = Equiv.refl (Bool × Bool) := fun i hi => by
          simp [swapBank, hi]
        have h0 := (register_landauer_idle_zero_dissipation 1 binaryEnergy 0#64
          (swapBank 0#64 0#64) hidle).2
        simpa only [zeroizeByteCoupling, zeroizeByteTrace, hne, and_false, ↓reduceIte] using h0
      · intro h; exact absurd (Finset.mem_univ r0) h
    · intro l _ hl
      refine Finset.sum_eq_zero fun r _ => ?_
      have hne : l.val ≠ 0 := fun hv => hl (Fin.ext hv)
      have hidle : ∀ i : Fin 64, i ∉ erasedLanes 0#64 0#64 →
          swapBank 0#64 0#64 i = Equiv.refl (Bool × Bool) := fun i hi => by
        simp [swapBank, hi]
      have h0 := (register_landauer_idle_zero_dissipation 1 binaryEnergy 0#64
        (swapBank 0#64 0#64) hidle).2
      simpa only [zeroizeByteCoupling, zeroizeByteTrace, hne, false_and, ↓reduceIte] using h0
    · intro h; exact absurd (Finset.mem_univ l0) h
  exact ⟨her, hheat, by rw [hheat, ← hbyte.2.1]; exact hbyte.2.2⟩

theorem hardware_mdl_three_channel_dissipation_floor {B : Type} [Fintype B] [Nonempty B]
    (P : PhysicalEncoderThermoSpec) (R_t R_s : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer)
    (E : B → ℝ)
    (T : EncoderHardwareTrace P.vocabSize R_t R_s)
    (U : Fin (R_t + 2) → Fin (P.vocabSize + R_s + 3) → Fin 64 → (Bool × B) ≃ (Bool × B))
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hIdle : ∀ l r (i : Fin 64),
      i ∉ erasedLanes (T.oldReg l r) (T.newReg l r) → U l r i = Equiv.refl (Bool × B))
    (hErr : ∀ l r, ∀ i ∈ erasedLanes (T.oldReg l r) (T.newReg l r),
      erasureError (U l r i) fairCoin (gibbs (P.kB * P.temp)⁻¹ E) ≤ ε) :
    0 ≤ overwriteErasureFloor P (traceTotalBitErasures T) ε ∧
    overwriteErasureFloor P (traceTotalBitErasures T) ε ≤
      traceHardwareBathHeat E U T (gibbs (P.kB * P.temp)⁻¹ E) ∧
    overwriteErasureFloor P (traceTotalBitErasures T) ε + dynamicDissipationFloor P R_t R_s ≤
      traceHardwareBathHeat E U T (gibbs (P.kB * P.temp)⁻¹ E) +
        dynamicDissipation P R_t R_s τ_layer := by
  have hkT : 0 < P.kB * P.temp := mul_pos P.hkB P.htemp
  have hnn := overwriteErasureFloor_nonneg P (traceTotalBitErasures T) ε hε0 hε
  have hland := (trace_hardware_landauer_heat_bound (P.kB * P.temp)⁻¹ E T U ε hε0 hε hIdle hErr).2
  have hchA : overwriteErasureFloor P (traceTotalBitErasures T) ε ≤
      traceHardwareBathHeat E U T (gibbs (P.kB * P.temp)⁻¹ E) := by
    unfold overwriteErasureFloor
    have hmul := mul_le_mul_of_nonneg_left hland hkT.le
    have hcancel : P.kB * P.temp * ((P.kB * P.temp)⁻¹ *
        traceHardwareBathHeat E U T (gibbs (P.kB * P.temp)⁻¹ E)) =
        traceHardwareBathHeat E U T (gibbs (P.kB * P.temp)⁻¹ E) := by
      rw [← mul_assoc, mul_inv_cancel₀ hkT.ne', one_mul]
    rw [hcancel] at hmul
    rwa [mul_left_comm] at hmul
  have hdyn := three_channel_amgm_lower_bound P R_t R_s τ_layer hτ
  exact ⟨hnn, hchA, by linarith⟩

theorem physical_mdl_silicon_vertical_bridge.{u} {X Y : Type u}
    [Encodable X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    {B : Type} [Fintype B] [Nonempty B]
    (P : PhysicalEncoderThermoSpec) (hw : 0 < P.wMin)
    (R_t R_s : ℕ) (τ_layer : ℝ) (hτ : 0 < τ_layer)
    (E : B → ℝ)
    (T_fam : ∀ r_t r_s, EncoderHardwareTrace P.vocabSize r_t r_s)
    (U_fam : ∀ r_t r_s,
      Fin (r_t + 2) → Fin (P.vocabSize + r_s + 3) → Fin 64 → (Bool × B) ≃ (Bool × B))
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 2)
    (hIdle : ∀ r_t r_s l r (i : Fin 64),
      i ∉ erasedLanes ((T_fam r_t r_s).oldReg l r) ((T_fam r_t r_s).newReg l r) →
        U_fam r_t r_s l r i = Equiv.refl (Bool × B))
    (hErr : ∀ r_t r_s l r,
      ∀ i ∈ erasedLanes ((T_fam r_t r_s).oldReg l r) ((T_fam r_t r_s).newReg l r),
      erasureError (U_fam r_t r_s l r i) fairCoin (gibbs (P.kB * P.temp)⁻¹ E) ≤ ε)
    (S : Finset X) (decodeLogits : ℕ → Option (Y → ℚ)) (D : List (X × Y))
    (hnonempty : ∃ e₀, HaltsOnSet S decodeLogits e₀)
    (lam : ℝ) (hlam : 0 < lam) :
    let eA : ℕ → ℕ → ℝ := fun r_t r_s =>
      overwriteErasureFloor P (traceTotalBitErasures (T_fam r_t r_s)) ε
    let obj : ℕ → ℕ → ℝ → EReal := fun r_t r_s τ =>
      C_twoPart_TR S r_t r_s decodeLogits D +
        ((lam * (eA r_t r_s + dynamicDissipation P r_t r_s τ) : ℝ) : EReal)
    bankListErasures (traceToBankList (T_fam R_t R_s)) =
      traceTotalBitErasures (T_fam R_t R_s) ∧
    traceTotalBitErasures (T_fam R_t R_s) ≤ traceTotalBitToggles (T_fam R_t R_s) ∧
    traceTotalBitToggles (T_fam R_t R_s) ≤ 64 * ((R_t + 2) * (P.vocabSize + R_s + 3)) ∧
    eA R_t R_s ≤
      traceHardwareBathHeat E (U_fam R_t R_s) (T_fam R_t R_s) (gibbs (P.kB * P.temp)⁻¹ E) ∧
    eA R_t R_s + dynamicDissipationFloor P R_t R_s ≤
      traceHardwareBathHeat E (U_fam R_t R_s) (T_fam R_t R_s) (gibbs (P.kB * P.temp)⁻¹ E) +
        dynamicDissipation P R_t R_s τ_layer ∧
    (∀ (r_t r_s : ℕ) (τ : ℝ), 0 < τ →
      obj r_t r_s τ ≤
        C_twoPart_TR S r_t r_s decodeLogits D +
          ((lam * (traceHardwareBathHeat E (U_fam r_t r_s) (T_fam r_t r_s)
            (gibbs (P.kB * P.temp)⁻¹ E) + dynamicDissipation P r_t r_s τ) : ℝ) : EReal)) ∧
    (∃ (R_t_opt R_s_opt : ℕ) (τ_opt : ℝ) (c_opt : ℝ),
      0 < τ_opt ∧
      C_twoPart_TR S R_t_opt R_s_opt decodeLogits D = (c_opt : EReal) ∧
      (∀ (r_t r_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj r_t r_s τ) ∧
      let S_front : Set (ℝ × ℝ) :=
        {q | ∃ (r_t r_s : ℕ) (τ : ℝ) (c : ℝ), 0 < τ ∧
          C_twoPart_TR S r_t r_s decodeLogits D = (c : EReal) ∧
          q = (eA r_t r_s + dynamicDissipation P r_t r_s τ, c)}
      Minimal (· ∈ S_front)
        (eA R_t_opt R_s_opt + dynamicDissipation P R_t_opt R_s_opt τ_opt, c_opt)) := by
  intro eA obj
  have hcic := bankListErasures_traceToBankList (T_fam R_t R_s)
  have henv := traceTotalBitErasures_le_toggles_le_capacity (T_fam R_t R_s)
  have hfloor := hardware_mdl_three_channel_dissipation_floor P R_t R_s τ_layer hτ E
    (T_fam R_t R_s) (U_fam R_t R_s) ε hε0 hε (hIdle R_t R_s) (hErr R_t R_s)
  have hpt : ∀ (r_t r_s : ℕ) (τ : ℝ), 0 < τ →
      obj r_t r_s τ ≤
        C_twoPart_TR S r_t r_s decodeLogits D +
          ((lam * (traceHardwareBathHeat E (U_fam r_t r_s) (T_fam r_t r_s)
            (gibbs (P.kB * P.temp)⁻¹ E) + dynamicDissipation P r_t r_s τ) : ℝ) : EReal) := by
    intro r_t r_s τ hτ'
    have hfl := (hardware_mdl_three_channel_dissipation_floor P r_t r_s τ hτ' E
      (T_fam r_t r_s) (U_fam r_t r_s) ε hε0 hε (hIdle r_t r_s) (hErr r_t r_s)).2.1
    dsimp only [obj]
    refine add_le_add le_rfl (EReal.coe_le_coe_iff.mpr ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add hfl le_rfl) hlam.le
  obtain ⟨R_t₀, R_s₀, hev⟩ := C_twoPart_TR_eventually_eq S decodeLogits D hnonempty
  obtain ⟨e_opt, hhalts, hopt_eq⟩ := C_twoPart_T_attained S decodeLogits D hnonempty
  have hctr_nn : ∀ r_t r_s, (0 : EReal) ≤ C_twoPart_TR S r_t r_s decodeLogits D := by
    intro r_t r_s
    unfold C_twoPart_TR twoPartOptLength
    refine le_iInf fun e => ?_
    unfold twoPartHypLength
    cases (resourceBoundedPrefixCode S r_t r_s decodeLogits).map e with
    | none => exact le_top
    | some f =>
      exact add_nonneg (negLog2EReal_nonneg_of_le_one
        ((resourceBoundedPrefixCode S r_t r_s decodeLogits).prior_le_one e))
        (negLog2EReal_nonneg_of_le_one (datasetProb_le_one f D))
  have hfin0 : C_twoPart_TR S R_t₀ R_s₀ decodeLogits D ≠ ⊤ := by
    rw [hev R_t₀ R_s₀ le_rfl le_rfl, ← hopt_eq]
    unfold twoPartHypLength universalPrefixCode negLog2EReal
    dsimp only
    cases hf : evalModelOnSet S decodeLogits e_opt with
    | none =>
      unfold evalModelOnSet at hf
      simp only [hhalts, ↓reduceDIte] at hf
      cases hf
    | some f =>
      simp only [sigma01PrefixPrior_pos e_opt, datasetProb_pos f D, ↓reduceIte, ← EReal.coe_add]
      exact EReal.coe_ne_top _
  have hnb0 : C_twoPart_TR S R_t₀ R_s₀ decodeLogits D ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hctr_nn R_t₀ R_s₀))
  let mdlPlusA : ℕ → ℕ → EReal := fun r_t r_s =>
    C_twoPart_TR S r_t r_s decodeLogits D + ((lam * eA r_t r_s : ℝ) : EReal)
  have hmdlPlusA_nn : ∀ r_t r_s, (0 : EReal) ≤ mdlPlusA r_t r_s := fun r_t r_s =>
    add_nonneg (hctr_nn r_t r_s) (EReal.coe_nonneg.mpr
      (mul_nonneg hlam.le (overwriteErasureFloor_nonneg P (traceTotalBitErasures (T_fam r_t r_s)) ε hε0 hε)))
  have hobj_eq : ∀ r_t r_s τ,
      obj r_t r_s τ = mdlPlusA r_t r_s + ((lam * dynamicDissipation P r_t r_s τ : ℝ) : EReal) := by
    intro r_t r_s τ
    dsimp only [obj, mdlPlusA]
    rw [mul_add, EReal.coe_add, add_assoc]
  set c₀ : ℝ := (C_twoPart_TR S R_t₀ R_s₀ decodeLogits D).toReal
  have hc₀ : C_twoPart_TR S R_t₀ R_s₀ decodeLogits D = (c₀ : EReal) :=
    (EReal.coe_toReal hfin0 hnb0).symm
  have hfeas : mdlPlusA R_t₀ R_s₀ = ((c₀ + lam * eA R_t₀ R_s₀ : ℝ) : EReal) := by
    dsimp only [mdlPlusA]
    rw [hc₀, EReal.coe_add]
  obtain ⟨R_t_opt, R_s_opt, τ_opt, m_opt, hτ_opt, hm_opt_eq, hmin_raw, _⟩ :=
    finite_thermo_ereal_pareto_optimum P hw mdlPlusA hmdlPlusA_nn R_t₀ R_s₀
      (c₀ + lam * eA R_t₀ R_s₀) hfeas lam hlam
  have hopt_ne_top : C_twoPart_TR S R_t_opt R_s_opt decodeLogits D ≠ ⊤ := by
    intro htop
    have : mdlPlusA R_t_opt R_s_opt = ⊤ := by
      dsimp only [mdlPlusA]
      rw [htop, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [hm_opt_eq] at this
    exact EReal.coe_ne_top m_opt this
  have hopt_ne_bot : C_twoPart_TR S R_t_opt R_s_opt decodeLogits D ≠ ⊥ :=
    ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (hctr_nn R_t_opt R_s_opt))
  set c_opt : ℝ := (C_twoPart_TR S R_t_opt R_s_opt decodeLogits D).toReal
  have hc_opt_eq : C_twoPart_TR S R_t_opt R_s_opt decodeLogits D = (c_opt : EReal) :=
    (EReal.coe_toReal hopt_ne_top hopt_ne_bot).symm
  have hmin : ∀ (r_t r_s : ℕ) (τ : ℝ), 0 < τ → obj R_t_opt R_s_opt τ_opt ≤ obj r_t r_s τ := by
    intro r_t r_s τ hτ'
    rw [hobj_eq, hobj_eq]
    exact hmin_raw r_t r_s τ hτ'
  refine ⟨hcic, henv.1, henv.2, hfloor.2.1, hfloor.2.2, hpt,
    ⟨R_t_opt, R_s_opt, τ_opt, c_opt, hτ_opt, hc_opt_eq, hmin, ?_⟩⟩
  intro S_front
  refine weighted_mdl_minimizer_pareto lam hlam S_front
    (eA R_t_opt R_s_opt + dynamicDissipation P R_t_opt R_s_opt τ_opt, c_opt) ?_
  refine ⟨⟨R_t_opt, R_s_opt, τ_opt, c_opt, hτ_opt, hc_opt_eq, rfl⟩, ?_⟩
  rintro ⟨e_val, c_val⟩ ⟨r_t, r_s, τ, c, hτ', hc_eq, heq⟩ _
  cases heq
  have hcmp := hmin r_t r_s τ hτ'
  dsimp only [obj] at hcmp
  rw [hc_opt_eq, hc_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hcmp
  linarith

assert_pure_kernel bitVec64ToBitsPrefix_length
assert_pure_kernel bitVec64ToBits_length
assert_pure_kernel listBitErasures_bitVec64ToBits
assert_pure_kernel listBitToggles_bitVec64ToBits
assert_pure_kernel bitVec64ToBits_zeroizeByte
assert_pure_kernel bankListErasures_traceToBankList
assert_pure_kernel bankListToggles_traceToBankList
assert_pure_kernel bankListBitCapacity_traceToBankList
assert_pure_kernel traceTotalBitErasures_le_toggles_le_capacity
assert_pure_kernel log_two_sub_binEntropy_nonneg
assert_pure_kernel overwriteErasureFloor_nonneg
assert_pure_kernel trace_hardware_landauer_heat_bound
assert_pure_kernel trace_hardware_idle_zero_erasure_and_heat
assert_pure_kernel trace_hardware_zeroize_byte_positive_witness
assert_pure_kernel hardware_mdl_three_channel_dissipation_floor
assert_pure_kernel physical_mdl_silicon_vertical_bridge

end PhysProof.InformationThermodynamics.PhysicalMDLSiliconBridge
