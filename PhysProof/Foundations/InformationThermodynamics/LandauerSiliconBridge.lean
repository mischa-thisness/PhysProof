import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import PhysProof.Util.AssertPureKernel
import PhysProofSoC.LandauerTile
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-! Landauer-Silicon Bridge — Coupling Reeb-Wolf Landauer heat bounds to LandauerTile. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.LandauerSiliconBridge

open Finset InformationTheory PhysProof.CanonicalFeedback PhysProof.LandauerErasure
open PhysProofSoC.LandauerTile
open scoped BigOperators

def erasedLanes (old new : BitVec 64) : Finset (Fin 64) :=
  Finset.univ.filter fun i : Fin 64 => (old &&& ~~~new).getLsbD i.val = true

def toggledLanes (old new : BitVec 64) : Finset (Fin 64) :=
  Finset.univ.filter fun i : Fin 64 => (old ^^^ new).getLsbD i.val = true

theorem popcountPrefix_eq_card_filter (k : ℕ) (hk : k ≤ 64) (x : BitVec 64) :
    popcountPrefix k x =
      (Finset.univ.filter fun i : Fin 64 => i.val < k ∧ x.getLsbD i.val = true).card := by
  induction k with
  | zero =>
    simp [popcountPrefix]
  | succ j ih =>
    have hj : j < 64 := hk
    have hjle : j ≤ 64 := Nat.le_of_lt hj
    set sPrev := Finset.univ.filter fun i : Fin 64 => i.val < j ∧ x.getLsbD i.val = true
    set sNext := Finset.univ.filter fun i : Fin 64 => i.val < j + 1 ∧ x.getLsbD i.val = true
    cases hx : x.getLsbD j
    · have hEq : sNext = sPrev := by
        ext i
        simp only [sNext, sPrev, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, hi⟩
          refine ⟨?_, hi⟩
          by_contra hge
          have hij : i.val = j := by omega
          rw [hij, hx] at hi
          cases hi
        · rintro ⟨hlt, hi⟩
          exact ⟨Nat.lt_succ_of_lt hlt, hi⟩
      rw [popcountPrefix, hx]
      simp [hEq, ih hjle]
    · let idx : Fin 64 := ⟨j, hj⟩
      have hnotmem : idx ∉ sPrev := by
        simp [sPrev, idx]
      have hEq : sNext = insert idx sPrev := by
        ext i
        simp only [sNext, sPrev, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.ext_iff, idx]
        constructor
        · rintro ⟨hlt, hi⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
          · exact Or.inr ⟨hlt', hi⟩
          · exact Or.inl heq
        · rintro (heq | ⟨hlt', hi⟩)
          · exact ⟨by omega, by rw [heq]; exact hx⟩
          · exact ⟨Nat.lt_succ_of_lt hlt', hi⟩
      rw [popcountPrefix, hx]
      simp [hEq, Finset.card_insert_of_notMem hnotmem, ih hjle]

theorem popcount64_eq_card_lsb (x : BitVec 64) :
    popcount64 x = (Finset.univ.filter fun i : Fin 64 => x.getLsbD i.val = true).card := by
  unfold popcount64
  rw [popcountPrefix_eq_card_filter 64 le_rfl x]
  refine congrArg Finset.card ?_
  ext i
  simp

theorem bitErasures_eq_card_erasedLanes (old new : BitVec 64) :
    bitErasures old new = (erasedLanes old new).card := by
  unfold bitErasures erasedLanes
  exact popcount64_eq_card_lsb (old &&& ~~~new)

theorem bitToggles_eq_card_toggledLanes (old new : BitVec 64) :
    bitToggles old new = (toggledLanes old new).card := by
  unfold bitToggles toggledLanes
  exact popcount64_eq_card_lsb (old ^^^ new)

theorem erasedLanes_self (x : BitVec 64) : erasedLanes x x = ∅ := by
  rw [← Finset.card_eq_zero, ← bitErasures_eq_card_erasedLanes, bitErasures_self]

theorem erasedLanes_zeroize_card (secret : BitVec 64) :
    (erasedLanes secret 0#64).card = popcount64 secret := by
  rw [← bitErasures_eq_card_erasedLanes, bitErasures_zeroize_exact]

theorem bathHeat_refl {S B : Type*} [Fintype S] [Fintype B] (E : B → ℝ)
    (p : FinDist S) (q : FinDist B) :
    bathHeat E (Equiv.refl (S × B)) p q = 0 := by
  rw [bathHeat, identity_finalJoint, FinDist.snd_prod, sub_self]

def laneInitDist (old new : BitVec 64) (i : Fin 64) : FinDist Bool :=
  if i ∈ erasedLanes old new then fairCoin else dirac false

def registerBathHeat {B : Type} [Fintype B] (E : B → ℝ)
    (U : Fin 64 → (Bool × B) ≃ (Bool × B)) (old new : BitVec 64) (q : FinDist B) : ℝ :=
  ∑ i : Fin 64, bathHeat E (U i) (laneInitDist old new i) q

theorem registerBathHeat_eq_sum_erased {B : Type} [Fintype B] (E : B → ℝ)
    (U : Fin 64 → (Bool × B) ≃ (Bool × B)) (old new : BitVec 64) (q : FinDist B)
    (hIdle : ∀ i : Fin 64, i ∉ erasedLanes old new → U i = Equiv.refl (Bool × B)) :
    registerBathHeat E U old new q =
      ∑ i ∈ erasedLanes old new, bathHeat E (U i) fairCoin q := by
  unfold registerBathHeat
  rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin 64)))
    (p := fun i => i ∈ erasedLanes old new)]
  have h1 : Finset.univ.filter (fun i : Fin 64 => i ∈ erasedLanes old new) =
      erasedLanes old new := by
    ext i
    simp
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 64 => i ∉ erasedLanes old new),
      bathHeat E (U i) (laneInitDist old new i) q = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    have hnot : i ∉ erasedLanes old new := (Finset.mem_filter.mp hi).2
    rw [hIdle i hnot, bathHeat_refl]
  rw [h1, h2, add_zero]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp [laneInitDist, hi]

theorem register_reeb_wolf_heat_bound {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (E : B → ℝ) (old new : BitVec 64)
    (U : Fin 64 → (Bool × B) ≃ (Bool × B))
    (hIdle : ∀ i : Fin 64, i ∉ erasedLanes old new → U i = Equiv.refl (Bool × B)) :
    β * registerBathHeat E U old new (gibbs β E) ≥
      (bitErasures old new : ℝ) * Real.log 2 -
        ∑ i ∈ erasedLanes old new, H (finalJoint (U i) fairCoin (gibbs β E)).fst := by
  rw [registerBathHeat_eq_sum_erased E U old new (gibbs β E) hIdle, Finset.mul_sum]
  have hper : ∀ i ∈ erasedLanes old new,
      Real.log 2 - H (finalJoint (U i) fairCoin (gibbs β E)).fst ≤
        β * bathHeat E (U i) fairCoin (gibbs β E) := by
    intro i _
    have h := landauer_entropy_heat_bound β E (U i) fairCoin
    rw [H_fairCoin] at h
    exact h
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    ← bitErasures_eq_card_erasedLanes] at hsum
  exact hsum

theorem register_landauer_erasure_bound {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (E : B → ℝ) (old new : BitVec 64)
    (U : Fin 64 → (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hIdle : ∀ i : Fin 64, i ∉ erasedLanes old new → U i = Equiv.refl (Bool × B))
    (hErr : ∀ i ∈ erasedLanes old new, erasureError (U i) fairCoin (gibbs β E) ≤ ε) :
    β * registerBathHeat E U old new (gibbs β E) ≥
      (bitErasures old new : ℝ) * (Real.log 2 - Real.binEntropy ε) := by
  rw [registerBathHeat_eq_sum_erased E U old new (gibbs β E) hIdle, Finset.mul_sum]
  have hper : ∀ i ∈ erasedLanes old new,
      Real.log 2 - Real.binEntropy ε ≤ β * bathHeat E (U i) fairCoin (gibbs β E) :=
    fun i hi => landauer_bit_erasure_bound β E (U i) ε hε (hErr i hi)
  have hsum := Finset.sum_le_sum hper
  rw [Finset.sum_const, nsmul_eq_mul, ← bitErasures_eq_card_erasedLanes] at hsum
  exact hsum

theorem register_landauer_zeroize_exact_bound {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (secret : BitVec 64)
    (U : Fin 64 → (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hIdle : ∀ i : Fin 64, i ∉ erasedLanes secret 0#64 → U i = Equiv.refl (Bool × B))
    (hErr : ∀ i ∈ erasedLanes secret 0#64, erasureError (U i) fairCoin (gibbs β E) ≤ ε) :
    registerBathHeat E U secret 0#64 (gibbs β E) ≥
      (popcount64 secret : ℝ) * ((Real.log 2 - Real.binEntropy ε) / β) := by
  have h := register_landauer_erasure_bound β E secret 0#64 U ε hε hIdle hErr
  rw [bitErasures_zeroize_exact] at h
  rw [ge_iff_le, ← mul_div_assoc, div_le_iff₀ hβ]
  linarith

theorem register_landauer_idle_zero_dissipation {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (E : B → ℝ) (x : BitVec 64)
    (U : Fin 64 → (Bool × B) ≃ (Bool × B))
    (hIdle : ∀ i : Fin 64, i ∉ erasedLanes x x → U i = Equiv.refl (Bool × B)) :
    bitErasures x x = 0 ∧ registerBathHeat E U x x (gibbs β E) = 0 := by
  refine ⟨bitErasures_self x, ?_⟩
  rw [registerBathHeat_eq_sum_erased E U x x (gibbs β E) hIdle, erasedLanes_self, Finset.sum_empty]

theorem register_erasure_floor_le_toggle_envelope (old new : BitVec 64) :
    (bitErasures old new : ℝ) * Real.log 2 ≤ (bitToggles old new : ℝ) * Real.log 2 ∧
    (bitToggles old new : ℝ) * Real.log 2 ≤ 64 * Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h1 : (bitErasures old new : ℝ) ≤ (bitToggles old new : ℝ) := by
    exact_mod_cast bitErasures_le_bitToggles old new
  have h2 : (bitToggles old new : ℝ) ≤ 64 := by
    exact_mod_cast bitToggles_le_64 old new
  exact ⟨mul_le_mul_of_nonneg_right h1 hlog2, mul_le_mul_of_nonneg_right h2 hlog2⟩

abbrev BitReg (n : ℕ) : Type := Fin n → Bool

def maskedSubspace {n : ℕ} (S : Finset (Fin n)) (base : BitReg n) : Finset (BitReg n) :=
  Finset.univ.filter fun r => ∀ i : Fin n, i ∉ S → r i = base i

def maskedSubspaceEquiv {n : ℕ} (S : Finset (Fin n)) (base : BitReg n) :
    { r : BitReg n // r ∈ maskedSubspace S base } ≃ (S → Bool) where
  toFun r i := r.1 i.1
  invFun f :=
    ⟨fun i => if hi : i ∈ S then f ⟨i, hi⟩ else base i, by
      simp only [maskedSubspace, Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hi
      simp [hi]⟩
  left_inv r := by
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      exact ((Finset.mem_filter.mp r.2).2 i hi).symm
  right_inv f := by
    funext i
    simp [i.2]

theorem maskedSubspace_card {n : ℕ} (S : Finset (Fin n)) (base : BitReg n) :
    (maskedSubspace S base).card = 2 ^ S.card := by
  rw [← Fintype.card_coe (maskedSubspace S base),
    Fintype.card_congr (maskedSubspaceEquiv S base), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe]

def maskedSubspaceDist {n : ℕ} (S : Finset (Fin n)) (base : BitReg n) : FinDist (BitReg n) where
  prob r := if r ∈ maskedSubspace S base then 1 / (2 : ℝ) ^ S.card else 0
  nonneg r := by
    split_ifs
    · positivity
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have hfilt : Finset.univ.filter (fun r : BitReg n => r ∈ maskedSubspace S base) =
        maskedSubspace S base := by
      ext r
      simp
    rw [hfilt, Finset.sum_const, maskedSubspace_card, nsmul_eq_mul]
    have hne : ((2 : ℝ) ^ S.card) ≠ 0 := by positivity
    push_cast
    exact mul_one_div_cancel hne

theorem H_maskedSubspaceDist {n : ℕ} (S : Finset (Fin n)) (base : BitReg n) :
    H (maskedSubspaceDist S base) = (S.card : ℝ) * Real.log 2 := by
  unfold H maskedSubspaceDist
  dsimp only
  have hsplit :
      ∑ r : BitReg n,
        Real.negMulLog (if r ∈ maskedSubspace S base then 1 / (2 : ℝ) ^ S.card else 0) =
      ∑ r ∈ maskedSubspace S base, Real.negMulLog (1 / (2 : ℝ) ^ S.card) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (BitReg n)))
      (p := fun r => r ∈ maskedSubspace S base)]
    have h1 : Finset.univ.filter (fun r : BitReg n => r ∈ maskedSubspace S base) =
        maskedSubspace S base := by
      ext r
      simp
    have h2 : ∑ r ∈ Finset.univ.filter (fun r : BitReg n => r ∉ maskedSubspace S base),
        Real.negMulLog (if r ∈ maskedSubspace S base then 1 / (2 : ℝ) ^ S.card else 0) = 0 := by
      refine Finset.sum_eq_zero fun r hr => ?_
      have hnot : r ∉ maskedSubspace S base := (Finset.mem_filter.mp hr).2
      simp [hnot]
    rw [h1, h2, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    simp [hr]
  rw [hsplit, Finset.sum_const, maskedSubspace_card, nsmul_eq_mul, Real.negMulLog, one_div,
    Real.log_inv, Real.log_pow]
  have hne : ((2 : ℝ) ^ S.card) ≠ 0 := by positivity
  push_cast
  field_simp

abbrev RegState : Type := BitReg 64

def erasedSubspace (old new : BitVec 64) : Finset RegState :=
  maskedSubspace (erasedLanes old new) (fun i => old.getLsbD i.val)

def erasedSubspaceDist (old new : BitVec 64) : FinDist RegState :=
  maskedSubspaceDist (erasedLanes old new) (fun i => old.getLsbD i.val)

theorem erasedSubspace_card (old new : BitVec 64) :
    (erasedSubspace old new).card = 2 ^ bitErasures old new := by
  unfold erasedSubspace
  rw [maskedSubspace_card, ← bitErasures_eq_card_erasedLanes]

theorem H_erasedSubspaceDist (old new : BitVec 64) :
    H (erasedSubspaceDist old new) = (bitErasures old new : ℝ) * Real.log 2 := by
  unfold erasedSubspaceDist
  rw [H_maskedSubspaceDist, ← bitErasures_eq_card_erasedLanes]

theorem whole_register_reeb_wolf_landauer_bound {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (E : B → ℝ) (old new : BitVec 64)
    (U : (RegState × B) ≃ (RegState × B)) :
    β * bathHeat E U (erasedSubspaceDist old new) (gibbs β E) ≥
      (bitErasures old new : ℝ) * Real.log 2 -
        H (finalJoint U (erasedSubspaceDist old new) (gibbs β E)).fst := by
  have h := landauer_entropy_heat_bound β E U (erasedSubspaceDist old new)
  rwa [H_erasedSubspaceDist] at h

theorem whole_register_zeroize_landauer_bound {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (hβ : 0 < β) (E : B → ℝ) (secret : BitVec 64)
    (U : (RegState × B) ≃ (RegState × B)) :
    bathHeat E U (erasedSubspaceDist secret 0#64) (gibbs β E) ≥
      ((popcount64 secret : ℝ) * Real.log 2 -
        H (finalJoint U (erasedSubspaceDist secret 0#64) (gibbs β E)).fst) / β := by
  have h := whole_register_reeb_wolf_landauer_bound β E secret 0#64 U
  rw [bitErasures_zeroize_exact] at h
  rw [ge_iff_le, div_le_iff₀ hβ]
  linarith

theorem whole_register_idle_zero_heat {B : Type} [Fintype B] [Nonempty B]
    (β : ℝ) (E : B → ℝ) (x : BitVec 64) :
    H (erasedSubspaceDist x x) = 0 ∧
    bathHeat E (Equiv.refl (RegState × B)) (erasedSubspaceDist x x) (gibbs β E) = 0 := by
  refine ⟨?_, bathHeat_refl E _ _⟩
  rw [H_erasedSubspaceDist, bitErasures_self]
  simp

def swapBank (old new : BitVec 64) (i : Fin 64) : (Bool × Bool) ≃ (Bool × Bool) :=
  if i ∈ erasedLanes old new then swapEraser else Equiv.refl (Bool × Bool)

theorem swapBank_zeroize_witness (secret : BitVec 64) :
    registerBathHeat binaryEnergy (swapBank secret 0#64) secret 0#64 (gibbs 1 binaryEnergy) =
      (popcount64 secret : ℝ) * (Real.log 3 / 4) ∧
    (popcount64 secret : ℝ) * (Real.log 2 - Real.binEntropy (1 / 4)) ≤
      1 * registerBathHeat binaryEnergy (swapBank secret 0#64) secret 0#64 (gibbs 1 binaryEnergy) := by
  have hIdle : ∀ i : Fin 64, i ∉ erasedLanes secret 0#64 →
      swapBank secret 0#64 i = Equiv.refl (Bool × Bool) := by
    intro i hi
    simp [swapBank, hi]
  have hErr : ∀ i ∈ erasedLanes secret 0#64,
      erasureError (swapBank secret 0#64 i) fairCoin (gibbs 1 binaryEnergy) ≤ 1 / 4 := by
    intro i hi
    simp only [swapBank, hi, ↓reduceIte]
    exact swap_concrete_error.le
  refine ⟨?_, ?_⟩
  · rw [registerBathHeat_eq_sum_erased binaryEnergy (swapBank secret 0#64) secret 0#64
      (gibbs 1 binaryEnergy) hIdle]
    have hterm : ∀ i ∈ erasedLanes secret 0#64,
        bathHeat binaryEnergy (swapBank secret 0#64 i) fairCoin (gibbs 1 binaryEnergy) =
          Real.log 3 / 4 := by
      intro i hi
      simp only [swapBank, hi, ↓reduceIte]
      exact swap_concrete_heat
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, erasedLanes_zeroize_card, nsmul_eq_mul]
  · have h := register_landauer_erasure_bound 1 binaryEnergy secret 0#64 (swapBank secret 0#64)
      (1 / 4) (by norm_num) hIdle hErr
    rwa [bitErasures_zeroize_exact] at h

theorem swapBank_zeroize_byte_witness :
    bitErasures 0x00000000000000FF#64 0#64 = 8 ∧
    registerBathHeat binaryEnergy (swapBank 0x00000000000000FF#64 0#64)
      0x00000000000000FF#64 0#64 (gibbs 1 binaryEnergy) = 2 * Real.log 3 ∧
    0 < registerBathHeat binaryEnergy (swapBank 0x00000000000000FF#64 0#64)
      0x00000000000000FF#64 0#64 (gibbs 1 binaryEnergy) := by
  have hpop : popcount64 0x00000000000000FF#64 = 8 := by decide
  have her : bitErasures 0x00000000000000FF#64 0#64 = 8 := by
    rw [bitErasures_zeroize_exact, hpop]
  have hw := (swapBank_zeroize_witness 0x00000000000000FF#64).1
  rw [hpop] at hw
  have hval : registerBathHeat binaryEnergy (swapBank 0x00000000000000FF#64 0#64)
      0x00000000000000FF#64 0#64 (gibbs 1 binaryEnergy) = 2 * Real.log 3 := by
    rw [hw]
    push_cast
    ring
  have h3 : (0 : ℝ) < Real.log 3 := Real.log_pos (by norm_num)
  exact ⟨her, hval, by rw [hval]; linarith⟩

assert_pure_kernel popcountPrefix_eq_card_filter
assert_pure_kernel popcount64_eq_card_lsb
assert_pure_kernel bitErasures_eq_card_erasedLanes
assert_pure_kernel bitToggles_eq_card_toggledLanes
assert_pure_kernel erasedLanes_self
assert_pure_kernel erasedLanes_zeroize_card
assert_pure_kernel bathHeat_refl
assert_pure_kernel registerBathHeat_eq_sum_erased
assert_pure_kernel register_reeb_wolf_heat_bound
assert_pure_kernel register_landauer_erasure_bound
assert_pure_kernel register_landauer_zeroize_exact_bound
assert_pure_kernel register_landauer_idle_zero_dissipation
assert_pure_kernel register_erasure_floor_le_toggle_envelope
assert_pure_kernel maskedSubspace_card
assert_pure_kernel H_maskedSubspaceDist
assert_pure_kernel erasedSubspace_card
assert_pure_kernel H_erasedSubspaceDist
assert_pure_kernel whole_register_reeb_wolf_landauer_bound
assert_pure_kernel whole_register_zeroize_landauer_bound
assert_pure_kernel whole_register_idle_zero_heat
assert_pure_kernel swapBank_zeroize_witness
assert_pure_kernel swapBank_zeroize_byte_witness

end PhysProof.LandauerSiliconBridge
