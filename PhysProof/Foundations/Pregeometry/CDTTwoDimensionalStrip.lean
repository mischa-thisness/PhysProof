import PhysProof.Linter
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Two-dimensional causal triangulations of one time step — counts of open strips and of circular strips with a marked entry edge. -/

namespace PhysProof.Pregeometry.CDTTwoDimensional

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive StripTriangle where
  | up
  | down
  deriving DecidableEq

open StripTriangle

def triangleCount {n : ℕ} (w : Fin n → StripTriangle) (s : StripTriangle) : ℕ :=
  (Finset.univ.filter fun i => w i = s).card

theorem triangleCount_up_add_down {n : ℕ} (w : Fin n → StripTriangle) :
    triangleCount w up + triangleCount w down = n := by
  have h : (Finset.univ.filter fun i => w i = down) =
      Finset.univ.filter fun i => ¬ w i = up := by
    ext i
    cases h : w i <;> simp [h]
  unfold triangleCount
  rw [h, Finset.card_filter_add_card_filter_not]
  simp

abbrev OpenStrip (l₁ l₂ : ℕ) : Type :=
  {w : Fin (l₁ + l₂) → StripTriangle // triangleCount w up = l₁ ∧ triangleCount w down = l₂}

def openStripEquivSubsets (l₁ l₂ : ℕ) :
    OpenStrip l₁ l₂ ≃ {s : Finset (Fin (l₁ + l₂)) // s ∈ Finset.powersetCard l₁ Finset.univ} where
  toFun w := ⟨Finset.univ.filter fun i => w.1 i = up, by
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, w.2.1⟩⟩
  invFun s := ⟨fun i => if i ∈ s.1 then up else down, by
    have hs : s.1.card = l₁ := (Finset.mem_powersetCard.1 s.2).2
    have hu : triangleCount (fun i => if i ∈ s.1 then up else down) up = l₁ := by
      simpa [triangleCount] using hs
    have ht := triangleCount_up_add_down (fun i => if i ∈ s.1 then up else down)
    exact ⟨hu, by omega⟩⟩
  left_inv w := by
    apply Subtype.ext
    funext i
    cases h : w.1 i <;> simp [h]
  right_inv s := by
    apply Subtype.ext
    ext i
    simp

theorem card_openStrip_two_dimensional (l₁ l₂ : ℕ) :
    Nat.card (OpenStrip l₁ l₂) = (l₁ + l₂).choose l₁ := by
  rw [Nat.card_congr (openStripEquivSubsets l₁ l₂), Nat.card_eq_fintype_card, Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

abbrev RootedStrip (m l₂ : ℕ) : Type :=
  {w : Fin (m + l₂ + 1) → StripTriangle //
    (triangleCount w up = m + 1 ∧ triangleCount w down = l₂) ∧ w 0 = up}

theorem triangleCount_cons_up {n : ℕ} (w : Fin n → StripTriangle) :
    triangleCount (Fin.cons up w : Fin (n + 1) → StripTriangle) up = triangleCount w up + 1 := by
  unfold triangleCount
  rw [Fin.card_filter_univ_succ]
  simp

theorem triangleCount_cons_down {n : ℕ} (w : Fin n → StripTriangle) :
    triangleCount (Fin.cons up w : Fin (n + 1) → StripTriangle) down = triangleCount w down := by
  unfold triangleCount
  rw [Fin.card_filter_univ_succ]
  simp

def rootedStripEquivOpenStrip (m l₂ : ℕ) : RootedStrip m l₂ ≃ OpenStrip m l₂ where
  toFun w := ⟨Fin.tail w.1, by
    have h : (Fin.cons up (Fin.tail w.1) : Fin (m + l₂ + 1) → StripTriangle) = w.1 := by
      have h := Fin.cons_self_tail w.1
      rwa [w.2.2] at h
    have hu := triangleCount_cons_up (Fin.tail w.1)
    have hd := triangleCount_cons_down (Fin.tail w.1)
    rw [h, w.2.1.1] at hu
    rw [h, w.2.1.2] at hd
    exact ⟨by omega, hd.symm⟩⟩
  invFun w := ⟨Fin.cons up w.1, by
    refine ⟨⟨?_, ?_⟩, Fin.cons_zero _ _⟩
    · rw [triangleCount_cons_up, w.2.1]
    · rw [triangleCount_cons_down, w.2.2]⟩
  left_inv w := by
    apply Subtype.ext
    change (Fin.cons up (Fin.tail w.1) : Fin (m + l₂ + 1) → StripTriangle) = w.1
    have h := Fin.cons_self_tail w.1
    rwa [w.2.2] at h
  right_inv w := by
    apply Subtype.ext
    change Fin.tail (Fin.cons up w.1 : Fin (m + l₂ + 1) → StripTriangle) = w.1
    exact Fin.tail_cons (α := fun _ => StripTriangle) up w.1

theorem triangleCount_rotate {n : ℕ} [NeZero n] (w : Fin n → StripTriangle) (s : Fin n)
    (c : StripTriangle) : triangleCount (fun i => w (i + s)) c = triangleCount w c := by
  unfold triangleCount
  refine Finset.card_equiv (Equiv.addRight s) fun i => ?_
  simp

abbrev MarkedWord (m l₂ : ℕ) : Type :=
  {p : (Fin (m + l₂ + 1) → StripTriangle) × Fin (m + l₂ + 1) //
    (triangleCount p.1 up = m + 1 ∧ triangleCount p.1 down = l₂) ∧ p.1 p.2 = up}

def rotationSetoid (m l₂ : ℕ) : Setoid (MarkedWord m l₂) where
  r p q := ∃ s, (∀ i, q.1.1 i = p.1.1 (i + s)) ∧ q.1.2 + s = p.1.2
  iseqv := by
    refine ⟨fun p => ⟨0, by simp, by simp⟩, ?_, ?_⟩
    · rintro p q ⟨s, h, hs⟩
      refine ⟨-s, fun i => ?_, ?_⟩
      · rw [h]
        exact congrArg p.1.1 (neg_add_cancel_right i s).symm
      · rw [← hs]
        exact add_neg_cancel_right q.1.2 s
    · rintro p q r ⟨s, h, hs⟩ ⟨t, k, ht⟩
      refine ⟨t + s, fun i => ?_, ?_⟩
      · rw [k, h]
        exact congrArg p.1.1 (add_assoc i t s)
      · rw [← hs, ← ht]
        exact (add_assoc r.1.2 t s).symm

def MarkedCircularStrip (m l₂ : ℕ) : Type :=
  Quotient (rotationSetoid m l₂)

def markedCircularStripEquivRootedStrip (m l₂ : ℕ) :
    MarkedCircularStrip m l₂ ≃ RootedStrip m l₂ where
  toFun := Quotient.lift
    (fun p : MarkedWord m l₂ => (⟨fun i => p.1.1 (i + p.1.2), by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [triangleCount_rotate, p.2.1.1]
      · rw [triangleCount_rotate, p.2.1.2]
      · change p.1.1 (0 + p.1.2) = up
        exact (congrArg p.1.1 (zero_add p.1.2)).trans p.2.2⟩ : RootedStrip m l₂)) (by
      rintro p q ⟨s, h, hs⟩
      apply Subtype.ext
      funext i
      change p.1.1 (i + p.1.2) = q.1.1 (i + q.1.2)
      rw [h, ← hs]
      exact congrArg p.1.1 (add_assoc i q.1.2 s).symm)
  invFun w := Quotient.mk (rotationSetoid m l₂) ⟨(w.1, 0), w.2⟩
  left_inv := by
    refine Quotient.ind fun p => ?_
    apply Quotient.sound
    change ∃ s, _
    refine ⟨-p.1.2, fun i => ?_, ?_⟩
    · change p.1.1 i = p.1.1 (i + -p.1.2 + p.1.2)
      exact congrArg p.1.1 (neg_add_cancel_right i p.1.2).symm
    · change p.1.2 + -p.1.2 = 0
      exact add_neg_cancel p.1.2
  right_inv w := by
    apply Subtype.ext
    funext i
    change w.1 (i + 0) = w.1 i
    exact congrArg w.1 (add_zero i)

theorem card_markedCircularStrip_two_dimensional (m l₂ : ℕ) :
    Nat.card (MarkedCircularStrip m l₂) = (m + l₂).choose m := by
  rw [Nat.card_congr ((markedCircularStripEquivRootedStrip m l₂).trans
    (rootedStripEquivOpenStrip m l₂)), card_openStrip_two_dimensional]

theorem card_markedCircularStrip_mul_two_dimensional (m l₂ : ℕ) :
    (m + 1 + l₂) * Nat.card (MarkedCircularStrip m l₂) =
      (m + 1) * Nat.card (OpenStrip (m + 1) l₂) := by
  rw [card_markedCircularStrip_two_dimensional, card_openStrip_two_dimensional]
  have h := Nat.add_one_mul_choose_eq (m + l₂) m
  rw [show m + 1 + l₂ = m + l₂ + 1 by omega, h, mul_comm]

assert_no_sorry card_openStrip_two_dimensional
assert_pure_kernel card_openStrip_two_dimensional
assert_no_sorry card_markedCircularStrip_two_dimensional
assert_pure_kernel card_markedCircularStrip_two_dimensional
assert_no_sorry card_markedCircularStrip_mul_two_dimensional
assert_pure_kernel card_markedCircularStrip_mul_two_dimensional

end PhysProof.Pregeometry.CDTTwoDimensional
