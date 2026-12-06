import PhysProof.Linter
import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Order.Hom.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Causal Set Theory — A causal set (causet) is a locally finite partial order — the discrete analog of a Lorentzian spacetime. -/

namespace PhysProof.Pregeometry

class CausalSet (C : Type*) extends PartialOrder C, LocallyFiniteOrder C where
  [countable : Countable C]

attribute [instance] CausalSet.countable

def causalInterval {C : Type*} [CausalSet C] (x y : C) : Finset C :=
  Finset.Icc x y

def causalVolume {C : Type*} [CausalSet C] (x y : C) : ℕ :=
  (causalInterval x y).card

def IsLink {C : Type*} [CausalSet C] (x y : C) : Prop :=
  x < y ∧ (causalInterval x y).card = 2

def IsChain {C : Type*} [CausalSet C] (S : Finset C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

def IsAntichain {C : Type*} [CausalSet C] (S : Finset C) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬(x ≤ y) ∧ ¬(y ≤ x)

def causalPast {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) : Finset C :=
  Finset.univ.filter (· ≤ x)

def causalFuture {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) : Finset C :=
  Finset.univ.filter (x ≤ ·)

theorem isChain_empty {C : Type*} [CausalSet C] : IsChain (∅ : Finset C) := by
  intro x hx; exact absurd hx (Finset.notMem_empty x)

theorem isAntichain_empty {C : Type*} [CausalSet C] : IsAntichain (∅ : Finset C) := by
  intro x hx; exact absurd hx (Finset.notMem_empty x)

theorem isChain_singleton {C : Type*} [CausalSet C] (x : C) :
    IsChain ({x} : Finset C) := by
  intro a ha b hb
  rw [Finset.mem_singleton] at ha hb
  left; rw [ha, hb]

theorem isAntichain_singleton {C : Type*} [CausalSet C] (x : C) :
    IsAntichain ({x} : Finset C) := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

theorem isLink_interval_card {C : Type*} [CausalSet C] {x y : C}
    (h : IsLink x y) : (causalInterval x y).card = 2 :=
  h.2

theorem causalVolume_mono {C : Type*} [CausalSet C] {x x' y y' : C}
    (hx : x' ≤ x) (hy : y ≤ y') :
    causalVolume x y ≤ causalVolume x' y' := by
  unfold causalVolume causalInterval
  apply Finset.card_le_card
  intro z hz
  rw [Finset.mem_Icc] at hz ⊢
  exact ⟨le_trans hx hz.1, le_trans hz.2 hy⟩

theorem causalVolume_self {C : Type*} [CausalSet C] (x : C) :
    causalVolume x x = 1 := by
  unfold causalVolume causalInterval
  rw [Finset.Icc_self]
  simp

theorem mem_causalPast_self {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) :
    x ∈ causalPast x := by
  simp [causalPast]

theorem mem_causalFuture_self {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C] (x : C) :
    x ∈ causalFuture x := by
  simp [causalFuture]

theorem IsLink.lt {C : Type*} [CausalSet C] {x y : C}
    (h : IsLink x y) : x < y :=
  h.1

theorem mem_causalInterval_left {C : Type*} [CausalSet C] {x y : C}
    (h : x ≤ y) : x ∈ causalInterval x y := by
  simp [causalInterval, Finset.mem_Icc, h]

theorem mem_causalInterval_right {C : Type*} [CausalSet C] {x y : C}
    (h : x ≤ y) : y ∈ causalInterval x y := by
  simp [causalInterval, Finset.mem_Icc, h]

theorem causalVolume_pos_of_le {C : Type*} [CausalSet C] {x y : C}
    (h : x ≤ y) : 0 < causalVolume x y := by
  unfold causalVolume
  apply Finset.card_pos.mpr
  exact ⟨x, mem_causalInterval_left h⟩

theorem causalPast_mono {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C]
    {x y : C} (h : x ≤ y) : causalPast x ⊆ causalPast y := by
  intro z hz
  simp only [causalPast, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact le_trans hz h

theorem causalFuture_mono {C : Type*} [CausalSet C] [Fintype C] [DecidableLE C]
    {x y : C} (h : x ≤ y) : causalFuture y ⊆ causalFuture x := by
  intro z hz
  simp only [causalFuture, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact le_trans h hz

opaque CausalSetDeterminesGeometry : Prop

axiom order_plus_number_eq_geometry : CausalSetDeterminesGeometry

opaque BekensteinConstrainsCausetSize : Prop

axiom bekenstein_constrains_causet_size : BekensteinConstrainsCausetSize

end PhysProof.Pregeometry
