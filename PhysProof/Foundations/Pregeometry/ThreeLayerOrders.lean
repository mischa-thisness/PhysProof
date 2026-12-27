import PhysProof.Linter
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Chain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Three-layer partial orders — bottom-middle and middle-top relations, with all of the bottom below all of the top, give orders of height at most three; fixed disjoint layers give exactly `2 ^ (|B| (|A| + |C|))` labelled orders. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Finset

variable {α : Type*}

def LayerRel (A B C : Finset α) (R S : α → α → Prop) (x y : α) : Prop :=
  (x ∈ A ∧ y ∈ B ∧ R x y) ∨ (x ∈ B ∧ y ∈ C ∧ S x y) ∨ (x ∈ A ∧ y ∈ C)

theorem layerRel_trans {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {R S : α → α → Prop} {x y z : α}
    (h₁ : LayerRel A B C R S x y) (h₂ : LayerRel A B C R S y z) : LayerRel A B C R S x z := by
  have ab := @(Finset.disjoint_left.mp hAB)
  have ac := @(Finset.disjoint_left.mp hAC)
  have bc := @(Finset.disjoint_left.mp hBC)
  rcases h₁ with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩ <;>
    rcases h₂ with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩ | ⟨h3, h4⟩
  · exact absurd h2 (ab h3)
  · exact Or.inr (Or.inr ⟨h1, h4⟩)
  · exact absurd h2 (ab h3)
  · exact absurd h2 (ac h3)
  · exact absurd h2 (bc h3)
  · exact absurd h2 (ac h3)
  · exact absurd h2 (ac h3)
  · exact absurd h2 (bc h3)
  · exact absurd h2 (ac h3)

theorem layerRel_irrefl {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) {R S : α → α → Prop} (x : α) : ¬ LayerRel A B C R S x x := by
  rintro (⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩)
  · exact Finset.disjoint_left.mp hAB h1 h2
  · exact Finset.disjoint_left.mp hBC h1 h2
  · exact Finset.disjoint_left.mp hAC h1 h2

def layeredOrder (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (R S : α → α → Prop) : PartialOrder α where
  le x y := x = y ∨ LayerRel A B C R S x y
  le_refl x := Or.inl rfl
  le_trans x y z := by
    rintro (rfl | h₁) (rfl | h₂)
    · exact Or.inl rfl
    · exact Or.inr h₂
    · exact Or.inr h₁
    · exact Or.inr (layerRel_trans hAB hAC hBC h₁ h₂)
  le_antisymm x y := by
    rintro (rfl | h₁) (h | h₂)
    · rfl
    · rfl
    · exact h.symm
    · exact absurd (layerRel_trans hAB hAC hBC h₁ h₂) (layerRel_irrefl hAB hAC hBC x)

section

variable {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
  (R S : α → α → Prop)

theorem layeredOrder_le (x y : α) :
    (layeredOrder A B C hAB hAC hBC R S).le x y ↔ x = y ∨ LayerRel A B C R S x y :=
  Iff.rfl

theorem layeredOrder_lt (x y : α) :
    (layeredOrder A B C hAB hAC hBC R S).lt x y ↔ LayerRel A B C R S x y := by
  constructor
  · rintro ⟨rfl | h, h'⟩
    · exact absurd (Or.inl rfl) h'
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | h')
    · exact layerRel_irrefl hAB hAC hBC _ h
    · exact layerRel_irrefl hAB hAC hBC _ (layerRel_trans hAB hAC hBC h h')

theorem layeredOrder_bottom_lt_top {a c : α} (ha : a ∈ A) (hc : c ∈ C) :
    (layeredOrder A B C hAB hAC hBC R S).lt a c :=
  (layeredOrder_lt hAB hAC hBC R S a c).mpr (Or.inr (Or.inr ⟨ha, hc⟩))

theorem layeredOrder_lt_bottom_middle {a b : α} (ha : a ∈ A) (hb : b ∈ B) :
    (layeredOrder A B C hAB hAC hBC R S).lt a b ↔ R a b := by
  rw [layeredOrder_lt]
  constructor
  · rintro (⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩)
    · exact h
    · exact absurd h (Finset.disjoint_left.mp hAB ha)
    · exact absurd h (Finset.disjoint_left.mp hBC hb)
  · exact fun h => Or.inl ⟨ha, hb, h⟩

theorem layeredOrder_lt_middle_top {b c : α} (hb : b ∈ B) (hc : c ∈ C) :
    (layeredOrder A B C hAB hAC hBC R S).lt b c ↔ S b c := by
  rw [layeredOrder_lt]
  constructor
  · rintro (⟨h, -⟩ | ⟨-, -, h⟩ | ⟨h, -⟩)
    · exact absurd hb (Finset.disjoint_left.mp hAB h)
    · exact h
    · exact absurd hb (Finset.disjoint_left.mp hAB h)
  · exact fun h => Or.inr (Or.inl ⟨hb, hc, h⟩)

open Classical in
theorem layeredOrder_chain_card_le_three (s : Finset α)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (layeredOrder A B C hAB hAC hBC R S).lt x y ∨
      (layeredOrder A B C hAB hAC hBC R S).lt y x) : s.card ≤ 3 := by
  let lev : α → ℕ := fun x => if x ∈ A then 0 else if x ∈ B then 1 else 2
  have mono : ∀ x y, (layeredOrder A B C hAB hAC hBC R S).lt x y → lev x < lev y := by
    intro x y h
    rw [layeredOrder_lt] at h
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, h2⟩
    · simp [lev, h1, h2, Finset.disjoint_right.mp hAB h2]
    · simp [lev, h1, Finset.disjoint_right.mp hAB h1, Finset.disjoint_right.mp hAC h2,
        Finset.disjoint_right.mp hBC h2]
    · simp [lev, h1, Finset.disjoint_right.mp hAC h2, Finset.disjoint_right.mp hBC h2]
  have hc : s.card ≤ (Finset.range 3).card := by
    refine Finset.card_le_card_of_injOn lev ?_ ?_
    · intro x _
      simp only [lev, Finset.coe_range, Set.mem_Iio]
      split_ifs <;> omega
    · intro x hx y hy hxy
      by_contra hne
      rcases hs x hx y hy hne with h | h
      · exact absurd (mono _ _ h) (by omega)
      · exact absurd (mono _ _ h) (by omega)
  simpa using hc

end

theorem layeredOrder_eq_iff {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) (R S R' S' : α → α → Prop) :
    layeredOrder A B C hAB hAC hBC R S = layeredOrder A B C hAB hAC hBC R' S' ↔
      (∀ a ∈ A, ∀ b ∈ B, (R a b ↔ R' a b)) ∧ (∀ b ∈ B, ∀ c ∈ C, (S b c ↔ S' b c)) := by
  constructor
  · intro h
    refine ⟨fun a ha b hb => ?_, fun b hb c hc => ?_⟩
    · rw [← layeredOrder_lt_bottom_middle hAB hAC hBC R S ha hb, h,
        layeredOrder_lt_bottom_middle hAB hAC hBC R' S' ha hb]
    · rw [← layeredOrder_lt_middle_top hAB hAC hBC R S hb hc, h,
        layeredOrder_lt_middle_top hAB hAC hBC R' S' hb hc]
  · rintro ⟨h1, h2⟩
    refine PartialOrder.ext_lt fun x y => ?_
    refine (layeredOrder_lt hAB hAC hBC R S x y).trans
      (Iff.trans ?_ (layeredOrder_lt hAB hAC hBC R' S' x y).symm)
    unfold LayerRel
    refine or_congr ?_ (or_congr ?_ Iff.rfl)
    · exact and_congr_right fun ha => and_congr_right fun hb => h1 x ha y hb
    · exact and_congr_right fun hb => and_congr_right fun hc => h2 x hb y hc

def layeredOrders (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) : Set (PartialOrder α) :=
  {P | ∃ R S : α → α → Prop, P = layeredOrder A B C hAB hAC hBC R S}

theorem finite_partialOrder [Finite α] : Finite (PartialOrder α) := by
  refine Finite.of_injective (fun P : PartialOrder α => P.lt) fun P Q h => ?_
  exact PartialOrder.ext_lt fun x y => iff_of_eq (congrFun (congrFun h x) y)

open Classical in
theorem layeredOrders_ncard {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C)
    (hBC : Disjoint B C) :
    (layeredOrders A B C hAB hAC hBC).ncard = 2 ^ (B.card * (A.card + C.card)) := by
  let f : Finset (α × α) → PartialOrder α := fun E =>
    layeredOrder A B C hAB hAC hBC (fun x y => (x, y) ∈ E) (fun x y => (x, y) ∈ E)
  let T : Finset (α × α) := A ×ˢ B ∪ B ×ˢ C
  have hdisj : Disjoint (A ×ˢ B) (B ×ˢ C) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have himg : layeredOrders A B C hAB hAC hBC = f '' (T.powerset : Set (Finset (α × α))) := by
    ext P
    constructor
    · rintro ⟨R, S, rfl⟩
      refine ⟨T.filter (fun p => (p.1 ∈ A ∧ R p.1 p.2) ∨ (p.1 ∈ B ∧ S p.1 p.2)), ?_, ?_⟩
      · exact Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
      · refine (layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mpr ⟨fun a ha b hb => ?_,
          fun b hb c hc => ?_⟩
        · simp [T, ha, hb, Finset.disjoint_left.mp hAB ha]
        · simp [T, hb, hc, Finset.disjoint_right.mp hAB hb]
    · rintro ⟨E, -, rfl⟩
      exact ⟨_, _, rfl⟩
  have hinj : Set.InjOn f (T.powerset : Set (Finset (α × α))) := by
    intro E hE F hF h
    have hE' : E ⊆ T := by simpa using hE
    have hF' : F ⊆ T := by simpa using hF
    obtain ⟨h1, h2⟩ := (layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mp h
    have key : ∀ p ∈ T, (p ∈ E ↔ p ∈ F) := by
      rintro ⟨x, y⟩ hp
      rcases Finset.mem_union.mp hp with hp | hp
      · exact h1 x (Finset.mem_product.mp hp).1 y (Finset.mem_product.mp hp).2
      · exact h2 x (Finset.mem_product.mp hp).1 y (Finset.mem_product.mp hp).2
    ext p
    exact ⟨fun hp => (key p (hE' hp)).mp hp, fun hp => (key p (hF' hp)).mpr hp⟩
  rw [himg, hinj.ncard_image, Set.ncard_coe_finset, Finset.card_powerset,
    Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  congr 1
  ring

theorem two_pow_le_card_partialOrder [Finite α] {A B C : Finset α} (hAB : Disjoint A B)
    (hAC : Disjoint A C) (hBC : Disjoint B C) :
    2 ^ (B.card * (A.card + C.card)) ≤ Nat.card (PartialOrder α) := by
  haveI := finite_partialOrder (α := α)
  rw [← layeredOrders_ncard hAB hAC hBC]
  exact Set.ncard_le_card _

theorem two_pow_half_mul_half_le_card_partialOrder (n : ℕ) :
    2 ^ ((n / 2) * ((n + 1) / 2)) ≤ Nat.card (PartialOrder (Fin n)) := by
  classical
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Fin n))) (n := n / 2) (by simp; omega)
  have h := two_pow_le_card_partialOrder (A := (∅ : Finset (Fin n))) (B := B) (C := Bᶜ)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) disjoint_compl_right
  rw [Finset.card_compl, hB, Finset.card_empty, Fintype.card_fin, zero_add,
    show n - n / 2 = (n + 1) / 2 by omega] at h
  exact h

theorem layeredOrders_ncard_fin_four :
    (layeredOrders ({0} : Finset (Fin 4)) {1, 2} {3} (by decide) (by decide) (by decide)).ncard
      = 16 := by
  rw [layeredOrders_ncard]
  rfl

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.layeredOrder_chain_card_le_three
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.layeredOrder_eq_iff
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.layeredOrders_ncard
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.two_pow_half_mul_half_le_card_partialOrder
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.layeredOrder_chain_card_le_three
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.layeredOrder_eq_iff
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.layeredOrders_ncard
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.two_pow_half_mul_half_le_card_partialOrder
