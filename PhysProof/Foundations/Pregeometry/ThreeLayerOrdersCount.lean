import PhysProof.Linter
import PhysProof.Foundations.Pregeometry.ThreeLayerOrders
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Finset.Sigma
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Full three-layer partial orders — if the middle layer is non-empty and each middle point has a lower and an upper neighbour, the order determines its layers; this gives a lower bound on the count for each choice of layer sizes. -/

namespace PhysProof.Pregeometry.ThreeLayer

open Finset

variable {α : Type*}

def IsFullLayering (A B C : Finset α) (R S : α → α → Prop) : Prop :=
  (∀ x, x ∈ A ∨ x ∈ B ∨ x ∈ C) ∧ B.Nonempty ∧ (∀ b ∈ B, ∃ a ∈ A, R a b) ∧
    ∀ b ∈ B, ∃ c ∈ C, S b c

def FullThreeLayer (P : PartialOrder α) : Prop :=
  ∃ (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop), IsFullLayering A B C R S ∧ P = layeredOrder A B C hAB hAC hBC R S

section

variable {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
  {R S : α → α → Prop}

theorem mem_bottom_iff (h : IsFullLayering A B C R S) (x : α) :
    x ∈ A ↔ ¬ ∃ y, (layeredOrder A B C hAB hAC hBC R S).lt y x := by
  obtain ⟨hcov, ⟨b, hb⟩, hlow, -⟩ := h
  constructor
  · rintro hx ⟨y, hy⟩
    rw [layeredOrder_lt] at hy
    rcases hy with ⟨-, h2, -⟩ | ⟨-, h2, -⟩ | ⟨-, h2⟩
    · exact Finset.disjoint_left.mp hAB hx h2
    · exact Finset.disjoint_left.mp hAC hx h2
    · exact Finset.disjoint_left.mp hAC hx h2
  · intro hx
    rcases hcov x with h | h | h
    · exact h
    · obtain ⟨a, ha, hr⟩ := hlow x h
      exact absurd ⟨a, (layeredOrder_lt_bottom_middle hAB hAC hBC R S ha h).mpr hr⟩ hx
    · obtain ⟨a, ha, -⟩ := hlow b hb
      exact absurd ⟨a, layeredOrder_bottom_lt_top hAB hAC hBC R S ha h⟩ hx

theorem mem_top_iff (h : IsFullLayering A B C R S) (x : α) :
    x ∈ C ↔ ¬ ∃ y, (layeredOrder A B C hAB hAC hBC R S).lt x y := by
  obtain ⟨hcov, ⟨b, hb⟩, -, hup⟩ := h
  constructor
  · rintro hx ⟨y, hy⟩
    rw [layeredOrder_lt] at hy
    rcases hy with ⟨h2, -⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
    · exact Finset.disjoint_left.mp hAC h2 hx
    · exact Finset.disjoint_left.mp hBC h2 hx
    · exact Finset.disjoint_left.mp hAC h2 hx
  · intro hx
    rcases hcov x with h | h | h
    · obtain ⟨c, hc, -⟩ := hup b hb
      exact absurd ⟨c, layeredOrder_bottom_lt_top hAB hAC hBC R S h hc⟩ hx
    · obtain ⟨c, hc, hs⟩ := hup x h
      exact absurd ⟨c, (layeredOrder_lt_middle_top hAB hAC hBC R S h hc).mpr hs⟩ hx
    · exact h

include hAB hBC in
theorem mem_middle_iff (h : IsFullLayering A B C R S) (x : α) :
    x ∈ B ↔ x ∉ A ∧ x ∉ C := by
  constructor
  · exact fun hx => ⟨Finset.disjoint_right.mp hAB hx, Finset.disjoint_left.mp hBC hx⟩
  · rintro ⟨h1, h2⟩
    rcases h.1 x with h | h | h
    · exact absurd h h1
    · exact h
    · exact absurd h h2

end

theorem layers_determined {A B C A' B' C' : Finset α}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hAB' : Disjoint A' B') (hAC' : Disjoint A' C') (hBC' : Disjoint B' C')
    {R S R' S' : α → α → Prop}
    (h : IsFullLayering A B C R S) (h' : IsFullLayering A' B' C' R' S')
    (he : layeredOrder A B C hAB hAC hBC R S = layeredOrder A' B' C' hAB' hAC' hBC' R' S') :
    A = A' ∧ B = B' ∧ C = C' := by
  have hA : A = A' := by
    ext x
    rw [mem_bottom_iff hAB hAC hBC h, mem_bottom_iff hAB' hAC' hBC' h', he]
  have hC : C = C' := by
    ext x
    rw [mem_top_iff hAB hAC hBC h, mem_top_iff hAB' hAC' hBC' h', he]
  refine ⟨hA, ?_, hC⟩
  ext x
  rw [mem_middle_iff hAB hBC h, mem_middle_iff hAB' hBC' h', hA, hC]

theorem fullThreeLayer_has_chain {P : PartialOrder α} (h : FullThreeLayer P) :
    ∃ x y z, P.lt x y ∧ P.lt y z := by
  obtain ⟨A, B, C, hAB, hAC, hBC, R, S, ⟨-, ⟨b, hb⟩, hlow, hup⟩, rfl⟩ := h
  obtain ⟨a, ha, hr⟩ := hlow b hb
  obtain ⟨c, hc, hs⟩ := hup b hb
  exact ⟨a, b, c, (layeredOrder_lt_bottom_middle hAB hAC hBC R S ha hb).mpr hr,
    (layeredOrder_lt_middle_top hAB hAC hBC R S hb hc).mpr hs⟩

section

variable [Fintype α] [DecidableEq α]

def neighbourChoices (B D : Finset α) : Finset (α → Finset α) :=
  Fintype.piFinset fun b => if b ∈ B then D.powerset.erase ∅ else {∅}

theorem card_neighbourChoices (B D : Finset α) :
    (neighbourChoices B D).card = (2 ^ D.card - 1) ^ B.card := by
  have h : ∀ b : α, (if b ∈ B then D.powerset.erase ∅ else {∅} : Finset (Finset α)).card =
      if b ∈ B then 2 ^ D.card - 1 else 1 := by
    intro b
    split_ifs
    · rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset D), Finset.card_powerset]
    · rfl
  rw [neighbourChoices, Fintype.card_piFinset, Finset.prod_congr rfl fun b _ => h b,
    Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

theorem neighbourChoices_mem {B D : Finset α} {L : α → Finset α} (hL : L ∈ neighbourChoices B D) :
    (∀ b ∈ B, L b ⊆ D ∧ (L b).Nonempty) ∧ ∀ b, b ∉ B → L b = ∅ := by
  rw [neighbourChoices, Fintype.mem_piFinset] at hL
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h := hL b
    rw [if_pos hb, Finset.mem_erase, Finset.mem_powerset] at h
    exact ⟨h.2, Finset.nonempty_iff_ne_empty.mpr h.1⟩
  · have h := hL b
    rw [if_neg hb, Finset.mem_singleton] at h
    exact h

theorem neighbourChoices_ext {B D : Finset α} {L L' : α → Finset α}
    (hL : L ∈ neighbourChoices B D) (hL' : L' ∈ neighbourChoices B D)
    (h : ∀ b ∈ B, ∀ d ∈ D, (d ∈ L b ↔ d ∈ L' b)) : L = L' := by
  obtain ⟨h1, h2⟩ := neighbourChoices_mem hL
  obtain ⟨h1', h2'⟩ := neighbourChoices_mem hL'
  funext b
  by_cases hb : b ∈ B
  · ext d
    exact ⟨fun hd => (h b hb d ((h1 b hb).1 hd)).mp hd,
      fun hd => (h b hb d ((h1' b hb).1 hd)).mpr hd⟩
  · rw [h2 b hb, h2' b hb]

abbrev LayerCode (α : Type*) : Type _ :=
  Σ _ : Finset α, Σ _ : Finset α, (α → Finset α) × (α → Finset α)

def layerCodes (α : Type*) [Fintype α] [DecidableEq α] (m k : ℕ) : Finset (LayerCode α) :=
  (Finset.powersetCard m Finset.univ).sigma fun B =>
    (Finset.powersetCard k Bᶜ).sigma fun A =>
      neighbourChoices B A ×ˢ neighbourChoices B (A ∪ B)ᶜ

theorem card_layerCodes (m k : ℕ) :
    (layerCodes α m k).card = (Fintype.card α).choose m * ((Fintype.card α - m).choose k *
      ((2 ^ k - 1) ^ m * (2 ^ (Fintype.card α - m - k) - 1) ^ m)) := by
  rw [layerCodes, Finset.card_sigma]
  have inner : ∀ B ∈ Finset.powersetCard m (Finset.univ : Finset α),
      ((Finset.powersetCard k Bᶜ).sigma fun A =>
        neighbourChoices B A ×ˢ neighbourChoices B (A ∪ B)ᶜ).card =
      (Fintype.card α - m).choose k *
        ((2 ^ k - 1) ^ m * (2 ^ (Fintype.card α - m - k) - 1) ^ m) := by
    intro B hB
    have hBm := (Finset.mem_powersetCard.mp hB).2
    rw [Finset.card_sigma]
    have inner2 : ∀ A ∈ Finset.powersetCard k Bᶜ,
        (neighbourChoices B A ×ˢ neighbourChoices B (A ∪ B)ᶜ).card =
        (2 ^ k - 1) ^ m * (2 ^ (Fintype.card α - m - k) - 1) ^ m := by
      intro A hA
      obtain ⟨hAB, hAk⟩ := Finset.mem_powersetCard.mp hA
      have hd : Disjoint A B := by
        rw [Finset.disjoint_left]
        exact fun x hx => Finset.mem_compl.mp (hAB hx)
      rw [Finset.card_product, card_neighbourChoices, card_neighbourChoices, hAk, hBm,
        Finset.card_compl, Finset.card_union_of_disjoint hd, hAk, hBm,
        show Fintype.card α - (k + m) = Fintype.card α - m - k by omega]
    rw [Finset.sum_congr rfl inner2, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_compl, hBm, smul_eq_mul]
  rw [Finset.sum_congr rfl inner, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    smul_eq_mul]

def decodeLayers (c : LayerCode α) : PartialOrder α :=
  layeredOrder (c.2.1 \ c.1) c.1 (c.2.1 ∪ c.1)ᶜ Finset.sdiff_disjoint
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union] at hx hx'
      exact hx' (Or.inl hx.1))
    (by
      rw [Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_compl, Finset.mem_union] at hx'
      exact hx' (Or.inr hx))
    (fun a b => a ∈ c.2.2.1 b) (fun b d => d ∈ c.2.2.2 b)

theorem layerCodes_full {m k : ℕ} (hm : 0 < m) {c : LayerCode α} (hc : c ∈ layerCodes α m k) :
    c.2.1 \ c.1 = c.2.1 ∧ c.2.2.1 ∈ neighbourChoices c.1 c.2.1 ∧
      c.2.2.2 ∈ neighbourChoices c.1 (c.2.1 ∪ c.1)ᶜ ∧
      IsFullLayering (c.2.1 \ c.1) c.1 (c.2.1 ∪ c.1)ᶜ
        (fun a b => a ∈ c.2.2.1 b) (fun b d => d ∈ c.2.2.2 b) := by
  obtain ⟨B, A, L, U⟩ := c
  simp only [layerCodes, Finset.mem_sigma, Finset.mem_product, Finset.mem_powersetCard] at hc
  obtain ⟨⟨-, hBm⟩, ⟨hAB, -⟩, hL, hU⟩ := hc
  have hd : A \ B = A := by
    rw [Finset.sdiff_eq_self_iff_disjoint, Finset.disjoint_left]
    exact fun x hx => Finset.mem_compl.mp (hAB hx)
  refine ⟨hd, hL, hU, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [Finset.mem_sdiff, Finset.mem_compl, Finset.mem_union]
    tauto
  · exact Finset.card_pos.mp (hBm ▸ hm)
  · intro b hb
    obtain ⟨h1, a, ha⟩ := (neighbourChoices_mem hL).1 b hb
    exact ⟨a, hd.symm ▸ h1 ha, ha⟩
  · intro b hb
    obtain ⟨h1, a, ha⟩ := (neighbourChoices_mem hU).1 b hb
    exact ⟨a, h1 ha, ha⟩

theorem decodeLayers_injOn {m k : ℕ} (hm : 0 < m) :
    Set.InjOn decodeLayers (layerCodes α m k : Set (LayerCode α)) := by
  intro c hc c' hc' h
  obtain ⟨hd, hL, hU, hf⟩ := layerCodes_full hm (Finset.mem_coe.mp hc)
  obtain ⟨hd', hL', hU', hf'⟩ := layerCodes_full hm (Finset.mem_coe.mp hc')
  obtain ⟨hA, hB, -⟩ := layers_determined _ _ _ _ _ _ hf hf' h
  rw [hd, hd'] at hA
  obtain ⟨B, A, L, U⟩ := c
  obtain ⟨B', A', L', U'⟩ := c'
  dsimp only at hA hB hL hU hL' hU' hd
  subst hA hB
  obtain ⟨h1, h2⟩ := (layeredOrder_eq_iff _ _ _ _ _ _ _).mp h
  dsimp only at h1 h2
  rw [hd] at h1
  have e1 : L = L' := neighbourChoices_ext hL hL' fun b hb a ha => h1 a ha b hb
  have e2 : U = U' := neighbourChoices_ext hU hU' fun b hb d hd => h2 b hb d hd
  subst e1 e2
  rfl

theorem choose_mul_choose_mul_pow_le_ncard {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (Fintype.card α).choose m * ((Fintype.card α - m).choose k *
      ((2 ^ k - 1) ^ m * (2 ^ (Fintype.card α - m - k) - 1) ^ m)) ≤
    {P : PartialOrder α | FullThreeLayer P}.ncard := by
  haveI := finite_partialOrder (α := α)
  rw [← card_layerCodes, ← Set.ncard_coe_finset, ← (decodeLayers_injOn hm).ncard_image]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro P ⟨c, hc, rfl⟩
  exact ⟨_, _, _, _, _, _, _, _, (layerCodes_full hm (Finset.mem_coe.mp hc)).2.2.2, rfl⟩

end

end PhysProof.Pregeometry.ThreeLayer

assert_no_sorry PhysProof.Pregeometry.ThreeLayer.layers_determined
assert_no_sorry PhysProof.Pregeometry.ThreeLayer.choose_mul_choose_mul_pow_le_ncard
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.layers_determined
assert_pure_kernel PhysProof.Pregeometry.ThreeLayer.choose_mul_choose_mul_pow_le_ncard
