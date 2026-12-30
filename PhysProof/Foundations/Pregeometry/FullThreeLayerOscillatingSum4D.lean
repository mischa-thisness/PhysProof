import PhysProof.Foundations.Pregeometry.ThreeLayerOscillatingSum4D
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersSharp

/-! Full Three-Layer 4D BD Oscillating Sum — Labelled full 3-layer posets on Fin n (counted once): ‖∑ e^{iβS₄}‖/|Full₃| → 0 iff |cos(2β/√6)| < 1. Excludes other layer counts, unlabelled orders, continuum limit & manifold dominance. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D

open PhysProof.Pregeometry
open PhysProof.Pregeometry.ThreeLayer
open PhysProof.Pregeometry.ThreeLayerOscillatingSum4D

open Classical in
def fullThreeLayerFinset (n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ThreeLayer.FullThreeLayer P}).toFinset

def fullThreeLayerOscillatingSum4D (n maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ fullThreeLayerFinset n,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def fullThreeLayerOscillatingAvg4D (n maxK : ℕ) (β : ℝ) : ℝ :=
  ‖fullThreeLayerOscillatingSum4D n maxK β‖ / ((fullThreeLayerFinset n).card : ℝ)

def partBot {n : ℕ} (f : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun x => f x = 0

def partMid {n : ℕ} (f : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun x => f x = 1

def partTop {n : ℕ} (f : Fin n → Fin 3) : Finset (Fin n) :=
  Finset.univ.filter fun x => f x = 2

theorem partLayers_disjoint {n : ℕ} (f : Fin n → Fin 3) :
    Disjoint (partBot f) (partMid f) ∧
    Disjoint (partBot f) (partTop f) ∧
    Disjoint (partMid f) (partTop f) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;>
    intro x h1 h2 <;>
    simp only [partBot, partMid, partTop, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 <;>
    omega

def validThreeLayerPartitions (n : ℕ) : Finset (Fin n → Fin 3) :=
  Finset.univ.filter fun f =>
    (partBot f).Nonempty ∧ (partMid f).Nonempty ∧ (partTop f).Nonempty

def IsFullThreeLayerWith {α : Type*}
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (P : PartialOrder α) : Prop :=
  ∃ R S : α → α → Prop,
    ThreeLayer.IsFullLayering A B C R S ∧
      P = ThreeLayer.layeredOrder A B C hAB hAC hBC R S

open Classical in
def fullLayeredOrdersFinset {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Finset (PartialOrder α) :=
  (layeredOrdersFinset A B C hAB hAC hBC).filter (IsFullThreeLayerWith A B C hAB hAC hBC)

open Classical in
def nonFullLayeredOrdersFinset {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Finset (PartialOrder α) :=
  (layeredOrdersFinset A B C hAB hAC hBC).filter fun P =>
    ¬ IsFullThreeLayerWith A B C hAB hAC hBC P

def fullLayeredOscillatingSum4D {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ fullLayeredOrdersFinset A B C hAB hAC hBC,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def fullLayeredOrdersOfPartition {n : ℕ} (f : Fin n → Fin 3) : Finset (PartialOrder (Fin n)) :=
  fullLayeredOrdersFinset (partBot f) (partMid f) (partTop f)
    (partLayers_disjoint f).1 (partLayers_disjoint f).2.1 (partLayers_disjoint f).2.2

def fullLayeredOscillatingSum4DOfPartition {n : ℕ} (f : Fin n → Fin 3) (maxK : ℕ) (β : ℝ) : ℂ :=
  fullLayeredOscillatingSum4D (partBot f) (partMid f) (partTop f)
    (partLayers_disjoint f).1 (partLayers_disjoint f).2.1 (partLayers_disjoint f).2.2
    maxK β

private theorem partLayers_cover {n : ℕ} (f : Fin n → Fin 3) (x : Fin n) :
    x ∈ partBot f ∨ x ∈ partMid f ∨ x ∈ partTop f := by
  simp only [partBot, partMid, partTop, Finset.mem_filter, Finset.mem_univ, true_and]
  have h : f x = 0 ∨ f x = 1 ∨ f x = 2 := by
    match hfx : f x with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; left; rfl
    | ⟨2, _⟩ => right; right; rfl
  exact h

private theorem partLayers_card_sum {n : ℕ} (f : Fin n → Fin 3) :
    (partBot f).card + (partMid f).card + (partTop f).card = n := by
  have hd := partLayers_disjoint f
  have hd12 : Disjoint (partBot f ∪ partMid f) (partTop f) :=
    Finset.disjoint_union_left.mpr ⟨hd.2.1, hd.2.2⟩
  have hunion : partBot f ∪ partMid f ∪ partTop f = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    rcases partLayers_cover f x with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hcard := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hd12, Finset.card_union_of_disjoint hd.1,
    Finset.card_univ, Fintype.card_fin] at hcard
  exact hcard

private theorem partLayers_ext {n : ℕ} {f₁ f₂ : Fin n → Fin 3}
    (hA : partBot f₁ = partBot f₂) (hB : partMid f₁ = partMid f₂)
    (hC : partTop f₁ = partTop f₂) : f₁ = f₂ := by
  funext x
  rcases partLayers_cover f₁ x with hx | hx | hx
  · have hx2 : x ∈ partBot f₂ := hA ▸ hx
    simp only [partBot, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    exact hx.trans hx2.symm
  · have hx2 : x ∈ partMid f₂ := hB ▸ hx
    simp only [partMid, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    exact hx.trans hx2.symm
  · have hx2 : x ∈ partTop f₂ := hC ▸ hx
    simp only [partTop, Finset.mem_filter, Finset.mem_univ, true_and] at hx hx2
    exact hx.trans hx2.symm

theorem mem_fullThreeLayerFinset {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ fullThreeLayerFinset n ↔ ThreeLayer.FullThreeLayer P := by
  unfold fullThreeLayerFinset
  exact Set.Finite.mem_toFinset _

theorem card_fullThreeLayerFinset (n : ℕ) :
    (fullThreeLayerFinset n).card = ThreeLayer.threeLayerCount n := by
  have : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  unfold fullThreeLayerFinset ThreeLayer.threeLayerCount
  exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

theorem fullThreeLayerFinset_nonempty_iff (n : ℕ) :
    (fullThreeLayerFinset n).Nonempty ↔ 3 ≤ n := by
  constructor
  · rintro ⟨P, hP⟩
    obtain ⟨x, y, z, hxy, hyz⟩ :=
      ThreeLayer.fullThreeLayer_has_chain (mem_fullThreeLayerFinset.mp hP)
    have hxy' := (P.lt_iff_le_not_ge x y).mp hxy
    have hyz' := (P.lt_iff_le_not_ge y z).mp hyz
    have hxy_ne : x ≠ y := fun h => hxy'.2 (h ▸ P.le_refl y)
    have hyz_ne : y ≠ z := fun h => hyz'.2 (h ▸ P.le_refl z)
    have hxz_ne : x ≠ z := fun h => hxy'.2 (h ▸ hyz'.1)
    have hcard : ({x, y, z} : Finset (Fin n)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hyz_ne]
      · simp [hxy_ne, hxz_ne]
    have hle : ({x, y, z} : Finset (Fin n)).card ≤ n := by
      simpa [Fintype.card_fin] using Finset.card_le_univ ({x, y, z} : Finset (Fin n))
    exact hcard ▸ hle
  · intro hn
    let A : Finset (Fin n) := {⟨0, by omega⟩}
    let B : Finset (Fin n) := {⟨1, by omega⟩}
    let C : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 2 ≤ i.val
    have hAB : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A, B, Finset.mem_singleton] at hx1 hx2
      have hval := congrArg Fin.val (hx1.symm.trans hx2)
      dsimp only at hval
      omega
    have hAC : Disjoint A C := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [A, C, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1] at hx2
      dsimp only at hx2
      omega
    have hBC : Disjoint B C := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [B, C, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and] at hx1 hx2
      rw [hx1] at hx2
      dsimp only at hx2
      omega
    have hfull : ThreeLayer.IsFullLayering A B C (fun _ _ => True) (fun _ _ => True) := by
      refine ⟨fun x => ?_, ⟨⟨1, by omega⟩, Finset.mem_singleton_self _⟩,
        fun _ _ => ⟨⟨0, by omega⟩, Finset.mem_singleton_self _, trivial⟩,
        fun _ _ => ⟨⟨2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, trivial⟩⟩
      by_cases h0 : x.val = 0
      · left; exact Finset.mem_singleton.mpr (Fin.ext h0)
      · by_cases h1 : x.val = 1
        · right; left; exact Finset.mem_singleton.mpr (Fin.ext h1)
        · right; right; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    exact ⟨ThreeLayer.layeredOrder A B C hAB hAC hBC (fun _ _ => True) (fun _ _ => True),
      mem_fullThreeLayerFinset.mpr ⟨A, B, C, hAB, hAC, hBC, _, _, hfull, rfl⟩⟩

theorem card_fullThreeLayerFinset_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < (fullThreeLayerFinset n).card :=
  Finset.card_pos.mpr ((fullThreeLayerFinset_nonempty_iff n).mpr hn)

theorem fullLayeredOrdersOfPartition_pairwiseDisjoint (n : ℕ) :
    ((validThreeLayerPartitions n : Set (Fin n → Fin 3))).PairwiseDisjoint
      fullLayeredOrdersOfPartition := by
  classical
  intro f₁ _ f₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro P hP1 hP2
  unfold fullLayeredOrdersOfPartition fullLayeredOrdersFinset at hP1 hP2
  obtain ⟨R₁, S₁, hf₁, hP1eq⟩ := (Finset.mem_filter.mp hP1).2
  obtain ⟨R₂, S₂, hf₂, hP2eq⟩ := (Finset.mem_filter.mp hP2).2
  obtain ⟨hA, hB, hC⟩ :=
    ThreeLayer.layers_determined _ _ _ _ _ _ hf₁ hf₂ (hP1eq.symm.trans hP2eq)
  exact hne (partLayers_ext hA hB hC)

theorem fullThreeLayerFinset_eq_disjiUnion (n : ℕ) :
    fullThreeLayerFinset n =
      (validThreeLayerPartitions n).disjiUnion fullLayeredOrdersOfPartition
        (fullLayeredOrdersOfPartition_pairwiseDisjoint n) := by
  classical
  ext P
  rw [mem_fullThreeLayerFinset, Finset.mem_disjiUnion]
  constructor
  · rintro ⟨A, B, C, hAB, hAC, hBC, R, S, hfull, rfl⟩
    have hf_ex : ∃ f : Fin n → Fin 3, partBot f = A ∧ partMid f = B ∧ partTop f = C := by
      refine ⟨fun x => if x ∈ A then 0 else if x ∈ B then 1 else 2, ?_, ?_, ?_⟩
      · ext x
        simp only [partBot, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hxA hxB <;> simp [hxA]
      · ext x
        simp only [partMid, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hxA hxB
        · exact ⟨fun h => absurd h (by decide),
            fun hxB' => absurd hxB' (Finset.disjoint_left.mp hAB hxA)⟩
        · simp [hxB]
        · simp [hxB]
      · ext x
        simp only [partTop, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hxA hxB
        · exact ⟨fun h => absurd h (by decide),
            fun hxC => absurd hxC (Finset.disjoint_left.mp hAC hxA)⟩
        · exact ⟨fun h => absurd h (by decide),
            fun hxC => absurd hxC (Finset.disjoint_left.mp hBC hxB)⟩
        · rcases hfull.1 x with h | h | h
          · exact absurd h hxA
          · exact absurd h hxB
          · simp [h]
    obtain ⟨f, hBot, hMid, hTop⟩ := hf_ex
    obtain ⟨b, hb⟩ := hfull.2.1
    obtain ⟨a, ha, -⟩ := hfull.2.2.1 b hb
    obtain ⟨c, hc, -⟩ := hfull.2.2.2 b hb
    have hf_mem : f ∈ validThreeLayerPartitions n := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · rw [hBot]; exact ⟨a, ha⟩
      · rw [hMid]; exact ⟨b, hb⟩
      · rw [hTop]; exact ⟨c, hc⟩
    refine ⟨f, hf_mem, ?_⟩
    unfold fullLayeredOrdersOfPartition fullLayeredOrdersFinset
    subst hBot hMid hTop
    exact Finset.mem_filter.mpr ⟨mem_layeredOrdersFinset.mpr ⟨R, S, rfl⟩, ⟨R, S, hfull, rfl⟩⟩
  · rintro ⟨f, -, hP⟩
    unfold fullLayeredOrdersOfPartition fullLayeredOrdersFinset at hP
    obtain ⟨R, S, hfull, rfl⟩ := (Finset.mem_filter.mp hP).2
    exact ⟨_, _, _, _, _, _, R, S, hfull, rfl⟩

theorem fullThreeLayerOscillatingSum4D_eq_sum_partitions (n maxK : ℕ) (β : ℝ) :
    fullThreeLayerOscillatingSum4D n maxK β =
      ∑ f ∈ validThreeLayerPartitions n, fullLayeredOscillatingSum4DOfPartition f maxK β := by
  unfold fullThreeLayerOscillatingSum4D
  rw [fullThreeLayerFinset_eq_disjiUnion, Finset.sum_disjiUnion]
  rfl

theorem card_fullLayeredOrdersFinset {α : Type*} [Fintype α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) (hB : B.Nonempty) :
    (fullLayeredOrdersFinset A B C hAB hAC hBC).card =
      (2 ^ A.card - 1) ^ B.card * (2 ^ C.card - 1) ^ B.card := by
  classical
  have hbij : (ThreeLayer.neighbourChoices B A ×ˢ ThreeLayer.neighbourChoices B C).card =
      (fullLayeredOrdersFinset A B C hAB hAC hBC).card := by
    refine Finset.card_bij
      (fun p _ => ThreeLayer.layeredOrder A B C hAB hAC hBC
        (fun a b => a ∈ p.1 b) (fun b c => c ∈ p.2 b))
      ?_ ?_ ?_
    · rintro ⟨L, U⟩ hp
      obtain ⟨hL, hU⟩ := Finset.mem_product.mp hp
      have hfull : ThreeLayer.IsFullLayering A B C
          (fun a b => a ∈ L b) (fun b c => c ∈ U b) := by
        refine ⟨hcov, hB, fun b hb => ?_, fun b hb => ?_⟩
        · obtain ⟨hsub, a, ha⟩ := (ThreeLayer.neighbourChoices_mem hL).1 b hb
          exact ⟨a, hsub ha, ha⟩
        · obtain ⟨hsub, c, hc⟩ := (ThreeLayer.neighbourChoices_mem hU).1 b hb
          exact ⟨c, hsub hc, hc⟩
      exact Finset.mem_filter.mpr ⟨mem_layeredOrdersFinset.mpr ⟨_, _, rfl⟩, ⟨_, _, hfull, rfl⟩⟩
    · rintro ⟨L₁, U₁⟩ hp₁ ⟨L₂, U₂⟩ hp₂ heq
      obtain ⟨hL₁, hU₁⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hL₂, hU₂⟩ := Finset.mem_product.mp hp₂
      obtain ⟨h1, h2⟩ := (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mp heq
      exact Prod.ext
        (ThreeLayer.neighbourChoices_ext hL₁ hL₂ fun b hb a ha => h1 a ha b hb)
        (ThreeLayer.neighbourChoices_ext hU₁ hU₂ fun b hb c hc => h2 b hb c hc)
    · intro P hP
      obtain ⟨R, S, hfull, rfl⟩ := (Finset.mem_filter.mp hP).2
      let L : α → Finset α := fun b => if b ∈ B then A.filter fun a => R a b else ∅
      let U : α → Finset α := fun b => if b ∈ B then C.filter fun c => S b c else ∅
      have hL : L ∈ ThreeLayer.neighbourChoices B A := by
        rw [ThreeLayer.neighbourChoices, Fintype.mem_piFinset]
        intro b
        by_cases hb : b ∈ B
        · rw [ite_eq_left hb, Finset.mem_erase, Finset.mem_powerset]
          obtain ⟨a, ha, hRab⟩ := hfull.2.2.1 b hb
          refine ⟨?_, ?_⟩
          · rw [Finset.ne_empty_iff_nonempty]
            exact ⟨a, by simp [L, hb, ha, hRab]⟩
          · simp only [L, hb, ↓reduceIte]
            exact Finset.filter_subset _ _
        · simp [L, hb]
      have hU : U ∈ ThreeLayer.neighbourChoices B C := by
        rw [ThreeLayer.neighbourChoices, Fintype.mem_piFinset]
        intro b
        by_cases hb : b ∈ B
        · rw [ite_eq_left hb, Finset.mem_erase, Finset.mem_powerset]
          obtain ⟨c, hc, hSbc⟩ := hfull.2.2.2 b hb
          refine ⟨?_, ?_⟩
          · rw [Finset.ne_empty_iff_nonempty]
            exact ⟨c, by simp [U, hb, hc, hSbc]⟩
          · simp only [U, hb, ↓reduceIte]
            exact Finset.filter_subset _ _
        · simp [U, hb]
      refine ⟨(L, U), Finset.mem_product.mpr ⟨hL, hU⟩, ?_⟩
      refine (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mpr ⟨fun a ha b hb => ?_,
        fun b hb c hc => ?_⟩
      · simp [L, ha, hb]
      · simp [U, hb, hc]
  rw [← hbij, Finset.card_product, ThreeLayer.card_neighbourChoices,
    ThreeLayer.card_neighbourChoices]

theorem threeLayerCount_eq_sum_partitions (n : ℕ) :
    ThreeLayer.threeLayerCount n =
      ∑ f ∈ validThreeLayerPartitions n,
        (2 ^ (partBot f).card - 1) ^ (partMid f).card *
          (2 ^ (partTop f).card - 1) ^ (partMid f).card := by
  rw [← card_fullThreeLayerFinset, fullThreeLayerFinset_eq_disjiUnion, Finset.card_disjiUnion]
  refine Finset.sum_congr rfl fun f hf => ?_
  exact card_fullLayeredOrdersFinset _ _ _ (partLayers_cover f) (Finset.mem_filter.mp hf).2.2.1

private theorem card_full_add_card_nonFull {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (fullLayeredOrdersFinset A B C hAB hAC hBC).card +
        (nonFullLayeredOrdersFinset A B C hAB hAC hBC).card =
      (layeredOrdersFinset A B C hAB hAC hBC).card := by
  classical
  unfold fullLayeredOrdersFinset nonFullLayeredOrdersFinset
  simpa using Finset.sum_filter_add_sum_filter_not
    (layeredOrdersFinset A B C hAB hAC hBC) (IsFullThreeLayerWith A B C hAB hAC hBC)
    (fun _ => (1 : ℕ))

theorem card_nonFullLayeredOrdersFinset_le {α : Type*} [Fintype α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) (hB : B.Nonempty) :
    ((nonFullLayeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      (B.card : ℝ) * (1 / (2 : ℝ) ^ A.card + 1 / (2 : ℝ) ^ C.card) *
        (2 : ℝ) ^ (B.card * (A.card + C.card)) := by
  have hsum := card_full_add_card_nonFull A B C hAB hAC hBC
  rw [card_fullLayeredOrdersFinset hAB hAC hBC hcov hB,
    card_layeredOrdersFinset A B C hAB hAC hBC] at hsum
  have hsumR : (((2 ^ A.card - 1) ^ B.card * (2 ^ C.card - 1) ^ B.card : ℕ) : ℝ) +
      ((nonFullLayeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      (2 : ℝ) ^ (B.card * (A.card + C.card)) := by
    exact_mod_cast hsum
  have hbpos : 1 ≤ B.card := Finset.card_pos.mpr hB
  have hb1 : (1 : ℝ) ≤ (B.card : ℝ) := by exact_mod_cast hbpos
  have hMnn : (0 : ℝ) ≤ (2 : ℝ) ^ (B.card * (A.card + C.card)) := by positivity
  by_cases ha0 : A.card = 0
  · have hzero : (2 ^ A.card - 1) ^ B.card = 0 := by
      rw [ha0, pow_zero, Nat.sub_self, zero_pow (by omega)]
    rw [hzero, zero_mul, Nat.cast_zero, zero_add] at hsumR
    rw [hsumR, ha0, pow_zero, div_one]
    have hc_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ C.card := by positivity
    have hge1 : (1 : ℝ) ≤ (B.card : ℝ) * (1 + 1 / (2 : ℝ) ^ C.card) := by nlinarith
    simpa [one_mul] using mul_le_mul_of_nonneg_right hge1
      (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (B.card * (0 + C.card)))
  · by_cases hc0 : C.card = 0
    · have hzero : (2 ^ C.card - 1) ^ B.card = 0 := by
        rw [hc0, pow_zero, Nat.sub_self, zero_pow (by omega)]
      rw [hzero, mul_zero, Nat.cast_zero, zero_add] at hsumR
      rw [hsumR, hc0, pow_zero, div_one]
      have ha_nn : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ A.card := by positivity
      have hge1 : (1 : ℝ) ≤ (B.card : ℝ) * (1 / (2 : ℝ) ^ A.card + 1) := by nlinarith
      simpa [one_mul] using mul_le_mul_of_nonneg_right hge1
        (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (B.card * (A.card + 0)))
    · have ha1 : 1 ≤ A.card := Nat.pos_of_ne_zero ha0
      have hc1 : 1 ≤ C.card := Nat.pos_of_ne_zero hc0
      have h2a_ge : (2 : ℝ) ≤ (2 : ℝ) ^ A.card := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) ha1)
      have h2c_ge : (2 : ℝ) ≤ (2 : ℝ) ^ C.card := by
        simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hc1)
      have h2a_pos : (0 : ℝ) < (2 : ℝ) ^ A.card := by positivity
      have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ C.card := by positivity
      let x : ℝ := 1 / (2 : ℝ) ^ A.card + 1 / (2 : ℝ) ^ C.card
      have hx1 : 1 / (2 : ℝ) ^ A.card ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2a_ge
      have hx2 : 1 / (2 : ℝ) ^ C.card ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) h2c_ge
      have hx_le : x ≤ 1 := by dsimp [x]; linarith
      have hbern : 1 + (B.card : ℝ) * (-x) ≤ (1 + -x) ^ B.card :=
        one_add_mul_le_pow (a := -x) (by linarith) B.card
      have hprod : (2 : ℝ) ^ (A.card + C.card) * (1 + -x) ≤
          ((2 : ℝ) ^ A.card - 1) * ((2 : ℝ) ^ C.card - 1) := by
        have heq : (2 : ℝ) ^ (A.card + C.card) * (1 + -x) =
            (2 : ℝ) ^ A.card * (2 : ℝ) ^ C.card - (2 : ℝ) ^ C.card - (2 : ℝ) ^ A.card := by
          dsimp [x]
          rw [pow_add]
          field_simp [h2a_pos.ne', h2c_pos.ne']
          ring
        rw [heq]
        nlinarith
      have hpow : ((2 : ℝ) ^ (A.card + C.card) * (1 + -x)) ^ B.card ≤
          (((2 : ℝ) ^ A.card - 1) * ((2 : ℝ) ^ C.card - 1)) ^ B.card :=
        pow_le_pow_left₀ (mul_nonneg (by positivity) (by linarith)) hprod B.card
      rw [mul_pow, ← pow_mul, mul_comm (A.card + C.card) B.card, mul_pow] at hpow
      have hcast_a : (((2 ^ A.card - 1 : ℕ)) : ℝ) = (2 : ℝ) ^ A.card - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
      have hcast_c : (((2 ^ C.card - 1 : ℕ)) : ℝ) = (2 : ℝ) ^ C.card - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; norm_num
      have hfull_ge : (2 : ℝ) ^ (B.card * (A.card + C.card)) * (1 - (B.card : ℝ) * x) ≤
          (((2 ^ A.card - 1) ^ B.card * (2 ^ C.card - 1) ^ B.card : ℕ) : ℝ) := by
        push_cast
        rw [hcast_a, hcast_c]
        have h1 : (2 : ℝ) ^ (B.card * (A.card + C.card)) * (1 - (B.card : ℝ) * x) ≤
            (2 : ℝ) ^ (B.card * (A.card + C.card)) * (1 + -x) ^ B.card :=
          mul_le_mul_of_nonneg_left (by linarith) hMnn
        exact h1.trans hpow
      dsimp only [x] at hfull_ge
      nlinarith

private theorem norm_exp_I_mul_real (x : ℝ) :
    ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  have heq : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := by ring
  rw [heq, Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_I_mul_beta_action {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (maxK : ℕ) (β : ℝ) :
    ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ = 1 := by
  have heq : Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ) =
      Complex.I * ((β * bdActionOfOrder P 4 maxK : ℝ) : ℂ) := by push_cast; ring
  rw [heq, norm_exp_I_mul_real]

theorem norm_fullLayeredOscillatingSum4D_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    ‖fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ ≤
      (2 : ℝ) ^ (B.card * (A.card + C.card)) *
        (|Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
          threeLayerErrorPoly A.card B.card C.card * ((3 : ℝ) / 4) ^ B.card +
          (B.card : ℝ) * (1 / (2 : ℝ) ^ A.card + 1 / (2 : ℝ) ^ C.card)) := by
  classical
  by_cases hgood : (∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) ∧ B.Nonempty
  · have hsplit : fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β +
        (∑ P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC,
          Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))) =
        layeredOscillatingSum4D A B C hAB hAC hBC maxK β := by
      unfold fullLayeredOscillatingSum4D layeredOscillatingSum4D
        fullLayeredOrdersFinset nonFullLayeredOrdersFinset
      exact Finset.sum_filter_add_sum_filter_not _ _ _
    have htri : ‖fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ ≤
        ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ +
          ‖∑ P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC,
            Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ := by
      have hsub : fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β =
          layeredOscillatingSum4D A B C hAB hAC hBC maxK β -
            ∑ P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC,
              Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) :=
        eq_sub_of_add_eq hsplit
      rw [hsub]
      exact norm_sub_le _ _
    have hlay := norm_layeredOscillatingSum4D_div_card_le A B C hAB hAC hBC maxK β
    have hlay_mul : ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ ≤
        (2 : ℝ) ^ (B.card * (A.card + C.card)) *
          (|Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
            threeLayerErrorPoly A.card B.card C.card * ((3 : ℝ) / 4) ^ B.card) := by
      have h1 := (div_le_iff₀ hlay.1).mp hlay.2
      rw [card_layeredOrdersFinset A B C hAB hAC hBC, Nat.cast_pow, Nat.cast_ofNat] at h1
      linarith
    have hnonFull_norm :
        ‖∑ P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC,
          Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ ≤
        ((nonFullLayeredOrdersFinset A B C hAB hAC hBC).card : ℝ) := by
      calc
        ‖∑ P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC,
            Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖
          ≤ ∑ P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC,
              ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ :=
            norm_sum_le _ _
        _ = ∑ _P ∈ nonFullLayeredOrdersFinset A B C hAB hAC hBC, (1 : ℝ) :=
            Finset.sum_congr rfl fun P _ => norm_exp_I_mul_beta_action P maxK β
        _ = ((nonFullLayeredOrdersFinset A B C hAB hAC hBC).card : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hnonFull_le := card_nonFullLayeredOrdersFinset_le hAB hAC hBC hgood.1 hgood.2
    linarith
  · have hemp : fullLayeredOrdersFinset A B C hAB hAC hBC = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro P hP
      obtain ⟨R, S, hfull, -⟩ := (Finset.mem_filter.mp hP).2
      exact hgood ⟨hfull.1, hfull.2.1⟩
    unfold fullLayeredOscillatingSum4D
    rw [hemp, Finset.sum_empty, norm_zero]
    have hpoly : 0 ≤ threeLayerErrorPoly A.card B.card C.card := by
      unfold threeLayerErrorPoly fewIntermediariesCubic
      positivity
    positivity

theorem fullThreeLayerOscillatingSum4D_eq_three (n : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    fullThreeLayerOscillatingSum4D n maxK β = fullThreeLayerOscillatingSum4D n 3 β := by
  unfold fullThreeLayerOscillatingSum4D
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [bdActionOfOrder_4d_eq_three P hK]

theorem fullThreeLayerOscillatingAvg4D_eq_three (n : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    fullThreeLayerOscillatingAvg4D n maxK β = fullThreeLayerOscillatingAvg4D n 3 β := by
  unfold fullThreeLayerOscillatingAvg4D
  rw [fullThreeLayerOscillatingSum4D_eq_three n hK β]

theorem bdActionOfOrder_4d_eq_int_mul_bdCoeff4 {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (maxK : ℕ) :
    ∃ M : ℤ, bdActionOfOrder P 4 maxK = (M : ℝ) * TwoLayerSuppression.bdCoeff4 := by
  unfold bdActionOfOrder
  rw [@TwoLayerSuppression.benincasaDowkerAction_eq_sum_intervalCount α (finCausalSet P)
    inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) 4 maxK,
    TwoLayerSuppression.bdElementCoefficient_four]
  have hvals :
      bdCoefficient 4 0 = -TwoLayerSuppression.bdCoeff4 ∧
      bdCoefficient 4 1 = 9 * TwoLayerSuppression.bdCoeff4 ∧
      bdCoefficient 4 2 = -(16 * TwoLayerSuppression.bdCoeff4) ∧
      bdCoefficient 4 3 = 8 * TwoLayerSuppression.bdCoeff4 ∧
      ∀ k, 4 ≤ k → bdCoefficient 4 k = 0 := by
    simpa [TwoLayerSuppression.bdCoeff4] using
      BenincasaDowkerFourDimensional.bdCoefficient_four_values
  obtain ⟨h0, h1, h2, h3, h4⟩ := hvals
  let c : ℕ → ℤ := fun k => match k with | 0 => -1 | 1 => 9 | 2 => -16 | 3 => 8 | _ => 0
  have hc : ∀ k, bdCoefficient 4 k = (c k : ℝ) * TwoLayerSuppression.bdCoeff4 := by
    intro k
    match k with
    | 0 => simp [c, h0]
    | 1 => simp [c, h1]
    | 2 => simp [c, h2]
    | 3 => simp [c, h3]
    | k + 4 =>
      have hk : 4 ≤ k + 4 := by omega
      simp [c, h4 (k + 4) hk]
  refine ⟨(Fintype.card α : ℤ) + ∑ k ∈ Finset.range (maxK + 1),
      c k * (intervalCountOfOrder P k : ℤ), ?_⟩
  simp_rw [hc]
  unfold intervalCountOfOrder
  push_cast
  rw [add_mul, Finset.sum_mul]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => by ring

theorem fullThreeLayerOscillatingAvg4D_nonneg (n maxK : ℕ) (β : ℝ) :
    0 ≤ fullThreeLayerOscillatingAvg4D n maxK β := by
  unfold fullThreeLayerOscillatingAvg4D
  exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)

theorem fullThreeLayerOscillatingAvg4D_le_one (n maxK : ℕ) (β : ℝ) :
    fullThreeLayerOscillatingAvg4D n maxK β ≤ 1 := by
  unfold fullThreeLayerOscillatingAvg4D
  rcases Nat.eq_zero_or_pos (fullThreeLayerFinset n).card with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    norm_num
  · have hposR : (0 : ℝ) < ((fullThreeLayerFinset n).card : ℝ) := Nat.cast_pos.mpr hpos
    rw [div_le_one hposR]
    unfold fullThreeLayerOscillatingSum4D
    calc
      ‖∑ P ∈ fullThreeLayerFinset n,
          Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖
        ≤ ∑ P ∈ fullThreeLayerFinset n,
            ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ :=
          norm_sum_le _ _
      _ = ∑ _P ∈ fullThreeLayerFinset n, (1 : ℝ) :=
          Finset.sum_congr rfl fun P _ => norm_exp_I_mul_beta_action P maxK β
      _ = ((fullThreeLayerFinset n).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]

private def sharpExp (n : ℕ) : ℕ :=
  n + ((n + 1) / 2) * ((n + 1 + 1) / 2)

private theorem sq_add_six_mul_le_four_mul_sharpExp (n : ℕ) :
    n ^ 2 + 6 * n ≤ 4 * sharpExp n := by
  unfold sharpExp
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · have h1 : (2 * k + 1) / 2 = k := by omega
    have h2 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith
  · have h1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have h2 : (2 * k + 1 + 1 + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    nlinarith

private theorem two_mul_half_prod_add_three_mul_le_two_mul_sharpExp (n : ℕ) :
    2 * ((n / 2) * ((n + 1) / 2)) + 3 * n ≤ 2 * sharpExp n := by
  have h1 : 4 * ((n / 2) * ((n + 1) / 2)) ≤ n ^ 2 := by
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have ha : 2 * k / 2 = k := by omega
      have hb : (2 * k + 1) / 2 = k := by omega
      rw [ha, hb]; nlinarith
    · have ha : (2 * k + 1) / 2 = k := by omega
      have hb : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      rw [ha, hb]; nlinarith
  have h2 := sq_add_six_mul_le_four_mul_sharpExp n
  omega

private theorem region1_exponent_gap {n b : ℕ} (hn : 512 ≤ n) (hb : b ≤ n)
    (hreg : 32 * b ≤ 15 * n ∨ 17 * n ≤ 32 * b) :
    b * (n - b) + 2 * n ≤ sharpExp n := by
  have h1024 : 1024 * (b * (n - b)) ≤ 255 * n ^ 2 := by
    have hZ : (1024 : ℤ) * ((b : ℤ) * ((n : ℤ) - (b : ℤ))) ≤ 255 * (n : ℤ) ^ 2 := by
      have hid : (1024 : ℤ) * ((b : ℤ) * ((n : ℤ) - (b : ℤ))) +
          (32 * (b : ℤ) - 16 * (n : ℤ)) ^ 2 = 256 * (n : ℤ) ^ 2 := by ring
      rcases hreg with h | h
      · have h' : (32 : ℤ) * (b : ℤ) ≤ 15 * (n : ℤ) := by exact_mod_cast h
        nlinarith
      · have h' : (17 : ℤ) * (n : ℤ) ≤ 32 * (b : ℤ) := by exact_mod_cast h
        nlinarith
    have hsub : ((b * (n - b) : ℕ) : ℤ) = (b : ℤ) * ((n : ℤ) - (b : ℤ)) := by
      rw [Nat.cast_mul, Nat.cast_sub hb]
    exact_mod_cast (hsub.symm ▸ hZ)
  have hE := sq_add_six_mul_le_four_mul_sharpExp n
  have hn2 : 512 * n ≤ n ^ 2 := by nlinarith
  omega

private theorem sum_choose_le_three_pow_mul_four_thirds_pow (m K : ℕ) :
    ∑ k ∈ Finset.range (K + 1), (m.choose k : ℝ) ≤ (3 : ℝ) ^ K * ((4 : ℝ) / 3) ^ m := by
  have hbin : ((4 : ℝ) / 3) ^ m =
      ∑ k ∈ Finset.range (m + 1), ((1 : ℝ) / 3) ^ k * (m.choose k : ℝ) := by
    have h := add_pow ((1 : ℝ) / 3) (1 : ℝ) m
    have h43 : (1 : ℝ) / 3 + 1 = 4 / 3 := by norm_num
    rw [h43] at h
    rw [h]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [one_pow, mul_one]
  have htrim : ∑ k ∈ Finset.range (K + 1), (m.choose k : ℝ) =
      ∑ k ∈ Finset.range (min K m + 1), (m.choose k : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left K m)))
      fun k hk1 hk => ?_
    have hgt : m < k := by
      rw [Finset.mem_range] at hk1 hk
      omega
    rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
  have h1 : ((1 : ℝ) / 3) ^ K * ∑ k ∈ Finset.range (K + 1), (m.choose k : ℝ) ≤
      ((4 : ℝ) / 3) ^ m := by
    rw [htrim, Finset.mul_sum, hbin]
    calc
      ∑ k ∈ Finset.range (min K m + 1), ((1 : ℝ) / 3) ^ K * (m.choose k : ℝ)
        ≤ ∑ k ∈ Finset.range (min K m + 1), ((1 : ℝ) / 3) ^ k * (m.choose k : ℝ) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hkK : k ≤ K := by
            have := Finset.mem_range.mp hk
            omega
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_of_le_one (by norm_num) (by norm_num) hkK) (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (m + 1), ((1 : ℝ) / 3) ^ k * (m.choose k : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (Nat.succ_le_succ (min_le_right K m))) fun k _ _ => by positivity
  have h3K : (0 : ℝ) < (3 : ℝ) ^ K := by positivity
  have hmul := mul_le_mul_of_nonneg_left h1 h3K.le
  have hcancel : (3 : ℝ) ^ K * (((1 : ℝ) / 3) ^ K *
      ∑ k ∈ Finset.range (K + 1), (m.choose k : ℝ)) =
      ∑ k ∈ Finset.range (K + 1), (m.choose k : ℝ) := by
    rw [← mul_assoc, ← mul_pow]
    norm_num
  linarith

private theorem card_partitions_with_mid_bot {n b m : ℕ} (hbm : b + m = n) (a : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
      (partMid f).card = b ∧ (partBot f).card = a).card =
      n.choose b * m.choose a := by
  let S : Finset (Σ _ : Finset (Fin n), Finset (Fin n)) :=
    (Finset.powersetCard b (Finset.univ : Finset (Fin n))).sigma fun B =>
      Finset.powersetCard a Bᶜ
  have hbij : ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
      (partMid f).card = b ∧ (partBot f).card = a).card = S.card := by
    refine Finset.card_bij (fun f _ => ⟨partMid f, partBot f⟩) ?_ ?_ ?_
    · intro f hf
      obtain ⟨hB, hA⟩ := (Finset.mem_filter.mp hf).2
      refine Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hB⟩,
        Finset.mem_powersetCard.mpr ⟨?_, hA⟩⟩
      intro x hx
      exact Finset.mem_compl.mpr (Finset.disjoint_left.mp (partLayers_disjoint f).1 hx)
    · intro f₁ _ f₂ _ heq
      have hB : partMid f₁ = partMid f₂ := congrArg Sigma.fst heq
      have hA : partBot f₁ = partBot f₂ := by
        have h2 := congrArg (fun p : Σ _ : Finset (Fin n), Finset (Fin n) => p.2) heq
        exact h2
      have hC : partTop f₁ = partTop f₂ := by
        ext x
        have hc₁ := partLayers_cover f₁ x
        have hc₂ := partLayers_cover f₂ x
        have hd₁ := partLayers_disjoint f₁
        have hd₂ := partLayers_disjoint f₂
        constructor
        · intro hx
          rcases hc₂ with h | h | h
          · exact absurd (hA.symm ▸ h) (Finset.disjoint_right.mp hd₁.2.1 hx)
          · exact absurd (hB.symm ▸ h) (Finset.disjoint_right.mp hd₁.2.2 hx)
          · exact h
        · intro hx
          rcases hc₁ with h | h | h
          · exact absurd (hA ▸ h) (Finset.disjoint_right.mp hd₂.2.1 hx)
          · exact absurd (hB ▸ h) (Finset.disjoint_right.mp hd₂.2.2 hx)
          · exact h
      exact partLayers_ext hA hB hC
    · rintro ⟨B, A⟩ hBA
      obtain ⟨hB, hA⟩ := Finset.mem_sigma.mp hBA
      obtain ⟨-, hBcard⟩ := Finset.mem_powersetCard.mp hB
      obtain ⟨hABc, hAcard⟩ := Finset.mem_powersetCard.mp hA
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        exact fun x hx => Finset.mem_compl.mp (hABc hx)
      let f : Fin n → Fin 3 := fun x => if x ∈ A then 0 else if x ∈ B then 1 else 2
      have hBot : partBot f = A := by
        ext x; simp only [partBot, f, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hxA hxB <;> simp [hxA]
      have hMid : partMid f = B := by
        ext x; simp only [partMid, f, Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hxA hxB
        · exact ⟨fun h => absurd h (by decide),
            fun hxB' => absurd hxB' (Finset.disjoint_left.mp hdisj hxA)⟩
        · simp [hxB]
        · simp [hxB]
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMid ▸ hBcard, hBot ▸ hAcard⟩, ?_⟩
      exact Sigma.ext hMid (by simp [hBot])
  rw [hbij]
  dsimp only [S]
  rw [Finset.card_sigma]
  have hterm : ∀ B ∈ Finset.powersetCard b (Finset.univ : Finset (Fin n)),
      (Finset.powersetCard a Bᶜ).card = m.choose a := by
    intro B hB
    rw [Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin,
      (Finset.mem_powersetCard.mp hB).2, show n - b = m by omega]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem card_partitions_with_mid {n b m : ℕ} (hbm : b + m = n) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f => (partMid f).card = b).card =
      n.choose b * 2 ^ m := by
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin n → Fin 3)).filter fun f => (partMid f).card = b)
    (t := Finset.range (m + 1))
    (f := fun f => (partBot f).card)
    (fun f hf => by
      dsimp only
      have hsum := partLayers_card_sum f
      have hb := (Finset.mem_filter.mp hf).2
      exact Finset.mem_range.mpr (by omega))
  rw [hfiber]
  have hterm : ∀ a ∈ Finset.range (m + 1),
      (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f => (partMid f).card = b).filter
        fun f => (partBot f).card = a).card = n.choose b * m.choose a := by
    intro a _
    rw [Finset.filter_filter]
    exact card_partitions_with_mid_bot hbm a
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]

private theorem card_partitions_skew_bot_le (n : ℕ) :
    (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
      15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
        8 * (partBot f).card ≤ n).card : ℝ) ≤
      (2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32) := by
  let S := (Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
    15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
      8 * (partBot f).card ≤ n
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := S) (t := Finset.range (n + 1)) (f := fun f => (partMid f).card)
    (fun f _ => by dsimp only; exact Finset.mem_range.mpr (by have := partLayers_card_sum f; omega))
  change (S.card : ℝ) ≤ _
  rw [hfiber, Nat.cast_sum]
  have hterm : ∀ b ∈ Finset.range (n + 1),
      ((S.filter fun f => (partMid f).card = b).card : ℝ) ≤
        (n.choose b : ℝ) * ((3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32)) := by
    intro b _
    by_cases hbr : 15 * n < 32 * b ∧ 32 * b < 17 * n
    · have hsub : S.filter (fun f => (partMid f).card = b) ⊆
          (Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
            (partMid f).card = b ∧ 8 * (partBot f).card ≤ n := by
        intro f hf
        have h1 := Finset.mem_filter.mp hf
        have h2 := Finset.mem_filter.mp h1.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.2, h2.2.2.2⟩
      have hcard_le : (S.filter fun f => (partMid f).card = b).card ≤
          ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
            (partMid f).card = b ∧ 8 * (partBot f).card ≤ n).card :=
        Finset.card_le_card hsub
      have hfb := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
          (partMid f).card = b ∧ 8 * (partBot f).card ≤ n)
        (t := Finset.range (n / 8 + 1))
        (f := fun f => (partBot f).card)
        (fun f hf => by
          dsimp only
          exact Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hf).2.2; omega))
      have hsum_eq : (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
            (partMid f).card = b ∧ 8 * (partBot f).card ≤ n).card : ℝ) =
          (n.choose b : ℝ) * ∑ a ∈ Finset.range (n / 8 + 1), ((n - b).choose a : ℝ) := by
        rw [hfb, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha8 : 8 * a ≤ n := by have := Finset.mem_range.mp ha; omega
        have hfil : (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
              (partMid f).card = b ∧ 8 * (partBot f).card ≤ n).filter
              fun f => (partBot f).card = a) =
            (Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
              (partMid f).card = b ∧ (partBot f).card = a := by
          ext f
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨⟨hb', -⟩, ha'⟩; exact ⟨hb', ha'⟩
          · rintro ⟨hb', ha'⟩; exact ⟨⟨hb', ha'.symm ▸ ha8⟩, ha'⟩
        rw [hfil, card_partitions_with_mid_bot (by omega : b + (n - b) = n), Nat.cast_mul]
      have hcast_le : ((S.filter fun f => (partMid f).card = b).card : ℝ) ≤
          (n.choose b : ℝ) * ∑ a ∈ Finset.range (n / 8 + 1), ((n - b).choose a : ℝ) :=
        hsum_eq ▸ (by exact_mod_cast hcard_le)
      have hmb : n - b ≤ (17 * n) / 32 := by omega
      have hpow43 : ((4 : ℝ) / 3) ^ (n - b) ≤ ((4 : ℝ) / 3) ^ ((17 * n) / 32) :=
        pow_le_pow_right₀ (by norm_num) hmb
      have htail := sum_choose_le_three_pow_mul_four_thirds_pow (n - b) (n / 8)
      have hstep : ∑ a ∈ Finset.range (n / 8 + 1), ((n - b).choose a : ℝ) ≤
          (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32) :=
        htail.trans (mul_le_mul_of_nonneg_left hpow43 (by positivity))
      exact hcast_le.trans (mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _))
    · have hemp : S.filter (fun f => (partMid f).card = b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        have h1 := Finset.mem_filter.mp hf
        have h2 := Finset.mem_filter.mp h1.1
        rw [h1.2] at h2
        exact hbr ⟨h2.2.1, h2.2.2.1⟩
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  calc
    ∑ b ∈ Finset.range (n + 1), ((S.filter fun f => (partMid f).card = b).card : ℝ)
      ≤ ∑ b ∈ Finset.range (n + 1),
          (n.choose b : ℝ) * ((3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32)) :=
        Finset.sum_le_sum hterm
    _ = (∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ)) *
          ((3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32)) := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32) := by
        have hsum2 : ∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum2]
        ring

private theorem card_partitions_skew_top_eq_bot (n : ℕ) :
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
      15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
        8 * (partTop f).card ≤ n).card =
    ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
      15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
        8 * (partBot f).card ≤ n).card := by
  let swap : (Fin n → Fin 3) → (Fin n → Fin 3) :=
    fun f x => if f x = 0 then 2 else if f x = 2 then 0 else 1
  have hfx_cases : ∀ (f : Fin n → Fin 3) (x : Fin n), f x = 0 ∨ f x = 1 ∨ f x = 2 := by
    intro f x
    rcases partLayers_cover f x with h | h | h <;>
      simp only [partBot, partMid, partTop, Finset.mem_filter, Finset.mem_univ, true_and] at h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  have hmid : ∀ f, partMid (swap f) = partMid f := by
    intro f; ext x
    simp only [partMid, swap, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hfx_cases f x with h | h | h <;> simp [h]
  have hbot : ∀ f, partBot (swap f) = partTop f := by
    intro f; ext x
    simp only [partBot, partTop, swap, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hfx_cases f x with h | h | h <;> simp [h]
  have hinv : ∀ f, swap (swap f) = f := by
    intro f; funext x
    dsimp only [swap]
    rcases hfx_cases f x with h | h | h <;> simp [h]
  refine Finset.card_bij (fun f _ => swap f) ?_ ?_ ?_
  · intro f hf
    have hm := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · rw [hmid]; exact hm.1
    · rw [hmid]; exact hm.2.1
    · rw [hbot]; exact hm.2.2
  · intro f₁ _ f₂ _ heq
    have := congrArg swap heq
    rwa [hinv, hinv] at this
  · intro g hg
    have hm := (Finset.mem_filter.mp hg).2
    refine ⟨swap g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, hinv g⟩
    · rw [hmid]; exact hm.1
    · rw [hmid]; exact hm.2.1
    · have htop : partTop (swap g) = partBot g := by
        have := hbot (swap g)
        rw [hinv] at this
        exact this.symm
      rw [htop]; exact hm.2.2

private theorem card_partitions_peak_le (n : ℕ) :
    (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
      15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n).card : ℝ) ≤
      (2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) := by
  let S := (Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
    15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := S) (t := Finset.range (n + 1)) (f := fun f => (partMid f).card)
    (fun f _ => by dsimp only; exact Finset.mem_range.mpr (by have := partLayers_card_sum f; omega))
  change (S.card : ℝ) ≤ _
  rw [hfiber, Nat.cast_sum]
  have hterm : ∀ b ∈ Finset.range (n + 1),
      ((S.filter fun f => (partMid f).card = b).card : ℝ) ≤
        (n.choose b : ℝ) * (2 : ℝ) ^ ((17 * n) / 32) := by
    intro b _
    by_cases hbr : 15 * n < 32 * b ∧ 32 * b < 17 * n
    · have hsub : S.filter (fun f => (partMid f).card = b) ⊆
          (Finset.univ : Finset (Fin n → Fin 3)).filter fun f => (partMid f).card = b := by
        intro f hf
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hf).2⟩
      have hcard_le : (S.filter fun f => (partMid f).card = b).card ≤ n.choose b * 2 ^ (n - b) :=
        (Finset.card_le_card hsub).trans
          (le_of_eq (card_partitions_with_mid (by omega : b + (n - b) = n)))
      have hcast : ((S.filter fun f => (partMid f).card = b).card : ℝ) ≤
          (n.choose b : ℝ) * (2 : ℝ) ^ (n - b) := by exact_mod_cast hcard_le
      have hmb : n - b ≤ (17 * n) / 32 := by omega
      exact hcast.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) hmb) (Nat.cast_nonneg _))
    · have hemp : S.filter (fun f => (partMid f).card = b) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro f hf
        have h1 := Finset.mem_filter.mp hf
        have h2 := Finset.mem_filter.mp h1.1
        rw [h1.2] at h2
        exact hbr h2.2
      rw [hemp, Finset.card_empty, Nat.cast_zero]
      positivity
  calc
    ∑ b ∈ Finset.range (n + 1), ((S.filter fun f => (partMid f).card = b).card : ℝ)
      ≤ ∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ) * (2 : ℝ) ^ ((17 * n) / 32) :=
        Finset.sum_le_sum hterm
    _ = (∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ)) * (2 : ℝ) ^ ((17 * n) / 32) := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) := by
        have hsum2 : ∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ) = (2 : ℝ) ^ n := by
          exact_mod_cast Nat.sum_range_choose n
        rw [hsum2]

private theorem pow32_region2_factor (n : ℕ) :
    (2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32) *
        (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) ≤
      ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (32 : ℕ) ≠ 0) (by positivity) ?_
  have h1 : 32 * (n / 8) ≤ 4 * n := by omega
  have h2 : 32 * ((17 * n) / 32) ≤ 17 * n := by omega
  have h3 : 32 * ((n / 2) * ((n + 1) / 2)) + 48 * n ≤ 32 * sharpExp n := by
    have h := two_mul_half_prod_add_three_mul_le_two_mul_sharpExp n
    omega
  have hpow3 : (3 : ℝ) ^ (32 * (n / 8)) ≤ (3 : ℝ) ^ (4 * n) :=
    pow_le_pow_right₀ (by norm_num) h1
  have hpow43 : ((4 : ℝ) / 3) ^ (32 * ((17 * n) / 32)) ≤ ((4 : ℝ) / 3) ^ (17 * n) :=
    pow_le_pow_right₀ (by norm_num) h2
  have hpow2 : (2 : ℝ) ^ (32 * ((n / 2) * ((n + 1) / 2)) + 48 * n) ≤
      (2 : ℝ) ^ (32 * sharpExp n) :=
    pow_le_pow_right₀ (by norm_num) h3
  have hnum : (3 : ℝ) ^ 4 * ((4 : ℝ) / 3) ^ 17 ≤ (2 : ℝ) ^ 16 * ((19 : ℝ) / 20) ^ 32 := by
    norm_num
  have hnum_pow : ((3 : ℝ) ^ 4 * ((4 : ℝ) / 3) ^ 17) ^ n ≤
      ((2 : ℝ) ^ 16 * ((19 : ℝ) / 20) ^ 32) ^ n :=
    pow_le_pow_left₀ (by positivity) hnum n
  have hmul : (2 : ℝ) ^ (32 * n) * (3 : ℝ) ^ (32 * (n / 8)) *
      ((4 : ℝ) / 3) ^ (32 * ((17 * n) / 32)) * (2 : ℝ) ^ (32 * ((n / 2) * ((n + 1) / 2))) *
        (2 : ℝ) ^ (16 * n) ≤
      ((19 : ℝ) / 20) ^ (32 * n) * (2 : ℝ) ^ (32 * sharpExp n) * (2 : ℝ) ^ (16 * n) := by
    calc
      (2 : ℝ) ^ (32 * n) * (3 : ℝ) ^ (32 * (n / 8)) *
          ((4 : ℝ) / 3) ^ (32 * ((17 * n) / 32)) * (2 : ℝ) ^ (32 * ((n / 2) * ((n + 1) / 2))) *
            (2 : ℝ) ^ (16 * n)
        = (3 : ℝ) ^ (32 * (n / 8)) * ((4 : ℝ) / 3) ^ (32 * ((17 * n) / 32)) *
            (2 : ℝ) ^ (32 * ((n / 2) * ((n + 1) / 2)) + 48 * n) := by
          rw [pow_add, show 48 * n = 32 * n + 16 * n by ring, pow_add]; ring
      _ ≤ (3 : ℝ) ^ (4 * n) * ((4 : ℝ) / 3) ^ (17 * n) * (2 : ℝ) ^ (32 * sharpExp n) := by
          exact mul_le_mul (mul_le_mul hpow3 hpow43 (by positivity) (by positivity))
            hpow2 (by positivity) (by positivity)
      _ = ((3 : ℝ) ^ 4 * ((4 : ℝ) / 3) ^ 17) ^ n * (2 : ℝ) ^ (32 * sharpExp n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ ((2 : ℝ) ^ 16 * ((19 : ℝ) / 20) ^ 32) ^ n * (2 : ℝ) ^ (32 * sharpExp n) :=
          mul_le_mul_of_nonneg_right hnum_pow (by positivity)
      _ = ((19 : ℝ) / 20) ^ (32 * n) * (2 : ℝ) ^ (32 * sharpExp n) * (2 : ℝ) ^ (16 * n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]; ring
  have h16pos : (0 : ℝ) < (2 : ℝ) ^ (16 * n) := by positivity
  have hmain := le_of_mul_le_mul_right hmul h16pos
  have hLHS : ((2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32) *
      (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) ^ 32 =
      (2 : ℝ) ^ (32 * n) * (3 : ℝ) ^ (32 * (n / 8)) *
        ((4 : ℝ) / 3) ^ (32 * ((17 * n) / 32)) * (2 : ℝ) ^ (32 * ((n / 2) * ((n + 1) / 2))) := by
    simp only [mul_pow, ← pow_mul, mul_comm _ 32]
  have hRHS : (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) ^ 32 =
      ((19 : ℝ) / 20) ^ (32 * n) * (2 : ℝ) ^ (32 * sharpExp n) := by
    simp only [mul_pow, ← pow_mul, mul_comm _ 32]
  rw [hLHS, hRHS]
  exact hmain

private theorem pow32_peak_base_le (n : ℕ) :
    ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) ^ 32 ≤
      (2 : ℝ) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 := by
  have h1 : 32 * ((17 * n) / 32) ≤ 17 * n := by omega
  have h2 : 32 * ((n / 2) * ((n + 1) / 2)) + 48 * n ≤ 32 * sharpExp n := by
    have h := two_mul_half_prod_add_three_mul_le_two_mul_sharpExp n
    omega
  have hexp : 32 * n + 32 * ((17 * n) / 32) + 32 * ((n / 2) * ((n + 1) / 2)) ≤
      n + 32 * sharpExp n := by omega
  have hLHS : ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) ^ 32 =
      (2 : ℝ) ^ (32 * n + 32 * ((17 * n) / 32) + 32 * ((n / 2) * ((n + 1) / 2))) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    congr 1
    ring
  have hRHS : (2 : ℝ) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 = (2 : ℝ) ^ (n + 32 * sharpExp n) := by
    rw [← pow_mul, mul_comm (sharpExp n) 32, ← pow_add]
  rw [hLHS, hRHS]
  exact pow_le_pow_right₀ (by norm_num) hexp

private theorem pow32_region3_three_quarters (n : ℕ) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
        ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) ≤
      ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (32 : ℕ) ≠ 0) (by positivity) ?_
  have h15 : 15 * n ≤ 32 * ((15 * n + 31) / 32) := by omega
  have hpow34 : (((3 : ℝ) / 4) ^ ((15 * n + 31) / 32)) ^ 32 ≤ ((3 : ℝ) / 4) ^ (15 * n) := by
    rw [← pow_mul, mul_comm _ 32]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h15
  have hnum : (2 : ℝ) * ((3 : ℝ) / 4) ^ 15 ≤ ((19 : ℝ) / 20) ^ 32 := by norm_num
  have hbase := pow32_peak_base_le n
  rw [mul_pow]
  calc
    ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) ^ 32 *
        (((3 : ℝ) / 4) ^ ((15 * n + 31) / 32)) ^ 32
      ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32) * ((3 : ℝ) / 4) ^ (15 * n) :=
        mul_le_mul hbase hpow34 (by positivity) (by positivity)
    _ = ((2 : ℝ) * ((3 : ℝ) / 4) ^ 15) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 := by
        rw [mul_pow, mul_assoc, mul_comm (((2 : ℝ) ^ sharpExp n) ^ 32), ← mul_assoc, pow_mul]
    _ ≤ (((19 : ℝ) / 20) ^ 32) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnum n) (by positivity)
    _ = (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) ^ 32 := by
        rw [mul_pow]
        congr 1
        rw [← pow_mul, ← pow_mul, mul_comm]

private theorem pow32_region3_boundary (n : ℕ) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
        (1 / (2 : ℝ) ^ ((n + 7) / 8)) ≤
      ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (32 : ℕ) ≠ 0) (by positivity) ?_
  have h4 : 4 * n ≤ 32 * ((n + 7) / 8) := by omega
  have hpow2 : (1 / (2 : ℝ) ^ ((n + 7) / 8)) ^ 32 ≤ ((1 : ℝ) / 16) ^ n := by
    rw [div_pow, one_pow, ← pow_mul, mul_comm _ 32,
      show ((1 : ℝ) / 16) ^ n = 1 / (2 : ℝ) ^ (4 * n) by
        rw [div_pow, one_pow, show (16 : ℝ) = (2 : ℝ) ^ 4 by norm_num, ← pow_mul]]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h4)
  have hnum : (2 : ℝ) * ((1 : ℝ) / 16) ≤ ((19 : ℝ) / 20) ^ 32 := by norm_num
  have hbase := pow32_peak_base_le n
  rw [mul_pow]
  calc
    ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) ^ 32 *
        (1 / (2 : ℝ) ^ ((n + 7) / 8)) ^ 32
      ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32) * ((1 : ℝ) / 16) ^ n :=
        mul_le_mul hbase hpow2 (by positivity) (by positivity)
    _ = ((2 : ℝ) * ((1 : ℝ) / 16)) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 := by
        rw [mul_pow, mul_assoc, mul_comm (((2 : ℝ) ^ sharpExp n) ^ 32), ← mul_assoc]
    _ ≤ (((19 : ℝ) / 20) ^ 32) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hnum n) (by positivity)
    _ = (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) ^ 32 := by
        rw [mul_pow]
        congr 1
        rw [← pow_mul, ← pow_mul, mul_comm]

private theorem pow32_region3_cos {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) {K n : ℕ}
    (hK : 2 * c ^ (32 * K) ≤ ((19 : ℝ) / 20) ^ 32) (hn : 5 * K ≤ n) :
    (2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
        c ^ (n ^ 2 / 5) ≤
      ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  refine le_of_pow_le_pow_left₀ (by norm_num : (32 : ℕ) ≠ 0) (by positivity) ?_
  have hKn : K * n ≤ n ^ 2 / 5 := by
    have hmul : 5 * (K * n) ≤ n ^ 2 := by nlinarith
    omega
  have hpowc : (c ^ (n ^ 2 / 5)) ^ 32 ≤ (c ^ (32 * K)) ^ n := by
    rw [← pow_mul, ← pow_mul]
    exact pow_le_pow_of_le_one hc0 hc1 (by nlinarith)
  have hbase := pow32_peak_base_le n
  rw [mul_pow]
  calc
    ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) ^ 32 *
        (c ^ (n ^ 2 / 5)) ^ 32
      ≤ ((2 : ℝ) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32) * (c ^ (32 * K)) ^ n :=
        mul_le_mul hbase hpowc (by positivity) (by positivity)
    _ = (2 * c ^ (32 * K)) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 := by
        rw [mul_pow, mul_assoc, mul_comm (((2 : ℝ) ^ sharpExp n) ^ 32), ← mul_assoc]
    _ ≤ (((19 : ℝ) / 20) ^ 32) ^ n * ((2 : ℝ) ^ sharpExp n) ^ 32 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hK n) (by positivity)
    _ = (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) ^ 32 := by
        rw [mul_pow]
        congr 1
        rw [← pow_mul, ← pow_mul, mul_comm]

private theorem threeLayerErrorPoly_le_eight_pow_five {a b c n : ℕ}
    (hn : 1 ≤ n) (ha : a ≤ n) (hb : b ≤ n) (hc : c ≤ n) :
    threeLayerErrorPoly a b c ≤ 8 * (n : ℝ) ^ 5 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha' : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast ha
  have hb' : (b : ℝ) ≤ (n : ℝ) := by exact_mod_cast hb
  have hc' : (c : ℝ) ≤ (n : ℝ) := by exact_mod_cast hc
  have hcub : fewIntermediariesCubic b ≤ 4 * (n : ℝ) ^ 3 := by
    unfold fewIntermediariesCubic
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    have h2 : (b : ℝ) ≤ (n : ℝ) ^ 3 := hb'.trans (le_self_pow₀ hn1 (by decide))
    have h3 : (b : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hsq : (b : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hb' 2
      have hle : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      exact hsq.trans hle
    have h4 : (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg _) hb' 3
    linarith
  unfold threeLayerErrorPoly
  have hprod : (a : ℝ) * (c : ℝ) ≤ (n : ℝ) ^ 2 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) c]
  have hcub_nn : 0 ≤ fewIntermediariesCubic b := by unfold fewIntermediariesCubic; positivity
  nlinarith

private theorem mul_sub_le_half_mul_half {b n : ℕ} (hb : b ≤ n) :
    b * (n - b) ≤ (n / 2) * ((n + 1) / 2) := by
  have h := ThreeLayer.mul_le_half_mul_half b (n - b)
  rw [Nat.add_sub_of_le hb, mul_comm] at h
  exact h

private theorem sum_union_le_add {γ : Type*} [DecidableEq γ]
    (s t : Finset γ) {g : γ → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ s ∪ t, g x ≤ (∑ x ∈ s, g x) + (∑ x ∈ t, g x) := by
  have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := g)
  have hnn : 0 ≤ ∑ x ∈ s ∩ t, g x := Finset.sum_nonneg fun x _ => hg x
  linarith

private theorem norm_partition_triv {n : ℕ} (f : Fin n → Fin 3) (maxK : ℕ) (β : ℝ) :
    ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤
      (2 : ℝ) ^ ((partMid f).card * ((partBot f).card + (partTop f).card)) := by
  classical
  unfold fullLayeredOscillatingSum4DOfPartition fullLayeredOscillatingSum4D
  calc
    ‖∑ P ∈ fullLayeredOrdersFinset (partBot f) (partMid f) (partTop f)
        (partLayers_disjoint f).1 (partLayers_disjoint f).2.1 (partLayers_disjoint f).2.2,
        Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖
      ≤ ∑ P ∈ fullLayeredOrdersFinset (partBot f) (partMid f) (partTop f)
          (partLayers_disjoint f).1 (partLayers_disjoint f).2.1 (partLayers_disjoint f).2.2,
          ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ :=
        norm_sum_le _ _
    _ = ((fullLayeredOrdersFinset (partBot f) (partMid f) (partTop f)
          (partLayers_disjoint f).1 (partLayers_disjoint f).2.1
          (partLayers_disjoint f).2.2).card : ℝ) := by
        rw [Finset.sum_congr rfl fun P _ => norm_exp_I_mul_beta_action P maxK β,
          Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ((layeredOrdersFinset (partBot f) (partMid f) (partTop f)
          (partLayers_disjoint f).1 (partLayers_disjoint f).2.1
          (partLayers_disjoint f).2.2).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
    _ = (2 : ℝ) ^ ((partMid f).card * ((partBot f).card + (partTop f).card)) := by
        rw [card_layeredOrdersFinset, Nat.cast_pow, Nat.cast_ofNat]

private theorem region1_sum_le {n : ℕ} (hn512 : 512 ≤ n) (maxK : ℕ) (β : ℝ) :
    ∑ f ∈ (validThreeLayerPartitions n).filter (fun f =>
        32 * (partMid f).card ≤ 15 * n ∨ 17 * n ≤ 32 * (partMid f).card),
      ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤
      ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  let R1 := (validThreeLayerPartitions n).filter fun f =>
    32 * (partMid f).card ≤ 15 * n ∨ 17 * n ≤ 32 * (partMid f).card
  change ∑ f ∈ R1, ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤ _
  have hterm : ∀ f ∈ R1,
      ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤ (2 : ℝ) ^ sharpExp n / (4 : ℝ) ^ n := by
    intro f hf
    have hreg := (Finset.mem_filter.mp hf).2
    have hcsum := partLayers_card_sum f
    have hac : (partBot f).card + (partTop f).card = n - (partMid f).card := by omega
    have hgap := region1_exponent_gap hn512 (by omega : (partMid f).card ≤ n) hreg
    have hpow : (2 : ℝ) ^ ((partMid f).card * (n - (partMid f).card)) * (4 : ℝ) ^ n ≤
        (2 : ℝ) ^ sharpExp n := by
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) := by rw [pow_mul]; norm_num
      rw [h4, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hgap
    have htriv := norm_partition_triv f maxK β
    rw [hac] at htriv
    exact htriv.trans ((le_div_iff₀ (by positivity)).mpr hpow)
  have hcardR1 : (R1.card : ℝ) ≤ (3 : ℝ) ^ n := by
    have hle : R1.card ≤ Fintype.card (Fin n → Fin 3) := Finset.card_le_univ R1
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin] at hle
    exact_mod_cast hle
  calc
    ∑ f ∈ R1, ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖
      ≤ ∑ _f ∈ R1, ((2 : ℝ) ^ sharpExp n / (4 : ℝ) ^ n) := Finset.sum_le_sum hterm
    _ = (R1.card : ℝ) * ((2 : ℝ) ^ sharpExp n / (4 : ℝ) ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (3 : ℝ) ^ n * ((2 : ℝ) ^ sharpExp n / (4 : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_right hcardR1 (by positivity)
    _ = ((3 : ℝ) / 4) ^ n * (2 : ℝ) ^ sharpExp n := by rw [div_pow]; ring
    _ ≤ ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) (by norm_num) n) (by positivity)

private theorem region2_sum_le (n maxK : ℕ) (β : ℝ) :
    ∑ f ∈ (validThreeLayerPartitions n).filter (fun f =>
        15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
          (8 * (partBot f).card ≤ n ∨ 8 * (partTop f).card ≤ n)),
      ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤
      2 * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  let R2 := (validThreeLayerPartitions n).filter fun f =>
    15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
      (8 * (partBot f).card ≤ n ∨ 8 * (partTop f).card ≤ n)
  change ∑ f ∈ R2, ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤ _
  have hterm : ∀ f ∈ R2,
      ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤
        (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) := by
    intro f _
    have hcsum := partLayers_card_sum f
    have hac : (partBot f).card + (partTop f).card = n - (partMid f).card := by omega
    have htriv := norm_partition_triv f maxK β
    rw [hac] at htriv
    exact htriv.trans
      (pow_le_pow_right₀ (by norm_num) (mul_sub_le_half_mul_half (by omega)))
  have hR2sub : R2 ⊆
      ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
        15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
          8 * (partBot f).card ≤ n) ∪
      ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
        15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
          8 * (partTop f).card ≤ n) := by
    intro f hf
    obtain ⟨h1, h2, h3 | h3⟩ := (Finset.mem_filter.mp hf).2
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2, h3⟩)
  have hcardR2 : (R2.card : ℝ) ≤
      2 * ((2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32)) := by
    have hle : R2.card ≤
        ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
          15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
            8 * (partBot f).card ≤ n).card +
        ((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
          15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
            8 * (partTop f).card ≤ n).card :=
      (Finset.card_le_card hR2sub).trans (Finset.card_union_le _ _)
    rw [card_partitions_skew_top_eq_bot] at hle
    have hleR : (R2.card : ℝ) ≤
        2 * (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
          15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
            8 * (partBot f).card ≤ n).card : ℝ) := by
      have : (R2.card : ℝ) ≤
          (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
            15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
              8 * (partBot f).card ≤ n).card : ℝ) +
          (((Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
            15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
              8 * (partBot f).card ≤ n).card : ℝ) := by exact_mod_cast hle
      linarith
    linarith [card_partitions_skew_bot_le n]
  calc
    ∑ f ∈ R2, ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖
      ≤ ∑ _f ∈ R2, (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) := Finset.sum_le_sum hterm
    _ = (R2.card : ℝ) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 * ((2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32))) *
          (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) :=
        mul_le_mul_of_nonneg_right hcardR2 (by positivity)
    _ = 2 * ((2 : ℝ) ^ n * (3 : ℝ) ^ (n / 8) * ((4 : ℝ) / 3) ^ ((17 * n) / 32) *
          (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2))) := by ring
    _ ≤ 2 * (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) :=
        mul_le_mul_of_nonneg_left (pow32_region2_factor n) (by norm_num)
    _ = 2 * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by ring

private theorem region3_sum_le {n K : ℕ} (hn1 : 1 ≤ n) (hn5K : 5 * K ≤ n) (maxK : ℕ) {β : ℝ}
    (hK : 2 * |Real.cos (bd4CouplingAngle β / 2)| ^ (32 * K) ≤ ((19 : ℝ) / 20) ^ 32) :
    ∑ f ∈ (validThreeLayerPartitions n).filter (fun f =>
        15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
          n < 8 * (partBot f).card ∧ n < 8 * (partTop f).card),
      ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤
      (1 + 8 * (n : ℝ) ^ 5 + 2 * (n : ℝ)) * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
  let c : ℝ := |Real.cos (bd4CouplingAngle β / 2)|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hc1 : c ≤ 1 := Real.abs_cos_le_one _
  let R3 := (validThreeLayerPartitions n).filter fun f =>
    15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
      n < 8 * (partBot f).card ∧ n < 8 * (partTop f).card
  change ∑ f ∈ R3, ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤ _
  have hterm : ∀ f ∈ R3,
      ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖ ≤
        (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
          (c ^ (n ^ 2 / 5) +
            8 * (n : ℝ) ^ 5 * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) +
            2 * (n : ℝ) * (1 / (2 : ℝ) ^ ((n + 7) / 8))) := by
    intro f hf
    obtain ⟨h15, h17, h8a, h8c⟩ := (Finset.mem_filter.mp hf).2
    have hcsum := partLayers_card_sum f
    have hac : (partBot f).card + (partTop f).card = n - (partMid f).card := by omega
    have hprod_le : (partMid f).card * ((partBot f).card + (partTop f).card) ≤
        (n / 2) * ((n + 1) / 2) := by
      rw [hac]; exact mul_sub_le_half_mul_half (by omega)
    have hprod_ge : n ^ 2 / 5 ≤ (partMid f).card * ((partBot f).card + (partTop f).card) := by
      rw [hac]
      have h1024 : 225 * n ^ 2 ≤ 1024 * ((partMid f).card * (n - (partMid f).card)) := by
        have hb1 : 15 * n ≤ 32 * (partMid f).card := by omega
        have hb2 : 15 * n ≤ 32 * (n - (partMid f).card) := by omega
        nlinarith
      omega
    have hcos_le : c ^ ((partMid f).card * ((partBot f).card + (partTop f).card)) ≤
        c ^ (n ^ 2 / 5) :=
      pow_le_pow_of_le_one hc0 hc1 hprod_ge
    have hpoly_le : threeLayerErrorPoly (partBot f).card (partMid f).card (partTop f).card ≤
        8 * (n : ℝ) ^ 5 :=
      threeLayerErrorPoly_le_eight_pow_five hn1 (by omega) (by omega) (by omega)
    have hb_ge : (15 * n + 31) / 32 ≤ (partMid f).card := by omega
    have h34_le : ((3 : ℝ) / 4) ^ (partMid f).card ≤ ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hb_ge
    have ha_ge : (n + 7) / 8 ≤ (partBot f).card := by omega
    have hc_ge : (n + 7) / 8 ≤ (partTop f).card := by omega
    have h2a_le : 1 / (2 : ℝ) ^ (partBot f).card ≤ 1 / (2 : ℝ) ^ ((n + 7) / 8) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha_ge)
    have h2c_le : 1 / (2 : ℝ) ^ (partTop f).card ≤ 1 / (2 : ℝ) ^ ((n + 7) / 8) :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hc_ge)
    have hb_leR : ((partMid f).card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by omega : (partMid f).card ≤ n)
    have hbd := norm_fullLayeredOscillatingSum4D_le (partBot f) (partMid f) (partTop f)
      (partLayers_disjoint f).1 (partLayers_disjoint f).2.1 (partLayers_disjoint f).2.2 maxK β
    have hpoly_nn :
        0 ≤ threeLayerErrorPoly (partBot f).card (partMid f).card (partTop f).card := by
      unfold threeLayerErrorPoly fewIntermediariesCubic; positivity
    have hterm2 : threeLayerErrorPoly (partBot f).card (partMid f).card (partTop f).card *
        ((3 : ℝ) / 4) ^ (partMid f).card ≤
        8 * (n : ℝ) ^ 5 * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) :=
      mul_le_mul hpoly_le h34_le (by positivity) (by positivity)
    have hterm3 : ((partMid f).card : ℝ) *
        (1 / (2 : ℝ) ^ (partBot f).card + 1 / (2 : ℝ) ^ (partTop f).card) ≤
        2 * (n : ℝ) * (1 / (2 : ℝ) ^ ((n + 7) / 8)) := by
      have hsum2 : 1 / (2 : ℝ) ^ (partBot f).card + 1 / (2 : ℝ) ^ (partTop f).card ≤
          2 * (1 / (2 : ℝ) ^ ((n + 7) / 8)) := by linarith
      have hmul := mul_le_mul hb_leR hsum2 (by positivity) (by positivity)
      linarith
    have hpref : (2 : ℝ) ^ ((partMid f).card * ((partBot f).card + (partTop f).card)) ≤
        (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) :=
      pow_le_pow_right₀ (by norm_num) hprod_le
    have hinner : c ^ ((partMid f).card * ((partBot f).card + (partTop f).card)) +
        threeLayerErrorPoly (partBot f).card (partMid f).card (partTop f).card *
          ((3 : ℝ) / 4) ^ (partMid f).card +
        ((partMid f).card : ℝ) *
          (1 / (2 : ℝ) ^ (partBot f).card + 1 / (2 : ℝ) ^ (partTop f).card) ≤
        c ^ (n ^ 2 / 5) +
          8 * (n : ℝ) ^ 5 * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) +
          2 * (n : ℝ) * (1 / (2 : ℝ) ^ ((n + 7) / 8)) := by linarith
    exact hbd.trans (mul_le_mul hpref hinner (by positivity) (by positivity))
  have hcardR3 : (R3.card : ℝ) ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) := by
    have hsub : R3 ⊆ (Finset.univ : Finset (Fin n → Fin 3)).filter fun f =>
        15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n := by
      intro f hf
      obtain ⟨h1, h2, -⟩ := (Finset.mem_filter.mp hf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
    exact (by exact_mod_cast Finset.card_le_card hsub : (R3.card : ℝ) ≤ _).trans
      (card_partitions_peak_le n)
  have h3a := pow32_region3_cos hc0 hc1 hK hn5K
  have h3b := pow32_region3_three_quarters n
  have h3c := pow32_region3_boundary n
  calc
    ∑ f ∈ R3, ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖
      ≤ ∑ _f ∈ R3, (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
          (c ^ (n ^ 2 / 5) +
            8 * (n : ℝ) ^ 5 * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) +
            2 * (n : ℝ) * (1 / (2 : ℝ) ^ ((n + 7) / 8))) :=
        Finset.sum_le_sum hterm
    _ = (R3.card : ℝ) * ((2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
          (c ^ (n ^ 2 / 5) +
            8 * (n : ℝ) ^ 5 * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) +
            2 * (n : ℝ) * (1 / (2 : ℝ) ^ ((n + 7) / 8)))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32)) * ((2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
          (c ^ (n ^ 2 / 5) +
            8 * (n : ℝ) ^ 5 * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32) +
            2 * (n : ℝ) * (1 / (2 : ℝ) ^ ((n + 7) / 8)))) :=
        mul_le_mul_of_nonneg_right hcardR3 (by positivity)
    _ = ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) * (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) *
          c ^ (n ^ 2 / 5)) +
        8 * (n : ℝ) ^ 5 * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) *
          (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) * ((3 : ℝ) / 4) ^ ((15 * n + 31) / 32)) +
        2 * (n : ℝ) * ((2 : ℝ) ^ n * (2 : ℝ) ^ ((17 * n) / 32) *
          (2 : ℝ) ^ ((n / 2) * ((n + 1) / 2)) * (1 / (2 : ℝ) ^ ((n + 7) / 8))) := by ring
    _ ≤ ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n +
        8 * (n : ℝ) ^ 5 * (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) +
        2 * (n : ℝ) * (((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n) := by
        have hb1 := mul_le_mul_of_nonneg_left h3b (by positivity : (0 : ℝ) ≤ 8 * (n : ℝ) ^ 5)
        have hc1' := mul_le_mul_of_nonneg_left h3c (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ))
        linarith
    _ = (1 + 8 * (n : ℝ) ^ 5 + 2 * (n : ℝ)) * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
        ring

theorem fullThreeLayerOscillatingAvg4D_eventually_le_exp (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| < 1) :
    ∀ᶠ n in atTop, fullThreeLayerOscillatingAvg4D n maxK β ≤ ((39 : ℝ) / 40) ^ n := by
  let c : ℝ := |Real.cos (bd4CouplingAngle β / 2)|
  have hc0 : 0 ≤ c := abs_nonneg _
  have hc1 : c < 1 := hβ
  have hlimK : Tendsto (fun K : ℕ => 2 * c ^ (32 * K)) atTop (𝓝 0) := by
    have hsub : Tendsto (fun K : ℕ => 32 * K) atTop atTop :=
      tendsto_atTop.mpr fun m =>
        Filter.Eventually.mono (eventually_ge_atTop m) fun K hK => by omega
    have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).comp hsub).const_mul 2
    simpa using h
  obtain ⟨K, hK⟩ :=
    (hlimK.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ((19 : ℝ) / 20) ^ 32))).exists
  have hpoly_lim : Tendsto (fun n : ℕ => (84 : ℝ) * ((n : ℝ) ^ 7 / ((39 : ℝ) / 38) ^ n))
      atTop (𝓝 0) := by
    have h :=
      (tendsto_pow_const_div_const_pow_of_one_lt 7 (r := (39 : ℝ) / 38) (by norm_num)).const_mul 84
    simpa using h
  have hpoly_ev : ∀ᶠ n : ℕ in atTop,
      (84 : ℝ) * ((n : ℝ) ^ 7 / ((39 : ℝ) / 38) ^ n) ≤ 1 :=
    hpoly_lim.eventually (ge_mem_nhds (by norm_num))
  filter_upwards [eventually_ge_atTop (max 512 (5 * K)), hpoly_ev] with n hn hpoly_n
  have hn512 : 512 ≤ n := le_trans (le_max_left _ _) hn
  have hn5K : 5 * K ≤ n := le_trans (le_max_right _ _) hn
  let g : (Fin n → Fin 3) → ℝ := fun f => ‖fullLayeredOscillatingSum4DOfPartition f maxK β‖
  have hg_nn : ∀ f, 0 ≤ g f := fun _ => norm_nonneg _
  have hsum_tri : ‖fullThreeLayerOscillatingSum4D n maxK β‖ ≤
      ∑ f ∈ validThreeLayerPartitions n, g f := by
    rw [fullThreeLayerOscillatingSum4D_eq_sum_partitions]
    exact norm_sum_le _ _
  let R1 := (validThreeLayerPartitions n).filter fun f =>
    32 * (partMid f).card ≤ 15 * n ∨ 17 * n ≤ 32 * (partMid f).card
  let R2 := (validThreeLayerPartitions n).filter fun f =>
    15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
      (8 * (partBot f).card ≤ n ∨ 8 * (partTop f).card ≤ n)
  let R3 := (validThreeLayerPartitions n).filter fun f =>
    15 * n < 32 * (partMid f).card ∧ 32 * (partMid f).card < 17 * n ∧
      n < 8 * (partBot f).card ∧ n < 8 * (partTop f).card
  have hcov_R : validThreeLayerPartitions n ⊆ R1 ∪ R2 ∪ R3 := by
    intro f hf
    simp only [R1, R2, R3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : 32 * (partMid f).card ≤ 15 * n ∨ 17 * n ≤ 32 * (partMid f).card
    · exact Or.inl (Or.inl ⟨hf, h1⟩)
    · push Not at h1
      by_cases h2 : 8 * (partBot f).card ≤ n ∨ 8 * (partTop f).card ≤ n
      · exact Or.inl (Or.inr ⟨hf, h1.1, h1.2, h2⟩)
      · push Not at h2
        exact Or.inr ⟨hf, h1.1, h1.2, h2.1, h2.2⟩
  have hsum_split : ∑ f ∈ validThreeLayerPartitions n, g f ≤
      (∑ f ∈ R1, g f) + (∑ f ∈ R2, g f) + (∑ f ∈ R3, g f) := by
    calc
      ∑ f ∈ validThreeLayerPartitions n, g f
        ≤ ∑ f ∈ R1 ∪ R2 ∪ R3, g f :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov_R fun f _ _ => hg_nn f
      _ ≤ (∑ f ∈ R1 ∪ R2, g f) + (∑ f ∈ R3, g f) :=
          sum_union_le_add (R1 ∪ R2) R3 hg_nn
      _ ≤ (∑ f ∈ R1, g f) + (∑ f ∈ R2, g f) + (∑ f ∈ R3, g f) :=
          add_le_add (sum_union_le_add R1 R2 hg_nn) le_rfl
  have hR1 : ∑ f ∈ R1, g f ≤ ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n :=
    region1_sum_le hn512 maxK β
  have hR2 : ∑ f ∈ R2, g f ≤ 2 * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n :=
    region2_sum_le n maxK β
  have hR3 : ∑ f ∈ R3, g f ≤
      (1 + 8 * (n : ℝ) ^ 5 + 2 * (n : ℝ)) * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n :=
    region3_sum_le (by omega) hn5K maxK hK
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have h1_le_n5 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn1R
  have hn_le_n5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := le_self_pow₀ hn1R (by decide)
  have htot : ‖fullThreeLayerOscillatingSum4D n maxK β‖ ≤
      14 * (n : ℝ) ^ 5 * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
    have hsum123 : ‖fullThreeLayerOscillatingSum4D n maxK β‖ ≤
        (4 + 2 * (n : ℝ) + 8 * (n : ℝ) ^ 5) * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by
      linarith
    have hcoeff : 4 + 2 * (n : ℝ) + 8 * (n : ℝ) ^ 5 ≤ 14 * (n : ℝ) ^ 5 := by linarith
    have hfac_nn : 0 ≤ ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := by positivity
    nlinarith
  have htwo := (ThreeLayer.threeLayerCount_two_sided (by omega : 23 ≤ n)).2
  have htwoR : (2 : ℝ) ^ sharpExp n ≤
      (2 * (n + 1) * ((n + 1) / 2 + 1) : ℕ) * (ThreeLayer.threeLayerCount n : ℝ) := by
    unfold sharpExp
    exact_mod_cast htwo
  have hquad : ((2 * (n + 1) * ((n + 1) / 2 + 1) : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ 2 := by
    have hnat : 2 * (n + 1) * ((n + 1) / 2 + 1) ≤ 6 * n ^ 2 := by
      have hh : (n + 1) / 2 + 1 ≤ n := by omega
      have h1 : n + 1 ≤ 2 * n := by omega
      nlinarith
    exact_mod_cast hnat
  have h2E_le : (2 : ℝ) ^ sharpExp n ≤
      6 * (n : ℝ) ^ 2 * ((fullThreeLayerFinset n).card : ℝ) := by
    rw [card_fullThreeLayerFinset]
    exact htwoR.trans (mul_le_mul_of_nonneg_right hquad (Nat.cast_nonneg _))
  have hcard_pos : (0 : ℝ) < ((fullThreeLayerFinset n).card : ℝ) :=
    Nat.cast_pos.mpr (card_fullThreeLayerFinset_pos (by omega))
  have havg_le : fullThreeLayerOscillatingAvg4D n maxK β ≤
      84 * (n : ℝ) ^ 7 * ((19 : ℝ) / 20) ^ n := by
    unfold fullThreeLayerOscillatingAvg4D
    rw [div_le_iff₀ hcard_pos]
    calc
      ‖fullThreeLayerOscillatingSum4D n maxK β‖
        ≤ 14 * (n : ℝ) ^ 5 * ((19 : ℝ) / 20) ^ n * (2 : ℝ) ^ sharpExp n := htot
      _ ≤ 14 * (n : ℝ) ^ 5 * ((19 : ℝ) / 20) ^ n *
            (6 * (n : ℝ) ^ 2 * ((fullThreeLayerFinset n).card : ℝ)) :=
          mul_le_mul_of_nonneg_left h2E_le (by positivity)
      _ = 84 * (n : ℝ) ^ 7 * ((19 : ℝ) / 20) ^ n * ((fullThreeLayerFinset n).card : ℝ) := by ring
  have hsplit_exp : 84 * (n : ℝ) ^ 7 * ((19 : ℝ) / 20) ^ n =
      (84 * ((n : ℝ) ^ 7 / ((39 : ℝ) / 38) ^ n)) * ((39 : ℝ) / 40) ^ n := by
    have hratio : ((19 : ℝ) / 20) = ((39 : ℝ) / 40) / ((39 : ℝ) / 38) := by norm_num
    rw [hratio, div_pow]
    ring
  calc
    fullThreeLayerOscillatingAvg4D n maxK β
      ≤ 84 * (n : ℝ) ^ 7 * ((19 : ℝ) / 20) ^ n := havg_le
    _ = (84 * ((n : ℝ) ^ 7 / ((39 : ℝ) / 38) ^ n)) * ((39 : ℝ) / 40) ^ n := hsplit_exp
    _ ≤ 1 * ((39 : ℝ) / 40) ^ n :=
        mul_le_mul_of_nonneg_right hpoly_n (by positivity)
    _ = ((39 : ℝ) / 40) ^ n := one_mul _

theorem fullThreeLayerOscillatingAvg4D_tendsto_zero (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| < 1) :
    Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n maxK β) atTop (𝓝 0) :=
  squeeze_zero'
    (Eventually.of_forall fun n => fullThreeLayerOscillatingAvg4D_nonneg n maxK β)
    (fullThreeLayerOscillatingAvg4D_eventually_le_exp maxK hβ)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

private theorem cos_eq_one_imp_exists_int (x : ℝ) (h : Real.cos x = 1) :
    ∃ m : ℤ, x = (m : ℝ) * (2 * Real.pi) := by
  have hsin : Real.sin x = 0 := by
    have hsq := Real.sin_sq_add_cos_sq x
    rw [h] at hsq
    nlinarith
  have hexp : Complex.exp ((x : ℂ) * Complex.I) = 1 := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, hsin]
    simp
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp
  have hm' : (x : ℂ) = ((m : ℝ) * (2 * Real.pi) : ℝ) := by
    have hcancel : (x : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hm]
      push_cast
      ring
    exact mul_right_cancel₀ Complex.I_ne_zero hcancel
  exact ⟨m, Complex.ofReal_injective hm'⟩

theorem abs_cos_half_bd4CouplingAngle_eq_one_iff (β : ℝ) :
    |Real.cos (bd4CouplingAngle β / 2)| = 1 ↔
      ∃ k : ℤ, bd4CouplingAngle β = (k : ℝ) * (2 * Real.pi) := by
  constructor
  · intro h
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp h with hpos | hneg
    · obtain ⟨m, hm⟩ := cos_eq_one_imp_exists_int _ hpos
      refine ⟨2 * m, ?_⟩
      push_cast
      linarith
    · have hsub : Real.cos (bd4CouplingAngle β / 2 - Real.pi) = 1 := by
        rw [Real.cos_sub_pi, hneg, neg_neg]
      obtain ⟨m, hm⟩ := cos_eq_one_imp_exists_int _ hsub
      refine ⟨2 * m + 1, ?_⟩
      push_cast
      linarith
  · rintro ⟨k, hk⟩
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hhalf : bd4CouplingAngle β / 2 = (m : ℝ) * (2 * Real.pi) := by
        rw [hk]; push_cast; ring
      rw [hhalf, Real.cos_int_mul_two_pi, abs_one]
    · have hhalf : bd4CouplingAngle β / 2 = Real.pi + (m : ℝ) * (2 * Real.pi) := by
        rw [hk]; push_cast; ring
      rw [hhalf, Real.cos_add_int_mul_two_pi, Real.cos_pi, abs_neg, abs_one]

theorem fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one (n maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    fullThreeLayerOscillatingSum4D n maxK β = ((fullThreeLayerFinset n).card : ℂ) := by
  obtain ⟨k, hk⟩ := (abs_cos_half_bd4CouplingAngle_eq_one_iff β).mp hβ
  unfold fullThreeLayerOscillatingSum4D
  have hterm : ∀ P ∈ fullThreeLayerFinset n,
      Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) = 1 := by
    intro P _
    obtain ⟨M, hM⟩ := bdActionOfOrder_4d_eq_int_mul_bdCoeff4 P maxK
    rw [hM]
    have hreal : β * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) =
        ((M * k : ℤ) : ℝ) * (2 * Real.pi) := by
      have h1 : β * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) =
          (M : ℝ) * bd4CouplingAngle β := by
        unfold bd4CouplingAngle; ring
      rw [h1, hk]
      push_cast
      ring
    have harg : Complex.I * (β : ℂ) * (((M : ℝ) * TwoLayerSuppression.bdCoeff4 : ℝ) : ℂ) =
        ((M * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      calc
        Complex.I * (β : ℂ) * (((M : ℝ) * TwoLayerSuppression.bdCoeff4 : ℝ) : ℂ)
          = ((β * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) : ℝ) : ℂ) * Complex.I := by
            push_cast; ring
        _ = ((((M * k : ℤ) : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal]
        _ = ((M * k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (M * k)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]

theorem fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one {n : ℕ} (hn : 3 ≤ n)
    (maxK : ℕ) {β : ℝ} (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    fullThreeLayerOscillatingAvg4D n maxK β = 1 := by
  unfold fullThreeLayerOscillatingAvg4D
  rw [fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one n maxK hβ, Complex.norm_natCast]
  exact div_self (Nat.cast_pos.mpr (card_fullThreeLayerFinset_pos hn)).ne'

theorem fullThreeLayerOscillatingAvg4D_beta_zero {n : ℕ} (hn : 3 ≤ n) (maxK : ℕ) :
    fullThreeLayerOscillatingAvg4D n maxK 0 = 1 := by
  refine fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one hn maxK ?_
  unfold bd4CouplingAngle
  rw [zero_mul, zero_div, Real.cos_zero, abs_one]

theorem fullThreeLayerOscillatingAvg4D_tendsto_zero_iff (maxK : ℕ) (β : ℝ) :
    Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n maxK β) atTop (𝓝 0) ↔
      |Real.cos (bd4CouplingAngle β / 2)| < 1 := by
  constructor
  · intro hlim
    rcases lt_or_eq_of_le (Real.abs_cos_le_one (bd4CouplingAngle β / 2)) with hlt | heq
    · exact hlt
    · exfalso
      have hlim1 : Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n maxK β) atTop (𝓝 1) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop 3] with n hn
        exact (fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one hn maxK heq).symm
      have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique hlim hlim1
      norm_num at h01
  · exact fullThreeLayerOscillatingAvg4D_tendsto_zero maxK

theorem fullThreeLayerOscillatingAvg4D_dichotomy (maxK : ℕ) (β : ℝ) :
    (∀ᶠ n in atTop, fullThreeLayerOscillatingAvg4D n maxK β ≤ ((39 : ℝ) / 40) ^ n) ∨
      (∀ n, 3 ≤ n → fullThreeLayerOscillatingAvg4D n maxK β = 1) := by
  rcases lt_or_eq_of_le (Real.abs_cos_le_one (bd4CouplingAngle β / 2)) with hlt | heq
  · exact Or.inl (fullThreeLayerOscillatingAvg4D_eventually_le_exp maxK hlt)
  · exact Or.inr fun n hn => fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one hn maxK heq

theorem fullThreeLayerFinset_three_card :
    (fullThreeLayerFinset 3).card = 6 ∧ ThreeLayer.threeLayerCount 3 = 6 := by
  have hcnt : ThreeLayer.threeLayerCount 3 = 6 := by
    rw [threeLayerCount_eq_sum_partitions 3]
    have hterm : ∀ f ∈ validThreeLayerPartitions 3,
        (2 ^ (partBot f).card - 1) ^ (partMid f).card *
          (2 ^ (partTop f).card - 1) ^ (partMid f).card = 1 := by
      intro f hf
      obtain ⟨hA, hB, hC⟩ := (Finset.mem_filter.mp hf).2
      have hApos : 1 ≤ (partBot f).card := Finset.card_pos.mpr hA
      have hBpos : 1 ≤ (partMid f).card := Finset.card_pos.mpr hB
      have hCpos : 1 ≤ (partTop f).card := Finset.card_pos.mpr hC
      have hsum := partLayers_card_sum f
      have hA1 : (partBot f).card = 1 := by omega
      have hB1 : (partMid f).card = 1 := by omega
      have hC1 : (partTop f).card = 1 := by omega
      rw [hA1, hB1, hC1]
      norm_num
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one]
    decide
  exact ⟨(card_fullThreeLayerFinset 3).trans hcnt, hcnt⟩

theorem witness_fullLayeredOrders_fin_five :
    (∀ x : Fin 5, x ∈ ({0, 1} : Finset (Fin 5)) ∨ x ∈ ({2} : Finset (Fin 5)) ∨
      x ∈ ({3, 4} : Finset (Fin 5))) ∧
    ({2} : Finset (Fin 5)).Nonempty ∧
    (layeredOrdersFinset ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)).card = 16 ∧
    (fullLayeredOrdersFinset ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)).card = 9 ∧
    (nonFullLayeredOrdersFinset ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)).card = 7 := by
  have hcov : ∀ x : Fin 5, x ∈ ({0, 1} : Finset (Fin 5)) ∨ x ∈ ({2} : Finset (Fin 5)) ∨
      x ∈ ({3, 4} : Finset (Fin 5)) := by decide
  have hB : ({2} : Finset (Fin 5)).Nonempty := by decide
  have hlay : (layeredOrdersFinset ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)).card = 16 := by
    rw [card_layeredOrdersFinset]
    decide
  have hfull : (fullLayeredOrdersFinset ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)).card = 9 := by
    rw [card_fullLayeredOrdersFinset _ _ _ hcov hB]
    decide
  have hnonFull : (nonFullLayeredOrdersFinset ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)).card = 7 := by
    have hsum := card_full_add_card_nonFull ({0, 1} : Finset (Fin 5)) {2} {3, 4}
      (by decide) (by decide) (by decide)
    omega
  exact ⟨hcov, hB, hlay, hfull, hnonFull⟩

theorem witness_fullThreeLayer_oscillating_suppression_and_resonance :
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) = Real.pi ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) / 2)| = 0 ∧
    (∀ᶠ n in atTop,
      fullThreeLayerOscillatingAvg4D n 3 (Real.pi * Real.sqrt 6 / 4) ≤ ((39 : ℝ) / 40) ^ n) ∧
    Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n 3 (Real.pi * Real.sqrt 6 / 4))
      atTop (𝓝 0) ∧
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) = 2 * Real.pi / 3 ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) / 2)| = 1 / 2 ∧
    Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n 3 (Real.pi * Real.sqrt 6 / 6))
      atTop (𝓝 0) ∧
    Real.pi * Real.sqrt 6 / 2 ≠ 0 ∧
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) = 2 * Real.pi ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 ∧
    (∀ n, 3 ≤ n → fullThreeLayerOscillatingAvg4D n 3 (Real.pi * Real.sqrt 6 / 2) = 1) ∧
    (∀ n, 3 ≤ n → fullThreeLayerOscillatingAvg4D n 3 0 = 1) := by
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hθ1 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) = Real.pi := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [h6]
  have hcos1 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) / 2)| = 0 := by
    rw [hθ1, Real.cos_pi_div_two, abs_zero]
  have hlt1 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) / 2)| < 1 := by
    rw [hcos1]; norm_num
  have hθ2 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) = 2 * Real.pi / 3 := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [h6]
    ring
  have hcos2 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) / 2)| = 1 / 2 := by
    rw [hθ2, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  have hlt2 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) / 2)| < 1 := by
    rw [hcos2]; norm_num
  have hβ3ne : Real.pi * Real.sqrt 6 / 2 ≠ 0 := by positivity
  have hθ3 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) = 2 * Real.pi := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [h6]
    ring
  have hcos3 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 := by
    rw [hθ3, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, abs_neg, abs_one]
  exact ⟨hθ1, hcos1,
    fullThreeLayerOscillatingAvg4D_eventually_le_exp 3 hlt1,
    fullThreeLayerOscillatingAvg4D_tendsto_zero 3 hlt1,
    hθ2, hcos2,
    fullThreeLayerOscillatingAvg4D_tendsto_zero 3 hlt2,
    hβ3ne, hθ3, hcos3,
    fun n hn => fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one hn 3 hcos3,
    fun n hn => fullThreeLayerOscillatingAvg4D_beta_zero hn 3⟩

assert_no_sorry partLayers_disjoint
assert_no_sorry mem_fullThreeLayerFinset
assert_no_sorry card_fullThreeLayerFinset
assert_no_sorry fullThreeLayerFinset_nonempty_iff
assert_no_sorry card_fullThreeLayerFinset_pos
assert_no_sorry fullLayeredOrdersOfPartition_pairwiseDisjoint
assert_no_sorry fullThreeLayerFinset_eq_disjiUnion
assert_no_sorry fullThreeLayerOscillatingSum4D_eq_sum_partitions
assert_no_sorry card_fullLayeredOrdersFinset
assert_no_sorry threeLayerCount_eq_sum_partitions
assert_no_sorry card_nonFullLayeredOrdersFinset_le
assert_no_sorry norm_fullLayeredOscillatingSum4D_le
assert_no_sorry fullThreeLayerOscillatingSum4D_eq_three
assert_no_sorry fullThreeLayerOscillatingAvg4D_eq_three
assert_no_sorry bdActionOfOrder_4d_eq_int_mul_bdCoeff4
assert_no_sorry fullThreeLayerOscillatingAvg4D_nonneg
assert_no_sorry fullThreeLayerOscillatingAvg4D_le_one
assert_no_sorry fullThreeLayerOscillatingAvg4D_eventually_le_exp
assert_no_sorry fullThreeLayerOscillatingAvg4D_tendsto_zero
assert_no_sorry abs_cos_half_bd4CouplingAngle_eq_one_iff
assert_no_sorry fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one
assert_no_sorry fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one
assert_no_sorry fullThreeLayerOscillatingAvg4D_beta_zero
assert_no_sorry fullThreeLayerOscillatingAvg4D_tendsto_zero_iff
assert_no_sorry fullThreeLayerOscillatingAvg4D_dichotomy
assert_no_sorry fullThreeLayerFinset_three_card
assert_no_sorry witness_fullLayeredOrders_fin_five
assert_no_sorry witness_fullThreeLayer_oscillating_suppression_and_resonance

assert_pure_kernel fullThreeLayerFinset
assert_pure_kernel fullThreeLayerOscillatingSum4D
assert_pure_kernel fullThreeLayerOscillatingAvg4D
assert_pure_kernel partBot
assert_pure_kernel partMid
assert_pure_kernel partTop
assert_pure_kernel partLayers_disjoint
assert_pure_kernel validThreeLayerPartitions
assert_pure_kernel IsFullThreeLayerWith
assert_pure_kernel fullLayeredOrdersFinset
assert_pure_kernel nonFullLayeredOrdersFinset
assert_pure_kernel fullLayeredOscillatingSum4D
assert_pure_kernel fullLayeredOrdersOfPartition
assert_pure_kernel fullLayeredOscillatingSum4DOfPartition
assert_pure_kernel mem_fullThreeLayerFinset
assert_pure_kernel card_fullThreeLayerFinset
assert_pure_kernel fullThreeLayerFinset_nonempty_iff
assert_pure_kernel card_fullThreeLayerFinset_pos
assert_pure_kernel fullLayeredOrdersOfPartition_pairwiseDisjoint
assert_pure_kernel fullThreeLayerFinset_eq_disjiUnion
assert_pure_kernel fullThreeLayerOscillatingSum4D_eq_sum_partitions
assert_pure_kernel card_fullLayeredOrdersFinset
assert_pure_kernel threeLayerCount_eq_sum_partitions
assert_pure_kernel card_nonFullLayeredOrdersFinset_le
assert_pure_kernel norm_fullLayeredOscillatingSum4D_le
assert_pure_kernel fullThreeLayerOscillatingSum4D_eq_three
assert_pure_kernel fullThreeLayerOscillatingAvg4D_eq_three
assert_pure_kernel bdActionOfOrder_4d_eq_int_mul_bdCoeff4
assert_pure_kernel fullThreeLayerOscillatingAvg4D_nonneg
assert_pure_kernel fullThreeLayerOscillatingAvg4D_le_one
assert_pure_kernel fullThreeLayerOscillatingAvg4D_eventually_le_exp
assert_pure_kernel fullThreeLayerOscillatingAvg4D_tendsto_zero
assert_pure_kernel abs_cos_half_bd4CouplingAngle_eq_one_iff
assert_pure_kernel fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one
assert_pure_kernel fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one
assert_pure_kernel fullThreeLayerOscillatingAvg4D_beta_zero
assert_pure_kernel fullThreeLayerOscillatingAvg4D_tendsto_zero_iff
assert_pure_kernel fullThreeLayerOscillatingAvg4D_dichotomy
assert_pure_kernel fullThreeLayerFinset_three_card
assert_pure_kernel witness_fullLayeredOrders_fin_five
assert_pure_kernel witness_fullThreeLayer_oscillating_suppression_and_resonance

assert_statement_coupled mem_fullThreeLayerFinset [fullThreeLayerFinset, ThreeLayer.FullThreeLayer]
assert_statement_coupled card_fullThreeLayerFinset
  [fullThreeLayerFinset, ThreeLayer.threeLayerCount]
assert_statement_coupled fullThreeLayerFinset_nonempty_iff [fullThreeLayerFinset]
assert_statement_coupled card_fullThreeLayerFinset_pos [fullThreeLayerFinset]
assert_statement_coupled fullLayeredOrdersOfPartition_pairwiseDisjoint
  [validThreeLayerPartitions, fullLayeredOrdersOfPartition]
assert_statement_coupled fullThreeLayerFinset_eq_disjiUnion
  [fullThreeLayerFinset, validThreeLayerPartitions, fullLayeredOrdersOfPartition]
assert_statement_coupled fullThreeLayerOscillatingSum4D_eq_sum_partitions
  [fullThreeLayerOscillatingSum4D, validThreeLayerPartitions,
   fullLayeredOscillatingSum4DOfPartition]
assert_statement_coupled card_fullLayeredOrdersFinset [fullLayeredOrdersFinset]
assert_statement_coupled threeLayerCount_eq_sum_partitions
  [ThreeLayer.threeLayerCount, validThreeLayerPartitions, partBot, partMid, partTop]
assert_statement_coupled card_nonFullLayeredOrdersFinset_le [nonFullLayeredOrdersFinset]
assert_statement_coupled norm_fullLayeredOscillatingSum4D_le
  [fullLayeredOscillatingSum4D, bd4CouplingAngle, threeLayerErrorPoly]
assert_statement_coupled fullThreeLayerOscillatingSum4D_eq_three [fullThreeLayerOscillatingSum4D]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_eq_three [fullThreeLayerOscillatingAvg4D]
assert_statement_coupled bdActionOfOrder_4d_eq_int_mul_bdCoeff4
  [bdActionOfOrder, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_eventually_le_exp
  [fullThreeLayerOscillatingAvg4D, bd4CouplingAngle]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_tendsto_zero
  [fullThreeLayerOscillatingAvg4D, bd4CouplingAngle]
assert_statement_coupled abs_cos_half_bd4CouplingAngle_eq_one_iff [bd4CouplingAngle]
assert_statement_coupled fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one
  [fullThreeLayerOscillatingSum4D, fullThreeLayerFinset, bd4CouplingAngle]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one
  [fullThreeLayerOscillatingAvg4D, bd4CouplingAngle]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_beta_zero [fullThreeLayerOscillatingAvg4D]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_tendsto_zero_iff
  [fullThreeLayerOscillatingAvg4D, bd4CouplingAngle]
assert_statement_coupled fullThreeLayerOscillatingAvg4D_dichotomy [fullThreeLayerOscillatingAvg4D]
assert_statement_coupled fullThreeLayerFinset_three_card
  [fullThreeLayerFinset, ThreeLayer.threeLayerCount]
assert_statement_coupled witness_fullLayeredOrders_fin_five
  [layeredOrdersFinset, fullLayeredOrdersFinset, nonFullLayeredOrdersFinset]
assert_statement_coupled witness_fullThreeLayer_oscillating_suppression_and_resonance
  [bd4CouplingAngle, fullThreeLayerOscillatingAvg4D]

end PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D
