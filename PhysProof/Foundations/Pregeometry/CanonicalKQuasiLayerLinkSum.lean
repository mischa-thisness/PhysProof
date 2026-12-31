import PhysProof.Foundations.Pregeometry.TwoLayerOscillatingSum
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersDimension

/-! Canonical k-Quasi-Layer Link Action Sum — For the link action (not full 4D BD), fixed k ≥ 1, cos(βc₄) ≤ -1/2, the sum over labelled no-skip-link ≤k-layered orders has norm ≤ (2k-1)^n, o(2D order count); B6 stays open. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.CanonicalKQuasiLayerLinkSum

open PhysProof.Pregeometry

def IsOrderLink {α : Type} (P : PartialOrder α) (x y : α) : Prop :=
  P.lt x y ∧ ∀ z : α, ¬ (P.lt x z ∧ P.lt z y)

open Classical in
def canonicalRemSet {α : Type} [Fintype α] (P : PartialOrder α) : ℕ → Finset α
  | 0 => Finset.univ
  | j + 1 =>
      let R := canonicalRemSet P j
      R.filter fun x => ∃ y ∈ R, P.lt y x

open Classical in
def canonicalLayerSet {α : Type} [Fintype α] (P : PartialOrder α) (j : ℕ) : Finset α :=
  let R := canonicalRemSet P j
  R.filter fun x => ∀ y ∈ R, ¬ P.lt y x

def IsCanonicalKQuasiLayerOn {α : Type} [Fintype α] (k : ℕ) (P : PartialOrder α) : Prop :=
  canonicalRemSet P k = ∅ ∧
    ∀ x y : α, IsOrderLink P x y →
      ∀ j : ℕ, x ∈ canonicalLayerSet P j → y ∈ canonicalLayerSet P (j + 1)

def IsCanonicalKQuasiLayer (k n : ℕ) (P : PartialOrder (Fin n)) : Prop :=
  IsCanonicalKQuasiLayerOn k P

open Classical in
def canonicalKQuasiLayerOrders (k n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | IsCanonicalKQuasiLayer k n P}).toFinset

open Classical in
def linkCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => IsOrderLink P p.1 p.2).card

def linkAction4D {n : ℕ} (P : PartialOrder (Fin n)) : ℝ :=
  TwoLayerSuppression.bdCoeff4 * ((n : ℝ) - (linkCount P : ℝ))

def canonicalKQLLinkSum (k n : ℕ) (z : ℂ) : ℂ :=
  ∑ P ∈ canonicalKQuasiLayerOrders k n, z ^ linkCount P

def canonicalKQLLinkActionSum4D (k n : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ canonicalKQuasiLayerOrders k n,
    Complex.exp (Complex.I * (β : ℂ) * (linkAction4D P : ℂ))

def canonicalKQLLinkLayerWeight : ℕ → ℕ → ℕ → ℂ → ℂ
  | 0, n, m, _ => if n = 0 ∧ m = 0 then 1 else 0
  | k + 1, n, m, z =>
      if m ≤ n then
        (Nat.choose n m : ℂ) *
          ∑ r ∈ Finset.range (n - m + 1),
            ((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight k (n - m) r z
      else 0

def canonicalKQLLinkClosedForm (k n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), canonicalKQLLinkLayerWeight k n m z

def canonicalThreeQLLinkClosedForm (n : ℕ) (z : ℂ) : ℂ :=
  ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) *
    ∑ r ∈ Finset.range (n - m + 1), (Nat.choose (n - m) r : ℂ) *
      ((1 + z) ^ m - 1) ^ r * ((1 + z) ^ r - 1) ^ (n - m - r)

def canonicalKQLLinkSumToMinkowskiTwoRatio (k n : ℕ) (z : ℂ) : ℝ :=
  ‖canonicalKQLLinkSum k n z‖ / (ThreeLayer.minkowskiTwoOrderCount n : ℝ)

def canonicalKQLLinkAction4DToMinkowskiTwoRatio (k n : ℕ) (β : ℝ) : ℝ :=
  ‖canonicalKQLLinkActionSum4D k n β‖ / (ThreeLayer.minkowskiTwoOrderCount n : ℝ)

@[instance_reducible]
def chain3Order : PartialOrder (Fin 3) := inferInstance

@[instance_reducible]
def skipLinkOrder4 : PartialOrder (Fin 4) :=
  ThreeLayer.layeredOrder ({0, 1} : Finset (Fin 4)) ({2} : Finset (Fin 4)) ({3} : Finset (Fin 4))
    (by decide) (by decide) (by decide)
    (fun a b => a = 0 ∧ b = 2) (fun b c => b = 2 ∧ c = 3)

theorem mem_canonicalKQuasiLayerOrders {k n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ canonicalKQuasiLayerOrders k n ↔ IsCanonicalKQuasiLayer k n P := by
  unfold canonicalKQuasiLayerOrders
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem isOrderLink_iff_isLink {n : ℕ} (P : PartialOrder (Fin n)) (x y : Fin n) :
    IsOrderLink P x y ↔ @IsLink (Fin n) (TwoLayerOscillatingSum.finCausalSet P) x y := by
  let instC : CausalSet (Fin n) := TwoLayerOscillatingSum.finCausalSet P
  have hmem : ∀ z : Fin n, z ∈ @causalInterval (Fin n) instC x y ↔ P.le x z ∧ P.le z y := by
    intro z
    exact @Finset.mem_Icc (Fin n) P.toPreorder instC.toLocallyFiniteOrder x y z
  unfold IsOrderLink IsLink
  constructor
  · rintro ⟨hlt, hno⟩
    refine ⟨hlt, ?_⟩
    have hne : x ≠ y := @ne_of_lt _ P.toPreorder x y hlt
    have hle : P.le x y := @le_of_lt _ P.toPreorder x y hlt
    have heq : @causalInterval (Fin n) instC x y = {x, y} := by
      ext z
      rw [hmem z, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hxz, hzy⟩
        by_cases hzx : z = x
        · exact Or.inl hzx
        · by_cases hzy' : z = y
          · exact Or.inr hzy'
          · exfalso
            exact hno z ⟨(@lt_iff_le_and_ne _ P x z).mpr ⟨hxz, Ne.symm hzx⟩,
              (@lt_iff_le_and_ne _ P z y).mpr ⟨hzy, hzy'⟩⟩
      · rintro (hz | hz)
        · rw [hz]; exact ⟨P.le_refl x, hle⟩
        · rw [hz]; exact ⟨hle, P.le_refl y⟩
    rw [heq, Finset.card_pair hne]
  · rintro ⟨hlt, hcard⟩
    refine ⟨hlt, ?_⟩
    have hne : x ≠ y := @ne_of_lt _ P.toPreorder x y hlt
    have hle : P.le x y := @le_of_lt _ P.toPreorder x y hlt
    have hsub : ({x, y} : Finset (Fin n)) ⊆ @causalInterval (Fin n) instC x y := by
      intro z hz
      rw [hmem z]
      rcases Finset.mem_insert.mp hz with hz | hz
      · rw [hz]; exact ⟨P.le_refl x, hle⟩
      · rw [Finset.mem_singleton.mp hz]; exact ⟨hle, P.le_refl y⟩
    have heq : ({x, y} : Finset (Fin n)) = @causalInterval (Fin n) instC x y :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard, Finset.card_pair hne])
    intro z ⟨hxz, hzy⟩
    have hzI : z ∈ @causalInterval (Fin n) instC x y :=
      (hmem z).mpr ⟨@le_of_lt _ P.toPreorder x z hxz, @le_of_lt _ P.toPreorder z y hzy⟩
    rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hzI
    rcases hzI with hz | hz
    · rw [hz] at hxz; exact @lt_irrefl _ P.toPreorder x hxz
    · rw [hz] at hzy; exact @lt_irrefl _ P.toPreorder y hzy

theorem linkCount_eq_intervalCount_zero {n : ℕ} (P : PartialOrder (Fin n)) :
    linkCount P =
      @TwoLayerSuppression.intervalCount (Fin n) (TwoLayerOscillatingSum.finCausalSet P)
        inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) 0 := by
  classical
  letI : CausalSet (Fin n) := TwoLayerOscillatingSum.finCausalSet P
  unfold linkCount TwoLayerSuppression.intervalCount
  rw [Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hlt_iff : (P.le x y ∧ x ≠ y) ↔ P.lt x y := (@lt_iff_le_and_ne _ P x y).symm
  have hopen : ∀ z : Fin n,
      z ∈ @openCausalInterval (Fin n) this inferInstance inferInstance
        (fun u v => Classical.propDecidable (P.le u v)) x y ↔ P.lt x z ∧ P.lt z y := by
    intro z
    unfold openCausalInterval causalInterval
    simp only [Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hxz, hzy⟩, hzx, hzy'⟩
      exact ⟨(@lt_iff_le_and_ne _ P x z).mpr ⟨hxz, Ne.symm hzx⟩,
        (@lt_iff_le_and_ne _ P z y).mpr ⟨hzy, hzy'⟩⟩
    · rintro ⟨hxz, hzy⟩
      exact ⟨⟨@le_of_lt _ P.toPreorder x z hxz, @le_of_lt _ P.toPreorder z y hzy⟩,
        (@ne_of_lt _ P.toPreorder x z hxz).symm, @ne_of_lt _ P.toPreorder z y hzy⟩
  have hcard0 :
      (@openCausalInterval (Fin n) this inferInstance inferInstance
        (fun u v => Classical.propDecidable (P.le u v)) x y).card = 0 ↔
      ∀ z : Fin n, ¬ (P.lt x z ∧ P.lt z y) := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    exact forall_congr' fun z => not_congr (hopen z)
  by_cases hlt : P.lt x y
  · have hle : P.le x y ∧ x ≠ y := hlt_iff.mpr hlt
    change (if IsOrderLink P x y then 1 else 0) =
      if P.le x y ∧ x ≠ y then orderIntervalCount x y 0 else 0
    rw [if_pos hle]
    unfold orderIntervalCount
    by_cases hno : ∀ z : Fin n, ¬ (P.lt x z ∧ P.lt z y)
    · have hl : IsOrderLink P x y := ⟨hlt, hno⟩
      have hc0 := hcard0.mpr hno
      rw [if_pos hl]
      split_ifs with h
      · rfl
      · exact absurd hc0 h
    · have hl : ¬ IsOrderLink P x y := fun h => hno h.2
      rw [if_neg hl]
      split_ifs with h
      · exact absurd (hcard0.mp h) hno
      · rfl
  · have hle : ¬ (P.le x y ∧ x ≠ y) := fun h => hlt (hlt_iff.mp h)
    have hl : ¬ IsOrderLink P x y := fun h => hlt h.1
    change (if IsOrderLink P x y then 1 else 0) =
      if P.le x y ∧ x ≠ y then orderIntervalCount x y 0 else 0
    rw [if_neg hl, if_neg hle]

theorem linkAction4D_eq_bdActionOfOrder_zero {n : ℕ} (P : PartialOrder (Fin n)) :
    linkAction4D P = TwoLayerOscillatingSum.bdActionOfOrder P 4 0 := by
  unfold linkAction4D TwoLayerOscillatingSum.bdActionOfOrder
  rw [@TwoLayerSuppression.benincasaDowkerAction_eq_sum_intervalCount (Fin n)
    (TwoLayerOscillatingSum.finCausalSet P) inferInstance inferInstance
    (fun x y => Classical.propDecidable (P.le x y)) 4 0,
    Finset.range_one, Finset.sum_singleton, TwoLayerSuppression.bdElementCoefficient_four,
    TwoLayerSuppression.bdCoefficient_four_zero, Fintype.card_fin,
    ← linkCount_eq_intervalCount_zero P]
  ring

private theorem mem_canonicalRemSet_succ {α : Type} [Fintype α] (P : PartialOrder α)
    (j : ℕ) (x : α) :
    x ∈ canonicalRemSet P (j + 1) ↔
      x ∈ canonicalRemSet P j ∧ ∃ y ∈ canonicalRemSet P j, P.lt y x := by
  simp only [canonicalRemSet, Finset.mem_filter]

private theorem mem_canonicalLayerSet {α : Type} [Fintype α] (P : PartialOrder α)
    (j : ℕ) (x : α) :
    x ∈ canonicalLayerSet P j ↔
      x ∈ canonicalRemSet P j ∧ ∀ y ∈ canonicalRemSet P j, ¬ P.lt y x := by
  simp only [canonicalLayerSet, Finset.mem_filter]

private theorem canonicalRemSet_succ_subset {α : Type} [Fintype α] (P : PartialOrder α)
    (j : ℕ) :
    canonicalRemSet P (j + 1) ⊆ canonicalRemSet P j := by
  intro x hx
  exact ((mem_canonicalRemSet_succ P j x).mp hx).1

private theorem canonicalRemSet_antitone {α : Type} [Fintype α] (P : PartialOrder α)
    {i j : ℕ} (h : i ≤ j) :
    canonicalRemSet P j ⊆ canonicalRemSet P i := by
  induction j, h using Nat.le_induction with
  | base => exact Finset.Subset.rfl
  | succ j _ ih => exact (canonicalRemSet_succ_subset P j).trans ih

private theorem canonicalRemSet_empty_of_le {α : Type} [Fintype α] (P : PartialOrder α)
    {i j : ℕ} (h : i ≤ j) (hi : canonicalRemSet P i = ∅) :
    canonicalRemSet P j = ∅ := by
  have hsub := canonicalRemSet_antitone P h
  rw [hi] at hsub
  exact Finset.subset_empty.mp hsub

private theorem canonicalLayerSet_subset_remSet {α : Type} [Fintype α] (P : PartialOrder α)
    (j : ℕ) :
    canonicalLayerSet P j ⊆ canonicalRemSet P j := by
  intro x hx
  exact ((mem_canonicalLayerSet P j x).mp hx).1

private theorem canonicalRemSet_succ_eq_sdiff {α : Type} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (j : ℕ) :
    canonicalRemSet P (j + 1) = canonicalRemSet P j \ canonicalLayerSet P j := by
  ext x
  rw [mem_canonicalRemSet_succ, Finset.mem_sdiff, mem_canonicalLayerSet]
  constructor
  · rintro ⟨hx, y, hy, hlt⟩
    exact ⟨hx, fun h => h.2 y hy hlt⟩
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, ?_⟩
    by_contra hnone
    push Not at hnone
    exact hnot ⟨hx, hnone⟩

private theorem canonicalRemSet_upward {α : Type} [Fintype α] (P : PartialOrder α)
    (j : ℕ) {x y : α} (hx : x ∈ canonicalRemSet P j) (hlt : P.lt x y) :
    y ∈ canonicalRemSet P j := by
  induction j with
  | zero => exact Finset.mem_univ y
  | succ j ih =>
    have hx' : x ∈ canonicalRemSet P j := canonicalRemSet_succ_subset P j hx
    exact (mem_canonicalRemSet_succ P j y).mpr ⟨ih hx', x, hx', hlt⟩

private theorem exists_minimal_in_nonempty {α : Type} (P : PartialOrder α)
    {S : Finset α} (hS : S.Nonempty) :
    ∃ m ∈ S, ∀ y ∈ S, ¬ P.lt y m := by
  classical
  obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image S
    (fun x => (S.filter fun y => P.lt y x).card) hS
  refine ⟨m, hm, fun y hy hlt => ?_⟩
  have hsub : S.filter (fun z => P.lt z y) ⊂ S.filter (fun z => P.lt z m) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun z hz => ?_, fun heq => ?_⟩
    · rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, @lt_trans _ P.toPreorder z y m hz.2 hlt⟩
    · have hym : y ∈ S.filter (fun z => P.lt z m) := Finset.mem_filter.mpr ⟨hy, hlt⟩
      rw [← heq, Finset.mem_filter] at hym
      exact @lt_irrefl _ P.toPreorder y hym.2
  exact Nat.not_le.mpr (Finset.card_lt_card hsub) (hmin y hy)

private theorem exists_minimal_le {α : Type} [Fintype α] (P : PartialOrder α) (x : α) :
    ∃ a ∈ canonicalLayerSet P 0, P.le a x := by
  classical
  let S : Finset α := Finset.univ.filter fun y => P.le y x
  have hS : S.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, P.le_refl x⟩⟩
  obtain ⟨a, ha, hmin⟩ := exists_minimal_in_nonempty P hS
  have hax : P.le a x := (Finset.mem_filter.mp ha).2
  refine ⟨a, (mem_canonicalLayerSet P 0 a).mpr ⟨Finset.mem_univ a, fun y _ hy => ?_⟩, hax⟩
  have hyS : y ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, P.le_trans y a x (@le_of_lt _ P.toPreorder y a hy) hax⟩
  exact hmin y hyS hy

private theorem exists_link_le_of_lt {α : Type} [Fintype α] (P : PartialOrder α)
    {x y : α} (hxy : P.lt x y) :
    ∃ b : α, IsOrderLink P x b ∧ P.le b y := by
  classical
  let S : Finset α := Finset.univ.filter fun z => P.lt x z ∧ P.le z y
  have hS : S.Nonempty := ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy, P.le_refl y⟩⟩
  obtain ⟨b, hb, hmin⟩ := exists_minimal_in_nonempty P hS
  obtain ⟨hxb, hby⟩ := (Finset.mem_filter.mp hb).2
  refine ⟨b, ⟨hxb, fun z ⟨hxz, hzb⟩ => ?_⟩, hby⟩
  have hzS : z ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ z, hxz, P.le_trans z b y (@le_of_lt _ P.toPreorder z b hzb) hby⟩
  exact hmin z hzS hzb

private theorem canonicalLayerSet_zero_iff {α : Type} [Fintype α] (P : PartialOrder α) (x : α) :
    x ∈ canonicalLayerSet P 0 ↔ ∀ y : α, ¬ P.lt y x := by
  rw [mem_canonicalLayerSet]
  simp only [canonicalRemSet, Finset.mem_univ, true_and, true_implies]

private theorem canonicalLayerSet_one_iff {α : Type} [Fintype α] (P : PartialOrder α) (x : α) :
    x ∈ canonicalLayerSet P 1 ↔
      (∃ y : α, P.lt y x) ∧ ∀ y : α, P.lt y x → ∀ z : α, ¬ P.lt z y := by
  rw [mem_canonicalLayerSet, mem_canonicalRemSet_succ]
  simp only [canonicalRemSet, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hyx z hzy => ?_⟩
    have hy : y ∈ canonicalRemSet P 1 :=
      (mem_canonicalRemSet_succ P 0 y).mpr ⟨Finset.mem_univ y, z, Finset.mem_univ z, hzy⟩
    exact h2 y hy hyx
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun y hy hyx => ?_⟩
    obtain ⟨_, z, _, hzy⟩ := (mem_canonicalRemSet_succ P 0 y).mp hy
    exact h2 y hyx z hzy

theorem canonicalKQuasiLayerOrders_mono {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) :
    canonicalKQuasiLayerOrders k₁ n ⊆ canonicalKQuasiLayerOrders k₂ n := by
  intro P hP
  rw [mem_canonicalKQuasiLayerOrders] at hP ⊢
  exact ⟨canonicalRemSet_empty_of_le P h hP.1, hP.2⟩

theorem canonicalKQuasiLayerOrders_one_eq_singleton (n : ℕ) :
    canonicalKQuasiLayerOrders 1 n = {ThreeLayer.discreteOrder n} := by
  ext P
  rw [mem_canonicalKQuasiLayerOrders, Finset.mem_singleton]
  have hdisc_lt : ∀ x y : Fin n, ¬ (ThreeLayer.discreteOrder n).lt x y := by
    intro x y hlt
    unfold ThreeLayer.discreteOrder at hlt
    rw [ThreeLayer.layeredOrder_lt] at hlt
    rcases hlt with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> exact Finset.notMem_empty x h
  constructor
  · intro hP
    have hno : ∀ x y : Fin n, ¬ P.lt x y := by
      intro x y hlt
      have hy : y ∈ canonicalRemSet P 1 :=
        (mem_canonicalRemSet_succ P 0 y).mpr ⟨Finset.mem_univ y, x, Finset.mem_univ x, hlt⟩
      rw [hP.1] at hy
      exact Finset.notMem_empty y hy
    refine PartialOrder.ext_lt fun x y => ?_
    exact ⟨fun h => absurd h (hno x y), fun h => absurd h (hdisc_lt x y)⟩
  · rintro rfl
    refine ⟨?_, fun x y hlink => absurd hlink.1 (hdisc_lt x y)⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨_, y, _, hlt⟩ := (mem_canonicalRemSet_succ _ 0 x).mp hx
    exact hdisc_lt y x hlt

private theorem canonicalRemSet_two_empty_iff_noThreeChain {n : ℕ} (P : PartialOrder (Fin n)) :
    canonicalRemSet P 2 = ∅ ↔ ¬ ThreeLayer.HasThreeChain P := by
  rw [Finset.eq_empty_iff_forall_notMem]
  unfold ThreeLayer.HasThreeChain
  constructor
  · rintro h ⟨x, y, z, hxy, hyz⟩
    have hy : y ∈ canonicalRemSet P 1 :=
      (mem_canonicalRemSet_succ P 0 y).mpr ⟨Finset.mem_univ y, x, Finset.mem_univ x, hxy⟩
    have hz1 : z ∈ canonicalRemSet P 1 :=
      (mem_canonicalRemSet_succ P 0 z).mpr ⟨Finset.mem_univ z, y, Finset.mem_univ y, hyz⟩
    have hz2 : z ∈ canonicalRemSet P 2 :=
      (mem_canonicalRemSet_succ P 1 z).mpr ⟨hz1, y, hy, hyz⟩
    exact h z hz2
  · intro hno z hz
    obtain ⟨_, y, hy, hyz⟩ := (mem_canonicalRemSet_succ P 1 z).mp hz
    obtain ⟨_, x, _, hxy⟩ := (mem_canonicalRemSet_succ P 0 y).mp hy
    exact hno ⟨x, y, z, hxy, hyz⟩

theorem canonicalKQuasiLayerOrders_two_eq_twoLayerOrders (n : ℕ) :
    canonicalKQuasiLayerOrders 2 n = TwoLayerOscillatingSum.twoLayerOrders n := by
  ext P
  rw [mem_canonicalKQuasiLayerOrders, TwoLayerOscillatingSum.mem_twoLayerOrders]
  constructor
  · intro hP
    exact (canonicalRemSet_two_empty_iff_noThreeChain P).mp hP.1
  · intro hno
    have hrem2 : canonicalRemSet P 2 = ∅ :=
      (canonicalRemSet_two_empty_iff_noThreeChain P).mpr hno
    refine ⟨hrem2, fun x y hlink j hx => ?_⟩
    have hj0 : j = 0 := by
      cases j with
      | zero => rfl
      | succ j' =>
        have hx1 : x ∈ canonicalRemSet P 1 :=
          canonicalRemSet_antitone P (Nat.succ_le_succ (Nat.zero_le j'))
            (canonicalLayerSet_subset_remSet P (j' + 1) hx)
        obtain ⟨_, w, _, hwx⟩ := (mem_canonicalRemSet_succ P 0 x).mp hx1
        exact (hno ⟨w, x, y, hwx, hlink.1⟩).elim
    subst hj0
    rw [canonicalLayerSet_one_iff]
    exact ⟨⟨x, hlink.1⟩, fun w hwy z hzw => hno ⟨z, w, y, hzw, hwy⟩⟩

theorem canonicalKQLLinkSum_two_eq_twoLayerWeightSum (n : ℕ) (z : ℂ) :
    canonicalKQLLinkSum 2 n z = TwoLayerOscillatingSum.twoLayerWeightSum n z := by
  unfold canonicalKQLLinkSum TwoLayerOscillatingSum.twoLayerWeightSum
  rw [canonicalKQuasiLayerOrders_two_eq_twoLayerOrders]
  refine Finset.sum_congr rfl fun P hP => ?_
  have hno : ¬ ThreeLayer.HasThreeChain P := TwoLayerOscillatingSum.mem_twoLayerOrders.mp hP
  congr 1
  unfold linkCount TwoLayerOscillatingSum.strictRelCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, fun w ⟨h1, h2⟩ => hno ⟨p.1, w, p.2, h1, h2⟩⟩⟩

open Classical in
private def kqlOrdersOn (k : ℕ) (α : Type) [Fintype α] : Finset (PartialOrder α) :=
  haveI : Finite (PartialOrder α) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder α | IsCanonicalKQuasiLayerOn k P}).toFinset

open Classical in
private def linkCountOn {α : Type} [Fintype α] (P : PartialOrder α) : ℕ :=
  (Finset.univ.filter fun p : α × α => IsOrderLink P p.1 p.2).card

private def kqlLayerSumOn (k m : ℕ) (α : Type) [Fintype α] (z : ℂ) : ℂ :=
  ∑ P ∈ (kqlOrdersOn k α).filter (fun P => (canonicalLayerSet P 0).card = m),
    z ^ linkCountOn P

private theorem mem_kqlOrdersOn {k : ℕ} {α : Type} [Fintype α] {P : PartialOrder α} :
    P ∈ kqlOrdersOn k α ↔ IsCanonicalKQuasiLayerOn k P := by
  unfold kqlOrdersOn
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

private def GlueRel {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) (S : {x : α // x ∉ A} → Finset α) (x y : α) : Prop :=
  (∃ (hx : x ∉ A) (hy : y ∉ A), Q.lt ⟨x, hx⟩ ⟨y, hy⟩) ∨
  (x ∈ A ∧ ∃ (hy : y ∉ A), ∃ b ∈ canonicalLayerSet Q 0, x ∈ S b ∧ Q.le b ⟨y, hy⟩)

private theorem glueRel_irrefl {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) (S : {x : α // x ∉ A} → Finset α) (x : α) :
    ¬ GlueRel A Q S x x := by
  rintro (⟨hx, _, hlt⟩ | ⟨hx, hx', _⟩)
  · exact @lt_irrefl _ Q.toPreorder ⟨x, hx⟩ hlt
  · exact hx' hx

private theorem glueRel_trans {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) (S : {x : α // x ∉ A} → Finset α) {x y z : α}
    (hxy : GlueRel A Q S x y) (hyz : GlueRel A Q S y z) :
    GlueRel A Q S x z := by
  rcases hxy with ⟨hx, hy, hlt1⟩ | ⟨hx, hy, b, hb, hxb, hby⟩
  · rcases hyz with ⟨_, hz, hlt2⟩ | ⟨hyA, _⟩
    · exact Or.inl ⟨hx, hz, @lt_trans _ Q.toPreorder ⟨x, hx⟩ ⟨y, hy⟩ ⟨z, hz⟩ hlt1 hlt2⟩
    · exact absurd hyA hy
  · rcases hyz with ⟨_, hz, hlt2⟩ | ⟨hyA, _⟩
    · exact Or.inr ⟨hx, hz, b, hb, hxb,
        Q.le_trans b ⟨y, hy⟩ ⟨z, hz⟩ hby (@le_of_lt _ Q.toPreorder ⟨y, hy⟩ ⟨z, hz⟩ hlt2)⟩
    · exact absurd hyA hy

@[instance_reducible]
private def glueOrder {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) (S : {x : α // x ∉ A} → Finset α) : PartialOrder α where
  le x y := x = y ∨ GlueRel A Q S x y
  le_refl x := Or.inl rfl
  le_trans x y z := by
    rintro (rfl | h1) (rfl | h2)
    · exact Or.inl rfl
    · exact Or.inr h2
    · exact Or.inr h1
    · exact Or.inr (glueRel_trans A Q S h1 h2)
  le_antisymm x y := by
    rintro (rfl | h1) (h | h2)
    · rfl
    · rfl
    · exact h.symm
    · exact absurd (glueRel_trans A Q S h1 h2) (glueRel_irrefl A Q S x)

private theorem glueOrder_lt {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) (S : {x : α // x ∉ A} → Finset α) (x y : α) :
    (glueOrder A Q S).lt x y ↔ GlueRel A Q S x y := by
  constructor
  · rintro ⟨rfl | h, hnot⟩
    · exact absurd (Or.inl rfl) hnot
    · exact h
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (rfl | h')
    · exact glueRel_irrefl A Q S _ h
    · exact glueRel_irrefl A Q S _ (glueRel_trans A Q S h h')

private def glueChoices {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) : Finset ({x : α // x ∉ A} → Finset α) :=
  Fintype.piFinset fun b => if b ∈ canonicalLayerSet Q 0 then A.powerset.erase ∅ else {∅}

private theorem mem_glueChoices {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α}
    (hS : S ∈ glueChoices A Q) :
    (∀ b ∈ canonicalLayerSet Q 0, S b ⊆ A ∧ (S b).Nonempty) ∧
    (∀ b, b ∉ canonicalLayerSet Q 0 → S b = ∅) := by
  rw [glueChoices, Fintype.mem_piFinset] at hS
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have h := hS b
    rw [if_pos hb, Finset.mem_erase, Finset.mem_powerset] at h
    exact ⟨h.2, Finset.nonempty_iff_ne_empty.mpr h.1⟩
  · have h := hS b
    rw [if_neg hb, Finset.mem_singleton] at h
    exact h

private theorem glueOrder_remSet_succ {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α}
    (hS : S ∈ glueChoices A Q) :
    ∀ (j : ℕ) (x : α),
      x ∈ canonicalRemSet (glueOrder A Q S) (j + 1) ↔
        ∃ hx : x ∉ A, ⟨x, hx⟩ ∈ canonicalRemSet Q j := by
  intro j
  induction j with
  | zero =>
    intro x
    rw [mem_canonicalRemSet_succ]
    simp only [canonicalRemSet, Finset.mem_univ, true_and, glueOrder_lt]
    constructor
    · rintro ⟨y, ⟨_, hx, _⟩ | ⟨_, hx, _⟩⟩
      · exact ⟨hx, trivial⟩
      · exact ⟨hx, trivial⟩
    · rintro ⟨hx, _⟩
      obtain ⟨b, hb, hbx⟩ := exists_minimal_le Q ⟨x, hx⟩
      obtain ⟨hsub, a, ha⟩ := (mem_glueChoices hS).1 b hb
      exact ⟨a, Or.inr ⟨hsub ha, hx, b, hb, ha, hbx⟩⟩
  | succ j ih =>
    intro x
    rw [mem_canonicalRemSet_succ]
    constructor
    · rintro ⟨hx1, y, hy1, hlt⟩
      obtain ⟨hx, hxR⟩ := (ih x).mp hx1
      obtain ⟨hy, hyR⟩ := (ih y).mp hy1
      rw [glueOrder_lt] at hlt
      rcases hlt with ⟨_, _, hQlt⟩ | ⟨hyA, _⟩
      · exact ⟨hx, (mem_canonicalRemSet_succ Q j ⟨x, hx⟩).mpr ⟨hxR, ⟨y, hy⟩, hyR, hQlt⟩⟩
      · exact absurd hyA hy
    · rintro ⟨hx, hxR⟩
      obtain ⟨hxR', ⟨y, hy⟩, hyR, hQlt⟩ := (mem_canonicalRemSet_succ Q j ⟨x, hx⟩).mp hxR
      refine ⟨(ih x).mpr ⟨hx, hxR'⟩, y, (ih y).mpr ⟨hy, hyR⟩, ?_⟩
      rw [glueOrder_lt]
      exact Or.inl ⟨hy, hx, hQlt⟩

private theorem glueOrder_layerSet_zero {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α}
    (hS : S ∈ glueChoices A Q) :
    canonicalLayerSet (glueOrder A Q S) 0 = A := by
  ext x
  have h1 := glueOrder_remSet_succ hS 0 x
  rw [canonicalRemSet_succ_eq_sdiff] at h1
  simp only [canonicalRemSet, Finset.mem_sdiff, Finset.mem_univ, true_and] at h1
  constructor
  · intro hx
    by_contra hxA
    exact (h1.mpr ⟨hxA, trivial⟩) hx
  · intro hxA
    by_contra hxL
    obtain ⟨hxA', _⟩ := h1.mp hxL
    exact hxA' hxA

private theorem glueOrder_layerSet_succ {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α}
    (hS : S ∈ glueChoices A Q) (j : ℕ) (x : α) :
    x ∈ canonicalLayerSet (glueOrder A Q S) (j + 1) ↔
      ∃ hx : x ∉ A, ⟨x, hx⟩ ∈ canonicalLayerSet Q j := by
  rw [mem_canonicalLayerSet, glueOrder_remSet_succ hS j x]
  constructor
  · rintro ⟨⟨hx, hxR⟩, hmin⟩
    refine ⟨hx, (mem_canonicalLayerSet Q j ⟨x, hx⟩).mpr ⟨hxR, fun y hy hQlt => ?_⟩⟩
    have hy1 : y.val ∈ canonicalRemSet (glueOrder A Q S) (j + 1) :=
      (glueOrder_remSet_succ hS j y.val).mpr ⟨y.2, hy⟩
    exact hmin y.val hy1 ((glueOrder_lt A Q S y.val x).mpr (Or.inl ⟨y.2, hx, hQlt⟩))
  · rintro ⟨hx, hxL⟩
    obtain ⟨hxR, hmin⟩ := (mem_canonicalLayerSet Q j ⟨x, hx⟩).mp hxL
    refine ⟨⟨hx, hxR⟩, fun y hy hlt => ?_⟩
    obtain ⟨hyA, hyR⟩ := (glueOrder_remSet_succ hS j y).mp hy
    rw [glueOrder_lt] at hlt
    rcases hlt with ⟨_, _, hQlt⟩ | ⟨hyA', _⟩
    · exact hmin ⟨y, hyA⟩ hyR hQlt
    · exact hyA hyA'

private theorem glueOrder_isOrderLink_iff {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α} (x y : α) :
    IsOrderLink (glueOrder A Q S) x y ↔
      (∃ (hx : x ∉ A) (hy : y ∉ A), IsOrderLink Q ⟨x, hx⟩ ⟨y, hy⟩) ∨
      (x ∈ A ∧ ∃ (hy : y ∉ A), ⟨y, hy⟩ ∈ canonicalLayerSet Q 0 ∧ x ∈ S ⟨y, hy⟩) := by
  unfold IsOrderLink
  simp only [glueOrder_lt]
  constructor
  · rintro ⟨hxy, hno⟩
    rcases hxy with ⟨hx, hy, hQlt⟩ | ⟨hxA, hy, b, hb, hxb, hby⟩
    · left
      refine ⟨hx, hy, hQlt, fun z ⟨hxz, hzy⟩ => ?_⟩
      exact hno z.val ⟨Or.inl ⟨hx, z.2, hxz⟩, Or.inl ⟨z.2, hy, hzy⟩⟩
    · right
      have hbeq : b = ⟨y, hy⟩ := by
        by_contra hne
        have hblt : Q.lt b ⟨y, hy⟩ := (@lt_iff_le_and_ne _ Q b ⟨y, hy⟩).mpr ⟨hby, hne⟩
        have hxb' : GlueRel A Q S x b.val := Or.inr ⟨hxA, b.2, b, hb, hxb, Q.le_refl b⟩
        have hby' : GlueRel A Q S b.val y := Or.inl ⟨b.2, hy, hblt⟩
        exact hno b.val ⟨hxb', hby'⟩
      subst hbeq
      exact ⟨hxA, hy, hb, hxb⟩
  · rintro (⟨hx, hy, hQlt, hQno⟩ | ⟨hxA, hy, hy0, hxy⟩)
    · refine ⟨Or.inl ⟨hx, hy, hQlt⟩, fun z ⟨hxz, hzy⟩ => ?_⟩
      rcases hxz with ⟨_, hz, h1⟩ | ⟨hxA, _⟩
      · rcases hzy with ⟨_, _, h2⟩ | ⟨hzA, _⟩
        · exact hQno ⟨z, hz⟩ ⟨h1, h2⟩
        · exact hz hzA
      · exact hx hxA
    · refine ⟨Or.inr ⟨hxA, hy, ⟨y, hy⟩, hy0, hxy, Q.le_refl _⟩, fun z ⟨hxz, hzy⟩ => ?_⟩
      have hz : z ∉ A := by
        rcases hxz with ⟨_, hz, _⟩ | ⟨_, hz, _⟩ <;> exact hz
      rcases hzy with ⟨_, _, hQlt⟩ | ⟨hzA, _⟩
      · exact ((canonicalLayerSet_zero_iff Q ⟨y, hy⟩).mp hy0) ⟨z, hz⟩ hQlt
      · exact hz hzA

private theorem glueOrder_isCanonical {α : Type} [Fintype α] [DecidableEq α] {k : ℕ}
    {A : Finset α} {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α}
    (hQ : IsCanonicalKQuasiLayerOn k Q) (hS : S ∈ glueChoices A Q) :
    IsCanonicalKQuasiLayerOn (k + 1) (glueOrder A Q S) := by
  refine ⟨?_, ?_⟩
  · rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxA, hxR⟩ := (glueOrder_remSet_succ hS k x).mp hx
    rw [hQ.1] at hxR
    exact Finset.notMem_empty _ hxR
  · intro x y hlink j hx
    rw [glueOrder_isOrderLink_iff x y] at hlink
    rcases hlink with ⟨hxA, hyA, hQlink⟩ | ⟨hxA, hyA, hy0, _⟩
    · cases j with
      | zero =>
        rw [glueOrder_layerSet_zero hS] at hx
        exact absurd hx hxA
      | succ j' =>
        obtain ⟨_, hxL⟩ := (glueOrder_layerSet_succ hS j' x).mp hx
        exact (glueOrder_layerSet_succ hS (j' + 1) y).mpr ⟨hyA, hQ.2 _ _ hQlink j' hxL⟩
    · cases j with
      | zero =>
        exact (glueOrder_layerSet_succ hS 0 y).mpr ⟨hyA, hy0⟩
      | succ j' =>
        obtain ⟨hxA', _⟩ := (glueOrder_layerSet_succ hS j' x).mp hx
        exact absurd hxA hxA'

private theorem glueOrder_linkCount {α : Type} [Fintype α] [DecidableEq α] {A : Finset α}
    {Q : PartialOrder {x : α // x ∉ A}} {S : {x : α // x ∉ A} → Finset α}
    (hS : S ∈ glueChoices A Q) :
    linkCountOn (glueOrder A Q S) =
      linkCountOn Q + ∑ b ∈ canonicalLayerSet Q 0, (S b).card := by
  classical
  unfold linkCountOn
  let E := Finset.univ.filter fun p : α × α => IsOrderLink (glueOrder A Q S) p.1 p.2
  let E₁ := E.filter fun p => p.1 ∉ A
  let E₂ := E.filter fun p => p.1 ∈ A
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : E₁ ∪ E₂ = E := by
    ext p
    simp only [E₁, E₂, Finset.mem_union, Finset.mem_filter]
    tauto
  have hcardE : E.card = E₁.card + E₂.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hE1 : E₁.card =
      (Finset.univ.filter fun q : {x : α // x ∉ A} × {x : α // x ∉ A} =>
        IsOrderLink Q q.1 q.2).card := by
    symm
    refine Finset.card_bij (fun q _ => (q.1.val, q.2.val)) ?_ ?_ ?_
    · intro q hq
      have hQl : IsOrderLink Q q.1 q.2 := (Finset.mem_filter.mp hq).2
      simp only [E₁, E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(glueOrder_isOrderLink_iff q.1.val q.2.val).mpr (Or.inl ⟨q.1.2, q.2.2, hQl⟩), q.1.2⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
    · intro p hp
      simp only [E₁, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases (glueOrder_isOrderLink_iff p.1 p.2).mp hp.1 with ⟨hx, hy, hQl⟩ | ⟨hxA, _⟩
      · refine ⟨(⟨p.1, hx⟩, ⟨p.2, hy⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQl⟩, rfl⟩
      · exact absurd hxA hp.2
  have hE2 : E₂.card = ∑ b ∈ canonicalLayerSet Q 0, (S b).card := by
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij (fun q _ => (q.2, q.1.val)) ?_ ?_ ?_
    · intro q hq
      obtain ⟨hb, ha⟩ := Finset.mem_sigma.mp hq
      have haA : q.2 ∈ A := ((mem_glueChoices hS).1 q.1 hb).1 ha
      simp only [E₂, E, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(glueOrder_isOrderLink_iff q.2 q.1.val).mpr (Or.inr ⟨haA, q.1.2, hb, ha⟩), haA⟩
    · intro q₁ _ q₂ _ h
      have h1 : q₁.1 = q₂.1 := Subtype.ext (congrArg Prod.snd h)
      have h2 : q₁.2 = q₂.2 := congrArg Prod.fst h
      cases q₁; cases q₂
      dsimp only at h1 h2
      subst h1 h2
      rfl
    · intro p hp
      simp only [E₂, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rcases (glueOrder_isOrderLink_iff p.1 p.2).mp hp.1 with ⟨hx, _⟩ | ⟨_, hy, hy0, hxy⟩
      · exact absurd hp.2 hx
      · refine ⟨⟨⟨p.2, hy⟩, p.1⟩, Finset.mem_sigma.mpr ⟨hy0, hxy⟩, rfl⟩
  change E.card = _
  rw [hcardE, hE1, hE2]

private theorem sum_powerset_pow_card {α : Type} [DecidableEq α] (D : Finset α) (z : ℂ) :
    ∑ S ∈ D.powerset, z ^ S.card = (1 + z) ^ D.card := by
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    have hdisj : Disjoint D.powerset (D.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (D.powerset : Set (Finset α)) := by
      intro S₁ hS₁ S₂ hS₂ heq
      have h1 : a ∉ S₁ := fun h => ha (Finset.mem_powerset.mp hS₁ h)
      have h2 : a ∉ S₂ := fun h => ha (Finset.mem_powerset.mp hS₂ h)
      ext x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
      · have hm : x ∈ insert a S₁ ↔ x ∈ insert a S₂ := by rw [heq]
        simpa [Finset.mem_insert, hx] using hm
    rw [Finset.powerset_insert, Finset.sum_union hdisj, Finset.sum_image hinj,
      Finset.card_insert_of_notMem ha, pow_succ]
    have hterm : ∑ S ∈ D.powerset, z ^ (insert a S).card = z * ∑ S ∈ D.powerset, z ^ S.card := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS => ?_
      have hnot : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hnot, pow_succ']
    rw [hterm, ih]
    ring

private theorem sum_powerset_erase_empty_pow_card {α : Type} [DecidableEq α]
    (D : Finset α) (z : ℂ) :
    ∑ S ∈ D.powerset.erase ∅, z ^ S.card = (1 + z) ^ D.card - 1 := by
  have h := Finset.add_sum_erase D.powerset (fun S => z ^ S.card) (Finset.empty_mem_powerset D)
  rw [sum_powerset_pow_card, Finset.card_empty, pow_zero] at h
  exact eq_sub_of_add_eq' h

private theorem sum_glueChoices_weight {α : Type} [Fintype α] [DecidableEq α] (A : Finset α)
    (Q : PartialOrder {x : α // x ∉ A}) (z : ℂ) :
    ∑ S ∈ glueChoices A Q, z ^ (∑ b ∈ canonicalLayerSet Q 0, (S b).card) =
      ((1 + z) ^ A.card - 1) ^ (canonicalLayerSet Q 0).card := by
  have hprod : ∀ S : {x : α // x ∉ A} → Finset α,
      z ^ (∑ b ∈ canonicalLayerSet Q 0, (S b).card) =
        ∏ b : {x : α // x ∉ A}, if b ∈ canonicalLayerSet Q 0 then z ^ (S b).card else 1 := by
    intro S
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_ite_mem, Finset.univ_inter]
  simp_rw [hprod]
  unfold glueChoices
  rw [← Finset.prod_univ_sum
    (t := fun b => if b ∈ canonicalLayerSet Q 0 then A.powerset.erase ∅ else {∅})
    (f := fun b T => if b ∈ canonicalLayerSet Q 0 then z ^ T.card else 1)]
  have hfactor : ∀ b : {x : α // x ∉ A},
      (∑ T ∈ (if b ∈ canonicalLayerSet Q 0 then A.powerset.erase ∅ else {∅}),
        if b ∈ canonicalLayerSet Q 0 then z ^ T.card else 1) =
      if b ∈ canonicalLayerSet Q 0 then (1 + z) ^ A.card - 1 else 1 := by
    intro b
    by_cases hb : b ∈ canonicalLayerSet Q 0
    · simp only [hb, ↓reduceIte]
      exact sum_powerset_erase_empty_pow_card A z
    · simp only [hb, ↓reduceIte, Finset.sum_singleton]
  rw [Finset.prod_congr rfl fun b _ => hfactor b, Finset.prod_ite_mem, Finset.univ_inter,
    Finset.prod_const]

@[instance_reducible]
private def restrictOrder {α : Type} (P : PartialOrder α) (A : Finset α) :
    PartialOrder {x : α // x ∉ A} where
  le x y := P.le x.val y.val
  lt x y := P.lt x.val y.val
  le_refl x := P.le_refl x.val
  le_trans x y z h1 h2 := P.le_trans x.val y.val z.val h1 h2
  le_antisymm x y h1 h2 := Subtype.ext (P.le_antisymm x.val y.val h1 h2)
  lt_iff_le_not_ge x y := P.lt_iff_le_not_ge x.val y.val

private theorem peel_remSet_succ {α : Type} [Fintype α] [DecidableEq α] (P : PartialOrder α)
    {A : Finset α} (hPA : canonicalLayerSet P 0 = A) :
    ∀ (j : ℕ) (x : {x : α // x ∉ A}),
      x ∈ canonicalRemSet (restrictOrder P A) j ↔ x.val ∈ canonicalRemSet P (j + 1) := by
  subst hPA
  intro j
  induction j with
  | zero =>
    intro x
    rw [mem_canonicalRemSet_succ]
    simp only [canonicalRemSet, Finset.mem_univ, true_and, true_iff]
    by_contra hnone
    push Not at hnone
    exact x.2 ((canonicalLayerSet_zero_iff P x.val).mpr hnone)
  | succ j ih =>
    intro x
    rw [mem_canonicalRemSet_succ (restrictOrder P (canonicalLayerSet P 0)) j x,
      mem_canonicalRemSet_succ P (j + 1) x.val, ih x]
    refine and_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨y, hy, hlt⟩
      exact ⟨y.val, (ih y).mp hy, hlt⟩
    · rintro ⟨y, hy, hlt⟩
      have hyA : y ∉ canonicalLayerSet P 0 := by
        have hy1 : y ∈ canonicalRemSet P 1 :=
          canonicalRemSet_antitone P (Nat.succ_le_succ (Nat.zero_le j)) hy
        obtain ⟨_, w, _, hwy⟩ := (mem_canonicalRemSet_succ P 0 y).mp hy1
        intro hy0
        exact ((canonicalLayerSet_zero_iff P y).mp hy0) w hwy
      exact ⟨⟨y, hyA⟩, (ih ⟨y, hyA⟩).mpr hy, hlt⟩

private theorem peel_layerSet_succ {α : Type} [Fintype α] [DecidableEq α] (P : PartialOrder α)
    {A : Finset α} (hPA : canonicalLayerSet P 0 = A) :
    ∀ (j : ℕ) (x : {x : α // x ∉ A}),
      x ∈ canonicalLayerSet (restrictOrder P A) j ↔ x.val ∈ canonicalLayerSet P (j + 1) := by
  intro j x
  have hrem := peel_remSet_succ P hPA j
  rw [mem_canonicalLayerSet (restrictOrder P A) j x, mem_canonicalLayerSet P (j + 1) x.val, hrem x]
  refine and_congr Iff.rfl ⟨?_, ?_⟩
  · intro h y hy hlt
    have hyA : y ∉ A := by
      rw [← hPA]
      have hy1 : y ∈ canonicalRemSet P 1 :=
        canonicalRemSet_antitone P (Nat.succ_le_succ (Nat.zero_le j)) hy
      obtain ⟨_, w, _, hwy⟩ := (mem_canonicalRemSet_succ P 0 y).mp hy1
      intro hy0
      exact ((canonicalLayerSet_zero_iff P y).mp hy0) w hwy
    exact h ⟨y, hyA⟩ ((hrem ⟨y, hyA⟩).mpr hy) hlt
  · intro h y hy hlt
    exact h y.val ((hrem y).mp hy) hlt

private theorem kqlLayerSumOn_eq (k : ℕ) :
    ∀ {α : Type} [Fintype α] (m : ℕ) (z : ℂ),
      kqlLayerSumOn k m α z = canonicalKQLLinkLayerWeight k (Fintype.card α) m z := by
  induction k with
  | zero =>
    intro α _ m z
    classical
    unfold kqlLayerSumOn canonicalKQLLinkLayerWeight
    by_cases h0 : Fintype.card α = 0
    · haveI : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
      by_cases hm : m = 0
      · subst hm
        rw [if_pos ⟨h0, rfl⟩]
        let P₀ : PartialOrder α :=
          { le := fun x _ => IsEmpty.elim this x
            lt := fun x _ => IsEmpty.elim this x
            le_refl := fun x => IsEmpty.elim this x
            le_trans := fun x _ _ => IsEmpty.elim this x
            le_antisymm := fun x _ => IsEmpty.elim this x
            lt_iff_le_not_ge := fun x _ => IsEmpty.elim this x }
        have hset : (kqlOrdersOn 0 α).filter (fun P => (canonicalLayerSet P 0).card = 0) = {P₀} := by
          ext P
          simp only [Finset.mem_filter, mem_kqlOrdersOn, Finset.mem_singleton]
          constructor
          · intro _
            exact PartialOrder.ext fun x => IsEmpty.elim this x
          · rintro rfl
            refine ⟨⟨Finset.eq_empty_of_isEmpty _, fun x => IsEmpty.elim this x⟩, ?_⟩
            rw [Finset.eq_empty_of_isEmpty (canonicalLayerSet P₀ 0), Finset.card_empty]
        have hlink0 : linkCountOn P₀ = 0 := by
          unfold linkCountOn
          rw [Finset.eq_empty_of_isEmpty
            (Finset.univ.filter fun p : α × α => IsOrderLink P₀ p.1 p.2), Finset.card_empty]
        rw [hset, Finset.sum_singleton, hlink0, pow_zero]
      · rw [if_neg (fun h => hm h.2)]
        have hemp : (kqlOrdersOn 0 α).filter (fun P => (canonicalLayerSet P 0).card = m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro P hP
          have hc := (Finset.mem_filter.mp hP).2
          rw [Finset.eq_empty_of_isEmpty (canonicalLayerSet P 0), Finset.card_empty] at hc
          exact hm hc.symm
        rw [hemp, Finset.sum_empty]
    · rw [if_neg (fun h => h0 h.1)]
      have hemp : kqlOrdersOn 0 α = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have hU : (Finset.univ : Finset α) = ∅ := (mem_kqlOrdersOn.mp hP).1
        have hc : Fintype.card α = 0 := by rw [← Finset.card_univ, hU, Finset.card_empty]
        exact h0 hc
      rw [hemp, Finset.filter_empty, Finset.sum_empty]
  | succ k ih =>
    intro α _ m z
    classical
    unfold kqlLayerSumOn canonicalKQLLinkLayerWeight
    by_cases hm : m ≤ Fintype.card α
    · rw [if_pos hm]
      let T := (kqlOrdersOn (k + 1) α).filter (fun P => (canonicalLayerSet P 0).card = m)
      have hmaps : ∀ P ∈ T,
          canonicalLayerSet P 0 ∈ Finset.powersetCard m (Finset.univ : Finset α) := by
        intro P hP
        exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hP).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber : ∀ A ∈ Finset.powersetCard m (Finset.univ : Finset α),
          (∑ P ∈ T.filter (fun P => canonicalLayerSet P 0 = A), z ^ linkCountOn P) =
            ∑ r ∈ Finset.range (Fintype.card α - m + 1),
              ((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight k (Fintype.card α - m) r z := by
        intro A hA
        have hAm : A.card = m := (Finset.mem_powersetCard.mp hA).2
        let β := {x : α // x ∉ A}
        have hcardβ : Fintype.card β = Fintype.card α - m := by
          have hc : Fintype.card β = (Aᶜ : Finset α).card := by
            rw [Fintype.card_subtype]
            congr 1
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
          rw [hc, Finset.card_compl, hAm]
        let codes : Finset (Σ _ : PartialOrder β, β → Finset α) :=
          (kqlOrdersOn k β).sigma fun Q => glueChoices A Q
        have hbij :
            (∑ P ∈ T.filter (fun P => canonicalLayerSet P 0 = A), z ^ linkCountOn P) =
            ∑ c ∈ codes, z ^ (linkCountOn c.1 + ∑ b ∈ canonicalLayerSet c.1 0, (c.2 b).card) := by
          symm
          refine Finset.sum_bij (fun c _ => glueOrder A c.1 c.2) ?_ ?_ ?_ ?_
          · intro c hc
            obtain ⟨hQ, hS⟩ := Finset.mem_sigma.mp hc
            have hQL0 : canonicalLayerSet (glueOrder A c.1 c.2) 0 = A :=
              glueOrder_layerSet_zero hS
            simp only [T, Finset.mem_filter, mem_kqlOrdersOn]
            exact ⟨⟨glueOrder_isCanonical (mem_kqlOrdersOn.mp hQ) hS, by rw [hQL0, hAm]⟩, hQL0⟩
          · intro c₁ hc₁ c₂ hc₂ heq
            rcases c₁ with ⟨Q₁, S₁⟩
            rcases c₂ with ⟨Q₂, S₂⟩
            obtain ⟨_, hS₁⟩ := Finset.mem_sigma.mp hc₁
            obtain ⟨_, hS₂⟩ := Finset.mem_sigma.mp hc₂
            dsimp only at hS₁ hS₂ heq
            have hQeq : Q₁ = Q₂ := by
              refine PartialOrder.ext_lt fun u v => ?_
              have h1 : (glueOrder A Q₁ S₁).lt u.val v.val ↔ Q₁.lt u v := by
                rw [glueOrder_lt]
                constructor
                · rintro (⟨_, _, hlt⟩ | ⟨huA, _⟩)
                  · exact hlt
                  · exact absurd huA u.2
                · exact fun h => Or.inl ⟨u.2, v.2, h⟩
              have h2 : (glueOrder A Q₂ S₂).lt u.val v.val ↔ Q₂.lt u v := by
                rw [glueOrder_lt]
                constructor
                · rintro (⟨_, _, hlt⟩ | ⟨huA, _⟩)
                  · exact hlt
                  · exact absurd huA u.2
                · exact fun h => Or.inl ⟨u.2, v.2, h⟩
              rw [← h1, heq, h2]
            subst hQeq
            have hSeq : S₁ = S₂ := by
              funext b
              by_cases hb : b ∈ canonicalLayerSet Q₁ 0
              · ext a
                have h1 : (glueOrder A Q₁ S₁).lt a b.val ↔ a ∈ S₁ b := by
                  rw [glueOrder_lt]
                  constructor
                  · rintro (⟨ha, _, hlt⟩ | ⟨_, _, b', _, hab', hb'b⟩)
                    · exact absurd hlt ((canonicalLayerSet_zero_iff Q₁ b).mp hb ⟨a, ha⟩)
                    · have heq' : b' = b := by
                        by_contra hne
                        exact ((canonicalLayerSet_zero_iff Q₁ b).mp hb b')
                          ((@lt_iff_le_and_ne _ Q₁ b' b).mpr ⟨hb'b, hne⟩)
                      rwa [← heq']
                  · intro ha
                    exact Or.inr ⟨((mem_glueChoices hS₁).1 b hb).1 ha, b.2, b, hb, ha, Q₁.le_refl b⟩
                have h2 : (glueOrder A Q₁ S₂).lt a b.val ↔ a ∈ S₂ b := by
                  rw [glueOrder_lt]
                  constructor
                  · rintro (⟨ha, _, hlt⟩ | ⟨_, _, b', _, hab', hb'b⟩)
                    · exact absurd hlt ((canonicalLayerSet_zero_iff Q₁ b).mp hb ⟨a, ha⟩)
                    · have heq' : b' = b := by
                        by_contra hne
                        exact ((canonicalLayerSet_zero_iff Q₁ b).mp hb b')
                          ((@lt_iff_le_and_ne _ Q₁ b' b).mpr ⟨hb'b, hne⟩)
                      rwa [← heq']
                  · intro ha
                    exact Or.inr ⟨((mem_glueChoices hS₂).1 b hb).1 ha, b.2, b, hb, ha, Q₁.le_refl b⟩
                rw [← h1, heq, h2]
              · rw [(mem_glueChoices hS₁).2 b hb, (mem_glueChoices hS₂).2 b hb]
            subst hSeq
            rfl
          · intro P hP
            simp only [T, Finset.mem_filter, mem_kqlOrdersOn] at hP
            obtain ⟨⟨hPcan, _⟩, hPA⟩ := hP
            let Q : PartialOrder β := restrictOrder P A
            have hQrem := peel_remSet_succ P hPA
            have hQlay := peel_layerSet_succ P hPA
            have hQcan : IsCanonicalKQuasiLayerOn k Q := by
              refine ⟨?_, ?_⟩
              · rw [Finset.eq_empty_iff_forall_notMem]
                intro u hu
                have huP := (hQrem k u).mp hu
                rw [hPcan.1] at huP
                exact Finset.notMem_empty _ huP
              · intro u v hQlink j hu
                have hPlink : IsOrderLink P u.val v.val := by
                  refine ⟨hQlink.1, fun w ⟨huw, hwv⟩ => ?_⟩
                  have hwA : w ∉ A := by
                    intro hwA
                    rw [← hPA] at hwA
                    exact ((canonicalLayerSet_zero_iff P w).mp hwA) u.val huw
                  exact hQlink.2 ⟨w, hwA⟩ ⟨huw, hwv⟩
                exact (hQlay (j + 1) v).mpr (hPcan.2 u.val v.val hPlink (j + 1) ((hQlay j u).mp hu))
            let S : β → Finset α :=
              fun b => if b ∈ canonicalLayerSet Q 0 then A.filter (fun a => P.lt a b.val) else ∅
            have hS : S ∈ glueChoices A Q := by
              rw [glueChoices, Fintype.mem_piFinset]
              intro b
              by_cases hb : b ∈ canonicalLayerSet Q 0
              · rw [if_pos hb, Finset.mem_erase, Finset.mem_powerset]
                refine ⟨?_, fun a ha => ?_⟩
                · have hb1 : b.val ∈ canonicalLayerSet P 1 := (hQlay 0 b).mp hb
                  obtain ⟨⟨a, hab⟩, hmin⟩ := (canonicalLayerSet_one_iff P b.val).mp hb1
                  have haA : a ∈ A := by
                    rw [← hPA]
                    exact (canonicalLayerSet_zero_iff P a).mpr (hmin a hab)
                  exact Finset.nonempty_iff_ne_empty.mp
                    ⟨a, by simp only [S, hb, ↓reduceIte, Finset.mem_filter]; exact ⟨haA, hab⟩⟩
                · have ha' : a ∈ A ∧ P.lt a b.val := by
                    simpa only [S, hb, ↓reduceIte, Finset.mem_filter] using ha
                  exact ha'.1
              · rw [if_neg hb, Finset.mem_singleton]
                simp only [S, hb, ↓reduceIte]
            refine ⟨⟨Q, S⟩, Finset.mem_sigma.mpr ⟨mem_kqlOrdersOn.mpr hQcan, hS⟩, ?_⟩
            refine PartialOrder.ext_lt fun x y => ?_
            rw [glueOrder_lt]
            constructor
            · rintro (⟨hx, hy, hlt⟩ | ⟨hxA, hy, b, hb, hxb, hby⟩)
              · exact hlt
              · have hxb' : x ∈ A ∧ P.lt x b.val := by
                  simpa only [S, hb, ↓reduceIte, Finset.mem_filter] using hxb
                exact @lt_of_lt_of_le _ P.toPreorder x b.val y hxb'.2 hby
            · intro hxy
              by_cases hx : x ∈ A
              · have hy : y ∉ A := by
                  intro hyA
                  rw [← hPA] at hyA
                  exact ((canonicalLayerSet_zero_iff P y).mp hyA) x hxy
                obtain ⟨b, hlink, hby⟩ := exists_link_le_of_lt P hxy
                have hb1 : b ∈ canonicalLayerSet P 1 :=
                  hPcan.2 x b hlink 0 (hPA.symm ▸ hx)
                have hbA : b ∉ A := by
                  intro hbA
                  rw [← hPA] at hbA
                  exact ((canonicalLayerSet_zero_iff P b).mp hbA) x hlink.1
                have hbQ : (⟨b, hbA⟩ : β) ∈ canonicalLayerSet Q 0 := (hQlay 0 ⟨b, hbA⟩).mpr hb1
                refine Or.inr ⟨hx, hy, ⟨b, hbA⟩, hbQ, ?_, hby⟩
                simp only [S, hbQ, ↓reduceIte, Finset.mem_filter]
                exact ⟨hx, hlink.1⟩
              · have hy : y ∉ A := by
                  intro hyA
                  rw [← hPA] at hyA
                  exact ((canonicalLayerSet_zero_iff P y).mp hyA) x hxy
                exact Or.inl ⟨hx, hy, hxy⟩
          · intro c hc
            exact (congrArg (z ^ ·) (glueOrder_linkCount (Finset.mem_sigma.mp hc).2)).symm
        rw [hbij, Finset.sum_sigma]
        have hinner :
            (∑ Q ∈ kqlOrdersOn k β, ∑ S ∈ glueChoices A Q,
              z ^ (linkCountOn Q + ∑ b ∈ canonicalLayerSet Q 0, (S b).card)) =
            ∑ Q ∈ kqlOrdersOn k β,
              ((1 + z) ^ m - 1) ^ (canonicalLayerSet Q 0).card * z ^ linkCountOn Q := by
          refine Finset.sum_congr rfl fun Q _ => ?_
          simp_rw [pow_add]
          rw [← Finset.mul_sum, sum_glueChoices_weight A Q z, hAm, mul_comm]
        rw [hinner]
        have hmaps2 : ∀ Q ∈ kqlOrdersOn k β,
            (canonicalLayerSet Q 0).card ∈ Finset.range (Fintype.card α - m + 1) := by
          intro Q _
          refine Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
          rw [← hcardβ]
          exact Finset.card_le_univ _
        rw [← Finset.sum_fiberwise_of_maps_to hmaps2]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hconst :
            (∑ Q ∈ (kqlOrdersOn k β).filter (fun Q => (canonicalLayerSet Q 0).card = r),
              ((1 + z) ^ m - 1) ^ (canonicalLayerSet Q 0).card * z ^ linkCountOn Q) =
            ((1 + z) ^ m - 1) ^ r * kqlLayerSumOn k r β z := by
          unfold kqlLayerSumOn
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun Q hQ => ?_
          rw [(Finset.mem_filter.mp hQ).2]
        rw [hconst, ih r z, hcardβ]
      rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, nsmul_eq_mul]
    · rw [if_neg hm]
      have hemp :
          (kqlOrdersOn (k + 1) α).filter (fun P => (canonicalLayerSet P 0).card = m) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have hc := (Finset.mem_filter.mp hP).2
        have hle : (canonicalLayerSet P 0).card ≤ Fintype.card α := Finset.card_le_univ _
        omega
      rw [hemp, Finset.sum_empty]

theorem canonicalKQLLinkSum_eq_closedForm (k n : ℕ) (z : ℂ) :
    canonicalKQLLinkSum k n z = canonicalKQLLinkClosedForm k n z := by
  classical
  unfold canonicalKQLLinkSum canonicalKQLLinkClosedForm
  have heq : canonicalKQuasiLayerOrders k n = kqlOrdersOn k (Fin n) := rfl
  have hmaps : ∀ P ∈ canonicalKQuasiLayerOrders k n,
      (canonicalLayerSet P 0).card ∈ Finset.range (n + 1) := by
    intro P _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by
      simpa [Fintype.card_fin] using Finset.card_le_univ (canonicalLayerSet P 0)))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hterm := kqlLayerSumOn_eq k (α := Fin n) m z
  rw [Fintype.card_fin] at hterm
  exact hterm

private theorem canonicalKQLLinkLayerWeight_one (n m : ℕ) (z : ℂ) :
    canonicalKQLLinkLayerWeight 1 n m z = if m = n then 1 else 0 := by
  unfold canonicalKQLLinkLayerWeight
  by_cases hmn : m = n
  · subst hmn
    simp [canonicalKQLLinkLayerWeight]
  · rw [if_neg hmn]
    by_cases hle : m ≤ n
    · rw [if_pos hle]
      have hsum : (∑ r ∈ Finset.range (n - m + 1),
          ((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight 0 (n - m) r z) = 0 := by
        refine Finset.sum_eq_zero fun r _ => ?_
        unfold canonicalKQLLinkLayerWeight
        have hne : n - m ≠ 0 := by omega
        rw [if_neg (fun h => hne h.1), mul_zero]
      rw [hsum, mul_zero]
    · rw [if_neg hle]

theorem canonicalKQLLinkClosedForm_one (n : ℕ) (z : ℂ) :
    canonicalKQLLinkClosedForm 1 n z = 1 := by
  unfold canonicalKQLLinkClosedForm
  simp_rw [canonicalKQLLinkLayerWeight_one]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) n (fun _ => (1 : ℂ)),
    if_pos (Finset.mem_range.mpr (Nat.lt_succ_self n))]

private theorem canonicalKQLLinkLayerWeight_two_of_le {n m : ℕ} (hle : m ≤ n) (z : ℂ) :
    canonicalKQLLinkLayerWeight 2 n m z =
      (Nat.choose n m : ℂ) * ((1 + z) ^ m - 1) ^ (n - m) := by
  unfold canonicalKQLLinkLayerWeight
  rw [if_pos hle]
  congr 1
  simp_rw [canonicalKQLLinkLayerWeight_one]
  rw [Finset.sum_eq_single (n - m)]
  · simp
  · intro r _ hr
    rw [if_neg hr, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self (n - m))) hnot

theorem canonicalKQLLinkClosedForm_three (n : ℕ) (z : ℂ) :
    canonicalKQLLinkClosedForm 3 n z = canonicalThreeQLLinkClosedForm n z := by
  unfold canonicalKQLLinkClosedForm canonicalThreeQLLinkClosedForm
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  unfold canonicalKQLLinkLayerWeight
  rw [if_pos hmn]
  congr 1
  refine Finset.sum_congr rfl fun r hr => ?_
  have hrle : r ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [canonicalKQLLinkLayerWeight_two_of_le hrle z]
  ring

private theorem norm_one_add_pow_sub_one_le_two {z : ℂ} (hz : ‖1 + z‖ ≤ 1) (m : ℕ) :
    ‖(1 + z) ^ m - 1‖ ≤ 2 := by
  calc
    ‖(1 + z) ^ m - 1‖ ≤ ‖(1 + z) ^ m‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = ‖1 + z‖ ^ m + 1 := by rw [norm_pow, norm_one]
    _ ≤ 1 + 1 := by linarith [pow_le_one₀ (norm_nonneg (1 + z)) hz (n := m)]
    _ = 2 := by norm_num

private theorem sum_two_pow_mul_norm_layerWeight_le (k : ℕ) :
    ∀ (n : ℕ) {z : ℂ}, ‖1 + z‖ ≤ 1 →
      ∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ m * ‖canonicalKQLLinkLayerWeight k n m z‖ ≤
        (2 * (k : ℝ)) ^ n := by
  induction k with
  | zero =>
    intro n z _
    cases n with
    | zero =>
      simp [canonicalKQLLinkLayerWeight]
    | succ n' =>
      have hzero : ∀ m ∈ Finset.range (n' + 1 + 1),
          (2 : ℝ) ^ m * ‖canonicalKQLLinkLayerWeight 0 (n' + 1) m z‖ = 0 := by
        intro m _
        simp [canonicalKQLLinkLayerWeight]
      rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
      simp
  | succ k ih =>
    intro n z hz
    have hstep : ∀ m ∈ Finset.range (n + 1),
        (2 : ℝ) ^ m * ‖canonicalKQLLinkLayerWeight (k + 1) n m z‖ ≤
          (2 : ℝ) ^ m * ((2 * (k : ℝ)) ^ (n - m) * (Nat.choose n m : ℝ)) := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hW : ‖canonicalKQLLinkLayerWeight (k + 1) n m z‖ ≤
          (Nat.choose n m : ℝ) * (2 * (k : ℝ)) ^ (n - m) := by
        unfold canonicalKQLLinkLayerWeight
        rw [if_pos hmn, norm_mul, Complex.norm_natCast]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc
          ‖∑ r ∈ Finset.range (n - m + 1),
              ((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight k (n - m) r z‖
            ≤ ∑ r ∈ Finset.range (n - m + 1),
                ‖((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight k (n - m) r z‖ :=
              norm_sum_le _ _
          _ ≤ ∑ r ∈ Finset.range (n - m + 1),
                (2 : ℝ) ^ r * ‖canonicalKQLLinkLayerWeight k (n - m) r z‖ := by
              refine Finset.sum_le_sum fun r _ => ?_
              rw [norm_mul, norm_pow]
              exact mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (norm_nonneg _) (norm_one_add_pow_sub_one_le_two hz m) r)
                (norm_nonneg _)
          _ ≤ (2 * (k : ℝ)) ^ (n - m) := ih (n - m) hz
      calc
        (2 : ℝ) ^ m * ‖canonicalKQLLinkLayerWeight (k + 1) n m z‖
          ≤ (2 : ℝ) ^ m * ((Nat.choose n m : ℝ) * (2 * (k : ℝ)) ^ (n - m)) :=
            mul_le_mul_of_nonneg_left hW (by positivity)
        _ = (2 : ℝ) ^ m * ((2 * (k : ℝ)) ^ (n - m) * (Nat.choose n m : ℝ)) := by ring
    calc
      ∑ m ∈ Finset.range (n + 1), (2 : ℝ) ^ m * ‖canonicalKQLLinkLayerWeight (k + 1) n m z‖
        ≤ ∑ m ∈ Finset.range (n + 1),
            (2 : ℝ) ^ m * ((2 * (k : ℝ)) ^ (n - m) * (Nat.choose n m : ℝ)) :=
          Finset.sum_le_sum hstep
      _ = (2 + 2 * (k : ℝ)) ^ n := by
          rw [add_pow]
          refine Finset.sum_congr rfl fun m _ => ?_
          ring
      _ = (2 * ((k + 1 : ℕ) : ℝ)) ^ n := by
          push_cast
          ring

theorem norm_canonicalKQLLinkSum_le_pow (k n : ℕ) (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖1 + z‖ ≤ 1) :
    ‖canonicalKQLLinkSum k n z‖ ≤ (2 * (k : ℝ) - 1) ^ n := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [canonicalKQLLinkSum_eq_closedForm]
  unfold canonicalKQLLinkClosedForm
  have hstep : ∀ m ∈ Finset.range (n + 1),
      ‖canonicalKQLLinkLayerWeight (k' + 1) n m z‖ ≤
        (1 : ℝ) ^ m * ((2 * (k' : ℝ)) ^ (n - m) * (Nat.choose n m : ℝ)) := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    unfold canonicalKQLLinkLayerWeight
    rw [if_pos hmn, norm_mul, Complex.norm_natCast, one_pow, one_mul, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    calc
      ‖∑ r ∈ Finset.range (n - m + 1),
          ((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight k' (n - m) r z‖
        ≤ ∑ r ∈ Finset.range (n - m + 1),
            ‖((1 + z) ^ m - 1) ^ r * canonicalKQLLinkLayerWeight k' (n - m) r z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ r ∈ Finset.range (n - m + 1),
            (2 : ℝ) ^ r * ‖canonicalKQLLinkLayerWeight k' (n - m) r z‖ := by
          refine Finset.sum_le_sum fun r _ => ?_
          rw [norm_mul, norm_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (norm_nonneg _) (norm_one_add_pow_sub_one_le_two hz m) r)
            (norm_nonneg _)
      _ ≤ (2 * (k' : ℝ)) ^ (n - m) := sum_two_pow_mul_norm_layerWeight_le k' (n - m) hz
  calc
    ‖∑ m ∈ Finset.range (n + 1), canonicalKQLLinkLayerWeight (k' + 1) n m z‖
      ≤ ∑ m ∈ Finset.range (n + 1), ‖canonicalKQLLinkLayerWeight (k' + 1) n m z‖ :=
        norm_sum_le _ _
    _ ≤ ∑ m ∈ Finset.range (n + 1),
          (1 : ℝ) ^ m * ((2 * (k' : ℝ)) ^ (n - m) * (Nat.choose n m : ℝ)) :=
        Finset.sum_le_sum hstep
    _ = (1 + 2 * (k' : ℝ)) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    _ = (2 * ((k' + 1 : ℕ) : ℝ) - 1) ^ n := by
        push_cast
        ring

theorem canonicalKQLLinkActionSum4D_eq (k n : ℕ) (β : ℝ) :
    canonicalKQLLinkActionSum4D k n β =
      Complex.exp (Complex.I * (β : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ)) *
        canonicalKQLLinkSum k n
          (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4)) := by
  unfold canonicalKQLLinkActionSum4D canonicalKQLLinkSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  unfold linkAction4D TwoLayerOscillatingSum.phaseWeight
  rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem norm_canonicalKQLLinkActionSum4D_eq (k n : ℕ) (β : ℝ) :
    ‖canonicalKQLLinkActionSum4D k n β‖ =
      ‖canonicalKQLLinkSum k n
        (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4))‖ := by
  rw [canonicalKQLLinkActionSum4D_eq, norm_mul]
  have hunit : ‖Complex.exp
      (Complex.I * (β : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ))‖ = 1 := by
    have heq : Complex.I * (β : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ) =
        ((β * TwoLayerSuppression.bdCoeff4 * (n : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul]

theorem norm_canonicalKQLLinkSum_4d_le (k n : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    ‖canonicalKQLLinkSum k n
      (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4))‖ ≤
      (2 * (k : ℝ) - 1) ^ n :=
  norm_canonicalKQLLinkSum_le_pow k n hk
    ((TwoLayerOscillatingSum.norm_one_add_phaseWeight_le_one_iff
      (β * TwoLayerSuppression.bdCoeff4)).mpr hcos)

theorem norm_canonicalKQLLinkActionSum4D_le (k n : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    ‖canonicalKQLLinkActionSum4D k n β‖ ≤ (2 * (k : ℝ) - 1) ^ n := by
  rw [norm_canonicalKQLLinkActionSum4D_eq]
  exact norm_canonicalKQLLinkSum_4d_le k n hk hcos

@[instance_reducible]
private def permOrder {n : ℕ} (σ : Equiv.Perm (Fin n)) : PartialOrder (Fin n) where
  le x y := σ x ≤ σ y
  lt x y := σ x < σ y
  le_refl x := le_refl (σ x)
  le_trans _ _ _ h1 h2 := le_trans h1 h2
  le_antisymm _ _ h1 h2 := σ.injective (le_antisymm h1 h2)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge

private theorem permOrder_embedsInMinkowskiTwo {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ThreeLayer.EmbedsInMinkowskiTwo (permOrder σ) := by
  refine ⟨fun x => ((σ x : ℕ) : ℝ), fun _ => 0, fun x y => ?_⟩
  rw [sub_self, abs_zero, sub_nonneg, Nat.cast_le]
  exact Fin.le_def

private theorem card_filter_perm_lt {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n) :
    (Finset.univ.filter fun y : Fin n => σ y < σ x).card = (σ x).val := by
  have hbij : (Finset.univ.filter fun y : Fin n => σ y < σ x).card =
      (Finset.range (σ x).val).card := by
    refine Finset.card_bij (fun y _ => (σ y).val) ?_ ?_ ?_
    · intro y hy
      exact Finset.mem_range.mpr (Fin.lt_def.mp (Finset.mem_filter.mp hy).2)
    · intro y₁ _ y₂ _ h
      exact σ.injective (Fin.ext h)
    · intro j hj
      have hjlt : j < n := (Finset.mem_range.mp hj).trans (σ x).isLt
      refine ⟨σ.symm ⟨j, hjlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [σ.apply_symm_apply]
        exact Fin.mk_lt_mk.mpr (Finset.mem_range.mp hj)
      · simp [σ.apply_symm_apply]
  rw [hbij, Finset.card_range]

private theorem permOrder_injective (n : ℕ) :
    Function.Injective (permOrder (n := n)) := by
  intro σ τ h
  ext x
  have hlt : ∀ y : Fin n, σ y < σ x ↔ τ y < τ x := by
    intro y
    have hle1 : σ y ≤ σ x ↔ τ y ≤ τ x := by
      change (permOrder σ).le y x ↔ (permOrder τ).le y x
      rw [h]
    have hle2 : σ x ≤ σ y ↔ τ x ≤ τ y := by
      change (permOrder σ).le x y ↔ (permOrder τ).le x y
      rw [h]
    rw [lt_iff_le_not_ge, lt_iff_le_not_ge, hle1, hle2]
  have hset : (Finset.univ.filter fun y : Fin n => σ y < σ x) =
      (Finset.univ.filter fun y : Fin n => τ y < τ x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt]
  have hcard := congrArg Finset.card hset
  rwa [card_filter_perm_lt σ x, card_filter_perm_lt τ x] at hcard

theorem factorial_le_minkowskiTwoOrderCount (n : ℕ) :
    n.factorial ≤ ThreeLayer.minkowskiTwoOrderCount n := by
  have : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  let f : Equiv.Perm (Fin n) → {P : PartialOrder (Fin n) | ThreeLayer.EmbedsInMinkowskiTwo P} :=
    fun σ => ⟨permOrder σ, permOrder_embedsInMinkowskiTwo σ⟩
  have hf : Function.Injective f := fun σ τ h =>
    permOrder_injective n (congrArg Subtype.val h)
  have h := Nat.card_le_card_of_injective f hf
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin, Nat.card_coe_set_eq] at h
  exact h

theorem canonicalKQLLinkAction4DToMinkowskiTwoRatio_le (k n : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (n.factorial : ℝ) ∧
    canonicalKQLLinkAction4DToMinkowskiTwoRatio k n β ≤
      (2 * (k : ℝ) - 1) ^ n / (n.factorial : ℝ) := by
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine ⟨hfact_pos, ?_⟩
  unfold canonicalKQLLinkAction4DToMinkowskiTwoRatio
  have hnum := norm_canonicalKQLLinkActionSum4D_le k n hk hcos
  have hden : (n.factorial : ℝ) ≤ (ThreeLayer.minkowskiTwoOrderCount n : ℝ) := by
    exact_mod_cast factorial_le_minkowskiTwoOrderCount n
  have hbase : 0 ≤ 2 * (k : ℝ) - 1 := by
    have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  exact div_le_div₀ (pow_nonneg hbase n) hnum hfact_pos hden

private def powDivFact (c : ℝ) (n : ℕ) : ℝ := c ^ n / (n.factorial : ℝ)

private theorem powDivFact_add_le {c : ℝ} (hc : 0 ≤ c) {N : ℕ} (hN : 2 * c ≤ (N : ℝ)) (d : ℕ) :
    powDivFact c (N + d) ≤ powDivFact c N * ((1 : ℝ) / 2) ^ d := by
  induction d with
  | zero =>
    simp [powDivFact]
  | succ d ih =>
    unfold powDivFact at ih ⊢
    rw [show N + (d + 1) = (N + d) + 1 by omega, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    have hpos1 : (0 : ℝ) < (((N + d) + 1 : ℕ) : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < ((N + d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hstep : c / (((N + d) + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hpos1 (by norm_num : (0 : ℝ) < 2)]
      push_cast
      linarith
    have hrewrite : c ^ (N + d) * c / ((((N + d) + 1 : ℕ) : ℝ) * ((N + d).factorial : ℝ)) =
        (c ^ (N + d) / ((N + d).factorial : ℝ)) * (c / (((N + d) + 1 : ℕ) : ℝ)) := by
      field_simp [hpos1.ne', hpos2.ne']
    rw [hrewrite, pow_succ]
    calc
      (c ^ (N + d) / ((N + d).factorial : ℝ)) * (c / (((N + d) + 1 : ℕ) : ℝ))
        ≤ (c ^ N / (N.factorial : ℝ) * ((1 : ℝ) / 2) ^ d) * (1 / 2) :=
          mul_le_mul ih hstep (div_nonneg hc hpos1.le) (by positivity)
      _ = c ^ N / (N.factorial : ℝ) * (((1 : ℝ) / 2) ^ d * (1 / 2)) := by ring

private theorem powDivFact_tendsto_zero {c : ℝ} (hc : 0 ≤ c) :
    Filter.Tendsto (fun n : ℕ => powDivFact c n) Filter.atTop (nhds 0) := by
  let N : ℕ := Nat.ceil (2 * c) + 1
  have hN : 2 * c ≤ (N : ℝ) := by
    have hceil : 2 * c ≤ (Nat.ceil (2 * c) : ℝ) := Nat.le_ceil (2 * c)
    push_cast [N]
    linarith
  have hlim : Filter.Tendsto (fun n : ℕ => powDivFact c N * ((1 : ℝ) / 2) ^ (n - N))
      Filter.atTop (nhds 0) := by
    have hhalf : Filter.Tendsto (fun d : ℕ => ((1 : ℝ) / 2) ^ d) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hshift : Filter.Tendsto (fun n : ℕ => n - N) Filter.atTop Filter.atTop := by
      refine tendsto_atTop.mpr fun b => ?_
      filter_upwards [eventually_ge_atTop (b + N)] with n hn
      omega
    have hcomp := (hhalf.comp hshift).const_mul (powDivFact c N)
    simpa only [mul_zero, Function.comp_def] using hcomp
  refine squeeze_zero' (Eventually.of_forall fun n => by
    unfold powDivFact
    exact div_nonneg (pow_nonneg hc n) (Nat.cast_nonneg _)) ?_ hlim
  filter_upwards [eventually_ge_atTop N] with n hn
  have hnd : N + (n - N) = n := Nat.add_sub_of_le hn
  have hb := powDivFact_add_le hc hN (n - N)
  rwa [hnd] at hb

theorem canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero (k : ℕ) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    Filter.Tendsto
      (fun n => canonicalKQLLinkAction4DToMinkowskiTwoRatio k n β)
      Filter.atTop (nhds 0) := by
  cases k with
  | zero =>
    have h0 : ∀ᶠ n : ℕ in Filter.atTop,
        canonicalKQLLinkAction4DToMinkowskiTwoRatio 0 n β = 0 := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      unfold canonicalKQLLinkAction4DToMinkowskiTwoRatio canonicalKQLLinkActionSum4D
      have hemp : canonicalKQuasiLayerOrders 0 n = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro P hP
        have hU : (Finset.univ : Finset (Fin n)) = ∅ := (mem_canonicalKQuasiLayerOrders.mp hP).1
        have hc : n = 0 := by rw [← Fintype.card_fin n, ← Finset.card_univ, hU, Finset.card_empty]
        omega
      rw [hemp, Finset.sum_empty, norm_zero, zero_div]
    exact tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm)
  | succ k' =>
    have hk : 1 ≤ k' + 1 := Nat.succ_le_succ (Nat.zero_le k')
    have hc : 0 ≤ 2 * ((k' + 1 : ℕ) : ℝ) - 1 := by
      push_cast
      linarith
    refine squeeze_zero (fun n => by
        unfold canonicalKQLLinkAction4DToMinkowskiTwoRatio
        exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg _))
      (fun n => (canonicalKQLLinkAction4DToMinkowskiTwoRatio_le (k' + 1) n hk hcos).2)
      (powDivFact_tendsto_zero hc)

theorem canonicalKQLLinkSum_div_minkowskiTwoOrderCount_tendsto_zero (k : ℕ) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    Filter.Tendsto
      (fun n => canonicalKQLLinkSumToMinkowskiTwoRatio k n
        (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4)))
      Filter.atTop (nhds 0) := by
  have heq : (fun n => canonicalKQLLinkSumToMinkowskiTwoRatio k n
        (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4))) =
      fun n => canonicalKQLLinkAction4DToMinkowskiTwoRatio k n β := by
    funext n
    unfold canonicalKQLLinkSumToMinkowskiTwoRatio canonicalKQLLinkAction4DToMinkowskiTwoRatio
    rw [norm_canonicalKQLLinkActionSum4D_eq]
  rw [heq]
  exact canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero k hcos

theorem two_pow_quarter_sq_le_card_canonicalKQL {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ (canonicalKQuasiLayerOrders k n).card := by
  calc
    2 ^ (n ^ 2 / 4) ≤ ThreeLayer.twoLayerCount n :=
      TwoLayerOscillatingSum.two_pow_quarter_sq_le_twoLayerCount n
    _ = (TwoLayerOscillatingSum.twoLayerOrders n).card :=
      (TwoLayerOscillatingSum.card_twoLayerOrders n).symm
    _ = (canonicalKQuasiLayerOrders 2 n).card := by
      rw [canonicalKQuasiLayerOrders_two_eq_twoLayerOrders]
    _ ≤ (canonicalKQuasiLayerOrders k n).card :=
      Finset.card_le_card (canonicalKQuasiLayerOrders_mono hk)

theorem two_pow_quarter_sq_le_card_canonicalThreeQL (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ (canonicalKQuasiLayerOrders 3 n).card :=
  two_pow_quarter_sq_le_card_canonicalKQL (by decide) n

private def innerThreeNegOneSum (q : ℕ) : ℂ :=
  ∑ r ∈ Finset.range (q + 1), (Nat.choose q r : ℂ) * (-1 : ℂ) ^ r *
    ((1 + (-1 : ℂ)) ^ r - 1) ^ (q - r)

private theorem inner_three_neg_one {q : ℕ} (hq : 1 ≤ q) :
    innerThreeNegOneSum q = (-2 : ℂ) ^ q - (-1 : ℂ) ^ q := by
  unfold innerThreeNegOneSum
  have h0 : Finset.range (q + 1) = insert 0 ((Finset.range (q + 1)).erase 0) :=
    (Finset.insert_erase (Finset.mem_range.mpr (Nat.zero_lt_succ q))).symm
  rw [h0, Finset.sum_insert (Finset.notMem_erase 0 _)]
  have hzero_term : (Nat.choose q 0 : ℂ) * (-1 : ℂ) ^ 0 *
      ((1 + (-1 : ℂ)) ^ 0 - 1) ^ (q - 0) = 0 := by
    simp only [Nat.sub_zero, pow_zero, sub_self, mul_one, zero_pow (by omega : q ≠ 0), mul_zero]
  rw [hzero_term, zero_add]
  have hpos_term : ∀ r ∈ (Finset.range (q + 1)).erase 0,
      (Nat.choose q r : ℂ) * (-1 : ℂ) ^ r * ((1 + (-1 : ℂ)) ^ r - 1) ^ (q - r) =
      (Nat.choose q r : ℂ) * (-1 : ℂ) ^ q := by
    intro r hr
    have hr0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
    have hrle : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hr).2)
    rw [add_neg_cancel, zero_pow hr0, zero_sub, mul_assoc, ← pow_add, Nat.add_sub_of_le hrle]
  rw [Finset.sum_congr rfl hpos_term]
  have hbin : ∑ r ∈ Finset.range (q + 1), (Nat.choose q r : ℂ) * (-1 : ℂ) ^ q = (-2 : ℂ) ^ q := by
    rw [← Finset.sum_mul]
    have hsum : (∑ r ∈ Finset.range (q + 1), (Nat.choose q r : ℂ)) = (2 : ℂ) ^ q := by
      have hnat := Nat.sum_range_choose q
      exact_mod_cast hnat
    rw [hsum, ← mul_pow]
    norm_num
  have hsplit := Finset.add_sum_erase (Finset.range (q + 1))
    (fun r => (Nat.choose q r : ℂ) * (-1 : ℂ) ^ q) (Finset.mem_range.mpr (Nat.zero_lt_succ q))
  rw [hbin, Nat.choose_zero_right, Nat.cast_one, one_mul] at hsplit
  linear_combination hsplit

theorem canonicalThreeQLLinkSum_neg_one (n : ℕ) (hn : 1 ≤ n) :
    canonicalKQLLinkSum 3 n (-1) = -((-2 : ℂ) ^ n) + 2 * (-1 : ℂ) ^ n + 1 := by
  rw [canonicalKQLLinkSum_eq_closedForm, canonicalKQLLinkClosedForm_three]
  unfold canonicalThreeQLLinkClosedForm
  rw [Finset.sum_range_succ]
  have htop : (Nat.choose n n : ℂ) *
      ∑ r ∈ Finset.range (n - n + 1), (Nat.choose (n - n) r : ℂ) *
        ((1 + (-1 : ℂ)) ^ n - 1) ^ r * ((1 + (-1 : ℂ)) ^ r - 1) ^ (n - n - r) = 1 := by
    simp
  rw [htop]
  have h0in : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  rw [← Finset.add_sum_erase (Finset.range n) _ h0in]
  have hbot : (Nat.choose n 0 : ℂ) *
      ∑ r ∈ Finset.range (n - 0 + 1), (Nat.choose (n - 0) r : ℂ) *
        ((1 + (-1 : ℂ)) ^ 0 - 1) ^ r * ((1 + (-1 : ℂ)) ^ r - 1) ^ (n - 0 - r) = 0 := by
    have hinner0 : (∑ r ∈ Finset.range (n - 0 + 1), (Nat.choose (n - 0) r : ℂ) *
        ((1 + (-1 : ℂ)) ^ 0 - 1) ^ r * ((1 + (-1 : ℂ)) ^ r - 1) ^ (n - 0 - r)) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      cases r with
      | zero =>
        simp only [Nat.sub_zero, pow_zero, sub_self, mul_one]
        rw [zero_pow (by omega), mul_zero]
      | succ r' =>
        simp only [pow_zero, sub_self, zero_pow (Nat.succ_ne_zero r'), mul_zero, zero_mul]
    rw [hinner0, mul_zero]
  rw [hbot, zero_add]
  have hmid : ∀ m ∈ (Finset.range n).erase 0,
      (Nat.choose n m : ℂ) *
        (∑ r ∈ Finset.range (n - m + 1), (Nat.choose (n - m) r : ℂ) *
          ((1 + (-1 : ℂ)) ^ m - 1) ^ r * ((1 + (-1 : ℂ)) ^ r - 1) ^ (n - m - r)) =
      (Nat.choose n m : ℂ) * ((-2 : ℂ) ^ (n - m) - (-1 : ℂ) ^ (n - m)) := by
    intro m hm
    have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
    have hmlt : m < n := Finset.mem_range.mp (Finset.mem_erase.mp hm).2
    rw [add_neg_cancel, zero_pow hm0, zero_sub]
    have hrew : innerThreeNegOneSum (n - m) = (-2 : ℂ) ^ (n - m) - (-1 : ℂ) ^ (n - m) :=
      inner_three_neg_one (by omega)
    have hrew' : (∑ r ∈ Finset.range (n - m + 1), (Nat.choose (n - m) r : ℂ) *
        (-1 : ℂ) ^ r * (0 ^ r - 1) ^ (n - m - r)) =
        (-2 : ℂ) ^ (n - m) - (-1 : ℂ) ^ (n - m) := by
      unfold innerThreeNegOneSum at hrew
      simpa only [add_neg_cancel] using hrew
    rw [hrew']
  rw [Finset.sum_congr rfl hmid]
  have hbin2 : ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * (-2 : ℂ) ^ (n - m) =
      (-1 : ℂ) ^ n := by
    have h := add_pow (1 : ℂ) (-2 : ℂ) n
    rw [show (1 : ℂ) + (-2 : ℂ) = (-1 : ℂ) by norm_num] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, one_mul, mul_comm]
  have hbin1 : ∑ m ∈ Finset.range (n + 1), (Nat.choose n m : ℂ) * (-1 : ℂ) ^ (n - m) = 0 := by
    have h := add_pow (1 : ℂ) (-1 : ℂ) n
    rw [add_neg_cancel, zero_pow (by omega)] at h
    rw [h]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [one_pow, one_mul, mul_comm]
  have hmid2 : ∑ m ∈ (Finset.range n).erase 0, (Nat.choose n m : ℂ) * (-2 : ℂ) ^ (n - m) =
      (-1 : ℂ) ^ n - (-2 : ℂ) ^ n - 1 := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one,
      ← Finset.add_sum_erase (Finset.range n) _ h0in, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one, one_mul] at hbin2
    linear_combination hbin2
  have hmid1 : ∑ m ∈ (Finset.range n).erase 0, (Nat.choose n m : ℂ) * (-1 : ℂ) ^ (n - m) =
      -((-1 : ℂ) ^ n) - 1 := by
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, mul_one,
      ← Finset.add_sum_erase (Finset.range n) _ h0in, Nat.choose_zero_right, Nat.sub_zero,
      Nat.cast_one, one_mul] at hbin1
    linear_combination hbin1
  have hsub : (∑ m ∈ (Finset.range n).erase 0,
      (Nat.choose n m : ℂ) * ((-2 : ℂ) ^ (n - m) - (-1 : ℂ) ^ (n - m))) =
      (∑ m ∈ (Finset.range n).erase 0, (Nat.choose n m : ℂ) * (-2 : ℂ) ^ (n - m)) -
      (∑ m ∈ (Finset.range n).erase 0, (Nat.choose n m : ℂ) * (-1 : ℂ) ^ (n - m)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hsub, hmid2, hmid1]
  ring

theorem norm_canonicalThreeQLLinkSum_neg_one (n : ℕ) (hn : 1 ≤ n) :
    ‖canonicalKQLLinkSum 3 n (-1)‖ = (2 : ℝ) ^ n - 2 - (-1 : ℝ) ^ n := by
  rw [canonicalThreeQLLinkSum_neg_one n hn]
  have hcast : -((-2 : ℂ) ^ n) + 2 * (-1 : ℂ) ^ n + 1 =
      (((-((-2 : ℝ) ^ n) + 2 * (-1 : ℝ) ^ n + 1 : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  rcases Nat.even_or_odd n with ⟨t, ht⟩ | ⟨t, ht⟩
  · subst ht
    have ht1 : 1 ≤ t := by omega
    have heven : Even (t + t) := ⟨t, rfl⟩
    rw [heven.neg_pow, heven.neg_one_pow]
    have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (t + t) := by
      have h2 : 2 ≤ t + t := by omega
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (t + t) := pow_le_pow_right₀ (by norm_num) h2
    rw [abs_of_neg (by linarith)]
    ring
  · subst ht
    have hodd : Odd (2 * t + 1) := ⟨t, rfl⟩
    rw [hodd.neg_pow, hodd.neg_one_pow]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * t + 1) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ (2 * t + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [abs_of_nonneg (by linarith)]
    ring

theorem witness_chain3_canonicalThreeQL_and_linkAction_ne_fullBD4 :
    ThreeLayer.HasThreeChain chain3Order ∧
    IsCanonicalKQuasiLayer 3 3 chain3Order ∧
    linkCount chain3Order = 2 ∧
    linkAction4D chain3Order = TwoLayerSuppression.bdCoeff4 ∧
    TwoLayerOscillatingSum.bdActionOfOrder chain3Order 4 3 = 10 * TwoLayerSuppression.bdCoeff4 ∧
    linkAction4D chain3Order ≠ TwoLayerOscillatingSum.bdActionOfOrder chain3Order 4 3 := by
  have hchain : ThreeLayer.HasThreeChain chain3Order := ⟨0, 1, 2, by decide, by decide⟩
  have hL0 : canonicalLayerSet chain3Order 0 = {0} := by
    ext x
    rw [canonicalLayerSet_zero_iff, Finset.mem_singleton]
    fin_cases x
    · exact ⟨fun _ => rfl, fun _ y h => Nat.not_lt_zero y.val h⟩
    · exact ⟨fun h => absurd (by decide : chain3Order.lt 0 1) (h 0), fun h => by cases h⟩
    · exact ⟨fun h => absurd (by decide : chain3Order.lt 0 2) (h 0), fun h => by cases h⟩
  have hR1 : canonicalRemSet chain3Order 1 = {1, 2} := by
    rw [canonicalRemSet_succ_eq_sdiff, hL0]
    ext x; fin_cases x <;> decide
  have hL1 : canonicalLayerSet chain3Order 1 = {1} := by
    ext x
    rw [mem_canonicalLayerSet, hR1, Finset.mem_singleton]
    fin_cases x
    · simp
    · constructor
      · intro _; rfl
      · intro _
        refine ⟨by decide, fun y hy => ?_⟩
        fin_cases y <;> simp at hy ⊢
    · constructor
      · rintro ⟨_, h⟩
        exact absurd (by decide : chain3Order.lt 1 2) (h 1 (by decide))
      · intro h; cases h
  have hR2 : canonicalRemSet chain3Order 2 = {2} := by
    rw [canonicalRemSet_succ_eq_sdiff, hR1, hL1]
    ext x; fin_cases x <;> decide
  have hL2 : canonicalLayerSet chain3Order 2 = {2} := by
    ext x
    rw [mem_canonicalLayerSet, hR2, Finset.mem_singleton]
    fin_cases x
    · simp
    · simp
    · constructor
      · intro _; rfl
      · intro _
        refine ⟨by decide, fun y hy => ?_⟩
        fin_cases y <;> simp at hy ⊢
  have hR3 : canonicalRemSet chain3Order 3 = ∅ := by
    rw [canonicalRemSet_succ_eq_sdiff, hR2, hL2]
    simp
  have hlink_iff : ∀ x y : Fin 3, IsOrderLink chain3Order x y ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) := by
    intro x y
    unfold IsOrderLink
    fin_cases x <;> fin_cases y <;> constructor
    · intro h; exact absurd h.1 (by decide)
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
    · intro _; exact Or.inl ⟨rfl, rfl⟩
    · intro _; exact ⟨by decide, fun z ⟨h1, h2⟩ => by fin_cases z <;> simp at h1 h2⟩
    · intro h; exfalso; exact h.2 1 ⟨by decide, by decide⟩
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> cases h
    · intro h; exact absurd h.1 (by decide)
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    · intro h; exact absurd h.1 (by decide)
    · rintro (⟨h, _⟩ | ⟨_, h⟩) <;> cases h
    · intro _; exact Or.inr ⟨rfl, rfl⟩
    · intro _; exact ⟨by decide, fun z ⟨h1, h2⟩ => by fin_cases z <;> simp at h1 h2⟩
    · intro h; exact absurd h.1 (by decide)
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    · intro h; exact absurd h.1 (by decide)
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
    · intro h; exact absurd h.1 (by decide)
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h
  have hcan : IsCanonicalKQuasiLayer 3 3 chain3Order := by
    refine ⟨hR3, fun x y hlink j hx => ?_⟩
    rcases (hlink_iff x y).mp hlink with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases j with
      | zero => rw [hL1]; exact Finset.mem_singleton_self 1
      | succ j' =>
        have h0 : (0 : Fin 3) ∈ canonicalRemSet chain3Order 1 :=
          canonicalRemSet_antitone chain3Order (Nat.succ_le_succ (Nat.zero_le j'))
            (canonicalLayerSet_subset_remSet chain3Order (j' + 1) hx)
        rw [hR1] at h0
        exact absurd h0 (by decide)
    · cases j with
      | zero =>
        rw [hL0] at hx
        exact absurd hx (by decide)
      | succ j' =>
        cases j' with
        | zero => rw [hL2]; exact Finset.mem_singleton_self 2
        | succ j'' =>
          have h1 : (1 : Fin 3) ∈ canonicalRemSet chain3Order 2 :=
            canonicalRemSet_antitone chain3Order (Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le j'')))
              (canonicalLayerSet_subset_remSet chain3Order (j'' + 2) hx)
          rw [hR2] at h1
          exact absurd h1 (by decide)
  have hlc : linkCount chain3Order = 2 := by
    classical
    unfold linkCount
    have hset : (Finset.univ.filter fun p : Fin 3 × Fin 3 => IsOrderLink chain3Order p.1 p.2) =
        {(0, 1), (1, 2)} := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq, hlink_iff]
    rw [hset]
    decide
  have hlinkAct : linkAction4D chain3Order = TwoLayerSuppression.bdCoeff4 := by
    unfold linkAction4D
    rw [hlc]
    norm_num
  have hI0 : @TwoLayerSuppression.intervalCount (Fin 3)
      (TwoLayerOscillatingSum.finCausalSet chain3Order) inferInstance inferInstance
      (fun x y => Classical.propDecidable (chain3Order.le x y)) 0 = 2 := by
    rw [← linkCount_eq_intervalCount_zero chain3Order, hlc]
  have hopen_card : ∀ x y : Fin 3,
      (@openCausalInterval (Fin 3) (TwoLayerOscillatingSum.finCausalSet chain3Order)
        inferInstance inferInstance (fun u v => Classical.propDecidable (chain3Order.le u v))
        x y).card = if x = 0 ∧ y = 2 then 1 else 0 := by
    intro x y
    let instC : CausalSet (Fin 3) := TwoLayerOscillatingSum.finCausalSet chain3Order
    have hmem : ∀ z : Fin 3,
        z ∈ @openCausalInterval (Fin 3) instC inferInstance inferInstance
          (fun u v => Classical.propDecidable (chain3Order.le u v)) x y ↔
        x < z ∧ z < y := by
      intro z
      unfold openCausalInterval causalInterval
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨lt_of_le_of_ne h1 (Ne.symm h3), lt_of_le_of_ne h2 h4⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨le_of_lt h1, le_of_lt h2⟩, (ne_of_lt h1).symm, ne_of_lt h2⟩
    by_cases h02 : x = 0 ∧ y = 2
    · obtain ⟨rfl, rfl⟩ := h02
      rw [if_pos ⟨rfl, rfl⟩]
      have hset : @openCausalInterval (Fin 3) instC inferInstance inferInstance
          (fun u v => Classical.propDecidable (chain3Order.le u v)) 0 2 = {1} := by
        ext z
        rw [hmem z, Finset.mem_singleton]
        fin_cases z <;> decide
      rw [hset, Finset.card_singleton]
    · rw [if_neg h02]
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz
      have hlt := (hmem z).mp hz
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp at h02 hlt
  have hI_sum : ∀ k : ℕ,
      @TwoLayerSuppression.intervalCount (Fin 3)
        (TwoLayerOscillatingSum.finCausalSet chain3Order) inferInstance inferInstance
        (fun x y => Classical.propDecidable (chain3Order.le x y)) k =
      ∑ x : Fin 3, ∑ y : Fin 3,
        if x < y then if (if x = 0 ∧ y = 2 then 1 else 0) = k then 1 else 0 else 0 := by
    intro k
    unfold TwoLayerSuppression.intervalCount orderIntervalCount
    simp_rw [hopen_card]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    have hiff : (chain3Order.le x y ∧ x ≠ y) ↔ x < y := lt_iff_le_and_ne.symm
    apply ite_congr (propext hiff) (fun _ => rfl) (fun _ => rfl)
  have hI1 : @TwoLayerSuppression.intervalCount (Fin 3)
      (TwoLayerOscillatingSum.finCausalSet chain3Order) inferInstance inferInstance
      (fun x y => Classical.propDecidable (chain3Order.le x y)) 1 = 1 := by
    rw [hI_sum 1]; decide
  have hI2 : @TwoLayerSuppression.intervalCount (Fin 3)
      (TwoLayerOscillatingSum.finCausalSet chain3Order) inferInstance inferInstance
      (fun x y => Classical.propDecidable (chain3Order.le x y)) 2 = 0 := by
    rw [hI_sum 2]; decide
  have hI3 : @TwoLayerSuppression.intervalCount (Fin 3)
      (TwoLayerOscillatingSum.finCausalSet chain3Order) inferInstance inferInstance
      (fun x y => Classical.propDecidable (chain3Order.le x y)) 3 = 0 := by
    rw [hI_sum 3]; decide
  have hbd4 : TwoLayerOscillatingSum.bdActionOfOrder chain3Order 4 3 =
      10 * TwoLayerSuppression.bdCoeff4 := by
    unfold TwoLayerOscillatingSum.bdActionOfOrder
    rw [@TwoLayerSuppression.benincasaDowkerAction_eq_sum_intervalCount (Fin 3)
      (TwoLayerOscillatingSum.finCausalSet chain3Order) inferInstance inferInstance
      (fun x y => Classical.propDecidable (chain3Order.le x y)) 4 3]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    rw [Fintype.card_fin, hI0, hI1, hI2, hI3,
      TwoLayerSuppression.bdElementCoefficient_four,
      TwoLayerSuppression.bdCoefficient_four_zero,
      TwoLayerSuppression.bdCoefficient_four_one]
    norm_num
    ring
  have hne : linkAction4D chain3Order ≠ TwoLayerOscillatingSum.bdActionOfOrder chain3Order 4 3 := by
    rw [hlinkAct, hbd4]
    have hpos := TwoLayerSuppression.bdCoeff4_pos
    linarith
  exact ⟨hchain, hcan, hlc, hlinkAct, hbd4, hne⟩

theorem witness_skipLink4_fullThreeLayer_not_canonicalThreeQL :
    ThreeLayer.FullThreeLayer skipLinkOrder4 ∧
    canonicalRemSet skipLinkOrder4 3 = ∅ ∧
    IsOrderLink skipLinkOrder4 1 3 ∧
    ¬ IsCanonicalKQuasiLayer 3 4 skipLinkOrder4 := by
  have hfull : ThreeLayer.FullThreeLayer skipLinkOrder4 := by
    refine ⟨{0, 1}, {2}, {3}, by decide, by decide, by decide,
      (fun a b => a = 0 ∧ b = 2), (fun b c => b = 2 ∧ c = 3), ?_, rfl⟩
    refine ⟨fun x => by fin_cases x <;> decide, ⟨2, by decide⟩, ?_, ?_⟩
    · intro b hb
      have hb2 : b = 2 := Finset.mem_singleton.mp hb
      subst hb2
      exact ⟨0, by decide, rfl, rfl⟩
    · intro b hb
      have hb2 : b = 2 := Finset.mem_singleton.mp hb
      subst hb2
      exact ⟨3, by decide, rfl, rfl⟩
  have hlt_iff : ∀ x y : Fin 4,
      skipLinkOrder4.lt x y ↔ (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 3) ∨ ((x = 0 ∨ x = 1) ∧ y = 3) := by
    intro x y
    unfold skipLinkOrder4
    rw [ThreeLayer.layeredOrder_lt]
    unfold ThreeLayer.LayerRel
    fin_cases x <;> fin_cases y <;> simp
  have hL0 : canonicalLayerSet skipLinkOrder4 0 = {0, 1} := by
    ext x
    rw [canonicalLayerSet_zero_iff]
    fin_cases x
    · have hm : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
      refine ⟨fun _ => hm, fun _ y => ?_⟩
      rw [hlt_iff]; fin_cases y <;> simp
    · have hm : (1 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)) := by decide
      refine ⟨fun _ => hm, fun _ y => ?_⟩
      rw [hlt_iff]; fin_cases y <;> simp
    · have hnm : (2 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      refine ⟨fun h => absurd ((hlt_iff 0 2).mpr (Or.inl ⟨rfl, rfl⟩)) (h 0),
        fun h => absurd h hnm⟩
    · have hnm : (3 : Fin 4) ∉ ({0, 1} : Finset (Fin 4)) := by decide
      refine ⟨fun h => absurd ((hlt_iff 0 3).mpr (Or.inr (Or.inr ⟨Or.inl rfl, rfl⟩))) (h 0),
        fun h => absurd h hnm⟩
  have hR1 : canonicalRemSet skipLinkOrder4 1 = {2, 3} := by
    rw [canonicalRemSet_succ_eq_sdiff, hL0]
    ext x; fin_cases x <;> decide
  have hL1 : canonicalLayerSet skipLinkOrder4 1 = {2} := by
    ext x
    rw [mem_canonicalLayerSet, hR1, Finset.mem_singleton]
    fin_cases x
    · exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    · exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    · constructor
      · intro _; rfl
      · intro _
        refine ⟨by decide, fun y hy => ?_⟩
        rw [hlt_iff]
        fin_cases y <;> simp at hy ⊢
    · constructor
      · rintro ⟨_, h⟩
        exact absurd ((hlt_iff 2 3).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))) (h 2 (by decide))
      · intro h; cases h
  have hR2 : canonicalRemSet skipLinkOrder4 2 = {3} := by
    rw [canonicalRemSet_succ_eq_sdiff, hR1, hL1]
    ext x; fin_cases x <;> decide
  have hL2 : canonicalLayerSet skipLinkOrder4 2 = {3} := by
    ext x
    rw [mem_canonicalLayerSet, hR2, Finset.mem_singleton]
    fin_cases x
    · exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    · exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    · exact ⟨fun h => absurd h.1 (by decide), fun h => by cases h⟩
    · constructor
      · intro _; rfl
      · intro _
        refine ⟨by decide, fun y hy => ?_⟩
        rw [hlt_iff]
        fin_cases y <;> simp at hy ⊢
  have hR3 : canonicalRemSet skipLinkOrder4 3 = ∅ := by
    rw [canonicalRemSet_succ_eq_sdiff, hR2, hL2]
    simp
  have hlink13 : IsOrderLink skipLinkOrder4 1 3 := by
    refine ⟨(hlt_iff 1 3).mpr (Or.inr (Or.inr ⟨Or.inr rfl, rfl⟩)), fun z ⟨h1, h2⟩ => ?_⟩
    rw [hlt_iff] at h1 h2
    fin_cases z <;> simp at h1 h2
  have hnot : ¬ IsCanonicalKQuasiLayer 3 4 skipLinkOrder4 := by
    intro hcan
    have h1L0 : (1 : Fin 4) ∈ canonicalLayerSet skipLinkOrder4 0 := by rw [hL0]; decide
    have h3L1 : (3 : Fin 4) ∈ canonicalLayerSet skipLinkOrder4 1 :=
      hcan.2 1 3 hlink13 0 h1L0
    rw [hL1] at h3L1
    exact absurd h3L1 (by decide)
  exact ⟨hfull, hR3, hlink13, hnot⟩

private theorem card_canonicalKQL_eq_sum_one (k n : ℕ) :
    ((canonicalKQuasiLayerOrders k n).card : ℂ) = canonicalKQLLinkSum k n 1 := by
  unfold canonicalKQLLinkSum
  simp

theorem witness_small_canonicalThreeQL_polynomials (z : ℂ) :
    canonicalKQLLinkSum 3 0 z = 1 ∧
    canonicalKQLLinkSum 3 1 z = 1 ∧
    canonicalKQLLinkSum 3 2 z = 1 + 2 * z ∧
    canonicalKQLLinkSum 3 3 z = 1 + 6 * z + 12 * z ^ 2 ∧
    (canonicalKQuasiLayerOrders 3 3).card = 19 ∧
    (canonicalKQuasiLayerOrders 3 4).card = 171 := by
  have h0 : canonicalKQLLinkSum 3 0 z = 1 := by
    rw [canonicalKQLLinkSum_eq_closedForm, canonicalKQLLinkClosedForm_three]
    unfold canonicalThreeQLLinkClosedForm
    simp
  have h1 : canonicalKQLLinkSum 3 1 z = 1 := by
    rw [canonicalKQLLinkSum_eq_closedForm, canonicalKQLLinkClosedForm_three]
    unfold canonicalThreeQLLinkClosedForm
    simp [Finset.sum_range_succ]
  have h2 : canonicalKQLLinkSum 3 2 z = 1 + 2 * z := by
    rw [canonicalKQLLinkSum_eq_closedForm, canonicalKQLLinkClosedForm_three]
    unfold canonicalThreeQLLinkClosedForm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    ring
  have h3 : canonicalKQLLinkSum 3 3 z = 1 + 6 * z + 12 * z ^ 2 := by
    rw [canonicalKQLLinkSum_eq_closedForm, canonicalKQLLinkClosedForm_three]
    unfold canonicalThreeQLLinkClosedForm
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num [Nat.choose]
    ring
  have hc3 : (canonicalKQuasiLayerOrders 3 3).card = 19 := by
    have hc : ((canonicalKQuasiLayerOrders 3 3).card : ℂ) = 19 := by
      rw [card_canonicalKQL_eq_sum_one, canonicalKQLLinkSum_eq_closedForm,
        canonicalKQLLinkClosedForm_three]
      unfold canonicalThreeQLLinkClosedForm
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.choose]
    exact_mod_cast hc
  have hc4 : (canonicalKQuasiLayerOrders 3 4).card = 171 := by
    have hc : ((canonicalKQuasiLayerOrders 3 4).card : ℂ) = 171 := by
      rw [card_canonicalKQL_eq_sum_one, canonicalKQLLinkSum_eq_closedForm,
        canonicalKQLLinkClosedForm_three]
      unfold canonicalThreeQLLinkClosedForm
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.choose]
    exact_mod_cast hc
  exact ⟨h0, h1, h2, h3, hc3, hc4⟩

theorem witness_4d_linkAction_coupling :
    Real.cos ((Real.pi * Real.sqrt 6 / 4) * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ) ∧
    ‖canonicalKQLLinkActionSum4D 3 3 (Real.pi * Real.sqrt 6 / 4)‖ = 7 ∧
    ‖canonicalKQLLinkActionSum4D 3 4 (Real.pi * Real.sqrt 6 / 4)‖ = 13 ∧
    ‖canonicalKQLLinkActionSum4D 3 4 (Real.pi * Real.sqrt 6 / 4)‖ <
      ((canonicalKQuasiLayerOrders 3 4).card : ℝ) := by
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hang : (Real.pi * Real.sqrt 6 / 4) * TwoLayerSuppression.bdCoeff4 = Real.pi := by
    unfold TwoLayerSuppression.bdCoeff4
    field_simp [h6]
  have hcos : Real.cos ((Real.pi * Real.sqrt 6 / 4) * TwoLayerSuppression.bdCoeff4) ≤
      -(1 / 2 : ℝ) := by
    rw [hang, Real.cos_pi]
    norm_num
  have hphase : TwoLayerOscillatingSum.phaseWeight Real.pi = (-1 : ℂ) := by
    unfold TwoLayerOscillatingSum.phaseWeight
    have heq : -(Complex.I * (Real.pi : ℂ)) = ((-Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Real.cos_pi, Real.sin_pi]
    simp
  have h3 : ‖canonicalKQLLinkActionSum4D 3 3 (Real.pi * Real.sqrt 6 / 4)‖ = 7 := by
    rw [norm_canonicalKQLLinkActionSum4D_eq, hang, hphase,
      norm_canonicalThreeQLLinkSum_neg_one 3 (by decide)]
    norm_num
  have h4 : ‖canonicalKQLLinkActionSum4D 3 4 (Real.pi * Real.sqrt 6 / 4)‖ = 13 := by
    rw [norm_canonicalKQLLinkActionSum4D_eq, hang, hphase,
      norm_canonicalThreeQLLinkSum_neg_one 4 (by decide)]
    norm_num
  have hlt : ‖canonicalKQLLinkActionSum4D 3 4 (Real.pi * Real.sqrt 6 / 4)‖ <
      ((canonicalKQuasiLayerOrders 3 4).card : ℝ) := by
    rw [h4, (witness_small_canonicalThreeQL_polynomials 0).2.2.2.2.2]
    norm_num
  exact ⟨hcos, h3, h4, hlt⟩

private theorem two_mul_lt_two_pow_add_one (k : ℕ) (hk : 1 ≤ k) :
    2 * k < 2 ^ k + 1 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega

theorem negative_control_theta_zero_exceeds_pow (k : ℕ) (hk : 2 ≤ k) :
    -(1 / 2 : ℝ) < Real.cos (0 * TwoLayerSuppression.bdCoeff4) ∧
    (2 * (k : ℝ) - 1) ^ (4 * k) < ‖canonicalKQLLinkActionSum4D k (4 * k) 0‖ := by
  refine ⟨by rw [zero_mul, Real.cos_zero]; norm_num, ?_⟩
  have hsum : canonicalKQLLinkActionSum4D k (4 * k) 0 =
      ((canonicalKQuasiLayerOrders k (4 * k)).card : ℂ) := by
    unfold canonicalKQLLinkActionSum4D
    simp
  rw [hsum, Complex.norm_natCast]
  have hbase : 2 * (k : ℝ) - 1 < (2 : ℝ) ^ k := by
    have hnat : 2 * k < 2 ^ k + 1 := two_mul_lt_two_pow_add_one k (by omega)
    have hreal : (2 * k : ℝ) < (2 : ℝ) ^ k + 1 := by exact_mod_cast hnat
    linarith
  have hnn : 0 ≤ 2 * (k : ℝ) - 1 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hpow_lt : (2 * (k : ℝ) - 1) ^ (4 * k) < ((2 : ℝ) ^ k) ^ (4 * k) :=
    pow_lt_pow_left₀ hbase hnn (by omega)
  have hexp : (4 * k) ^ 2 / 4 = k * (4 * k) := by
    have hsq : (4 * k) ^ 2 = 4 * (k * (4 * k)) := by ring
    rw [hsq, Nat.mul_div_cancel_left _ (by decide)]
  have hcard : ((2 : ℝ) ^ k) ^ (4 * k) ≤ ((canonicalKQuasiLayerOrders k (4 * k)).card : ℝ) := by
    rw [← pow_mul, ← hexp]
    exact_mod_cast two_pow_quarter_sq_le_card_canonicalKQL hk (4 * k)
  exact lt_of_lt_of_le hpow_lt hcard

assert_no_sorry mem_canonicalKQuasiLayerOrders
assert_no_sorry isOrderLink_iff_isLink
assert_no_sorry linkCount_eq_intervalCount_zero
assert_no_sorry linkAction4D_eq_bdActionOfOrder_zero
assert_no_sorry canonicalKQuasiLayerOrders_mono
assert_no_sorry canonicalKQuasiLayerOrders_one_eq_singleton
assert_no_sorry canonicalKQuasiLayerOrders_two_eq_twoLayerOrders
assert_no_sorry canonicalKQLLinkSum_two_eq_twoLayerWeightSum
assert_no_sorry canonicalKQLLinkSum_eq_closedForm
assert_no_sorry canonicalKQLLinkClosedForm_one
assert_no_sorry canonicalKQLLinkClosedForm_three
assert_no_sorry norm_canonicalKQLLinkSum_le_pow
assert_no_sorry canonicalKQLLinkActionSum4D_eq
assert_no_sorry norm_canonicalKQLLinkActionSum4D_eq
assert_no_sorry norm_canonicalKQLLinkSum_4d_le
assert_no_sorry norm_canonicalKQLLinkActionSum4D_le
assert_no_sorry factorial_le_minkowskiTwoOrderCount
assert_no_sorry canonicalKQLLinkAction4DToMinkowskiTwoRatio_le
assert_no_sorry canonicalKQLLinkSum_div_minkowskiTwoOrderCount_tendsto_zero
assert_no_sorry canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero
assert_no_sorry two_pow_quarter_sq_le_card_canonicalKQL
assert_no_sorry two_pow_quarter_sq_le_card_canonicalThreeQL
assert_no_sorry canonicalThreeQLLinkSum_neg_one
assert_no_sorry norm_canonicalThreeQLLinkSum_neg_one
assert_no_sorry witness_chain3_canonicalThreeQL_and_linkAction_ne_fullBD4
assert_no_sorry witness_skipLink4_fullThreeLayer_not_canonicalThreeQL
assert_no_sorry witness_small_canonicalThreeQL_polynomials
assert_no_sorry witness_4d_linkAction_coupling
assert_no_sorry negative_control_theta_zero_exceeds_pow

assert_pure_kernel mem_canonicalKQuasiLayerOrders
assert_pure_kernel isOrderLink_iff_isLink
assert_pure_kernel linkCount_eq_intervalCount_zero
assert_pure_kernel linkAction4D_eq_bdActionOfOrder_zero
assert_pure_kernel canonicalKQuasiLayerOrders_mono
assert_pure_kernel canonicalKQuasiLayerOrders_one_eq_singleton
assert_pure_kernel canonicalKQuasiLayerOrders_two_eq_twoLayerOrders
assert_pure_kernel canonicalKQLLinkSum_two_eq_twoLayerWeightSum
assert_pure_kernel canonicalKQLLinkSum_eq_closedForm
assert_pure_kernel canonicalKQLLinkClosedForm_one
assert_pure_kernel canonicalKQLLinkClosedForm_three
assert_pure_kernel norm_canonicalKQLLinkSum_le_pow
assert_pure_kernel canonicalKQLLinkActionSum4D_eq
assert_pure_kernel norm_canonicalKQLLinkActionSum4D_eq
assert_pure_kernel norm_canonicalKQLLinkSum_4d_le
assert_pure_kernel norm_canonicalKQLLinkActionSum4D_le
assert_pure_kernel factorial_le_minkowskiTwoOrderCount
assert_pure_kernel canonicalKQLLinkAction4DToMinkowskiTwoRatio_le
assert_pure_kernel canonicalKQLLinkSum_div_minkowskiTwoOrderCount_tendsto_zero
assert_pure_kernel canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero
assert_pure_kernel two_pow_quarter_sq_le_card_canonicalKQL
assert_pure_kernel two_pow_quarter_sq_le_card_canonicalThreeQL
assert_pure_kernel canonicalThreeQLLinkSum_neg_one
assert_pure_kernel norm_canonicalThreeQLLinkSum_neg_one
assert_pure_kernel witness_chain3_canonicalThreeQL_and_linkAction_ne_fullBD4
assert_pure_kernel witness_skipLink4_fullThreeLayer_not_canonicalThreeQL
assert_pure_kernel witness_small_canonicalThreeQL_polynomials
assert_pure_kernel witness_4d_linkAction_coupling
assert_pure_kernel negative_control_theta_zero_exceeds_pow

assert_statement_coupled mem_canonicalKQuasiLayerOrders
  [canonicalKQuasiLayerOrders, IsCanonicalKQuasiLayer]
assert_statement_coupled isOrderLink_iff_isLink
  [IsOrderLink, IsLink, TwoLayerOscillatingSum.finCausalSet]
assert_statement_coupled linkCount_eq_intervalCount_zero
  [linkCount, TwoLayerSuppression.intervalCount, TwoLayerOscillatingSum.finCausalSet]
assert_statement_coupled linkAction4D_eq_bdActionOfOrder_zero
  [linkAction4D, TwoLayerOscillatingSum.bdActionOfOrder]
assert_statement_coupled canonicalKQuasiLayerOrders_mono [canonicalKQuasiLayerOrders]
assert_statement_coupled canonicalKQuasiLayerOrders_one_eq_singleton
  [canonicalKQuasiLayerOrders, ThreeLayer.discreteOrder]
assert_statement_coupled canonicalKQuasiLayerOrders_two_eq_twoLayerOrders
  [canonicalKQuasiLayerOrders, TwoLayerOscillatingSum.twoLayerOrders]
assert_statement_coupled canonicalKQLLinkSum_two_eq_twoLayerWeightSum
  [canonicalKQLLinkSum, TwoLayerOscillatingSum.twoLayerWeightSum]
assert_statement_coupled canonicalKQLLinkSum_eq_closedForm
  [canonicalKQLLinkSum, canonicalKQLLinkClosedForm]
assert_statement_coupled canonicalKQLLinkClosedForm_one [canonicalKQLLinkClosedForm]
assert_statement_coupled canonicalKQLLinkClosedForm_three
  [canonicalKQLLinkClosedForm, canonicalThreeQLLinkClosedForm]
assert_statement_coupled norm_canonicalKQLLinkSum_le_pow [canonicalKQLLinkSum]
assert_statement_coupled canonicalKQLLinkActionSum4D_eq
  [canonicalKQLLinkActionSum4D, canonicalKQLLinkSum, TwoLayerSuppression.bdCoeff4,
   TwoLayerOscillatingSum.phaseWeight]
assert_statement_coupled norm_canonicalKQLLinkActionSum4D_eq
  [canonicalKQLLinkActionSum4D, canonicalKQLLinkSum, TwoLayerSuppression.bdCoeff4,
   TwoLayerOscillatingSum.phaseWeight]
assert_statement_coupled norm_canonicalKQLLinkSum_4d_le
  [canonicalKQLLinkSum, TwoLayerSuppression.bdCoeff4, TwoLayerOscillatingSum.phaseWeight]
assert_statement_coupled norm_canonicalKQLLinkActionSum4D_le
  [canonicalKQLLinkActionSum4D, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled factorial_le_minkowskiTwoOrderCount [ThreeLayer.minkowskiTwoOrderCount]
assert_statement_coupled canonicalKQLLinkAction4DToMinkowskiTwoRatio_le
  [canonicalKQLLinkAction4DToMinkowskiTwoRatio, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled canonicalKQLLinkSum_div_minkowskiTwoOrderCount_tendsto_zero
  [canonicalKQLLinkSumToMinkowskiTwoRatio, TwoLayerSuppression.bdCoeff4,
   TwoLayerOscillatingSum.phaseWeight]
assert_statement_coupled canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero
  [canonicalKQLLinkAction4DToMinkowskiTwoRatio, TwoLayerSuppression.bdCoeff4]
assert_statement_coupled two_pow_quarter_sq_le_card_canonicalKQL [canonicalKQuasiLayerOrders]
assert_statement_coupled two_pow_quarter_sq_le_card_canonicalThreeQL [canonicalKQuasiLayerOrders]
assert_statement_coupled canonicalThreeQLLinkSum_neg_one [canonicalKQLLinkSum]
assert_statement_coupled norm_canonicalThreeQLLinkSum_neg_one [canonicalKQLLinkSum]
assert_statement_coupled witness_chain3_canonicalThreeQL_and_linkAction_ne_fullBD4
  [ThreeLayer.HasThreeChain, IsCanonicalKQuasiLayer, chain3Order, linkCount, linkAction4D,
   TwoLayerSuppression.bdCoeff4, TwoLayerOscillatingSum.bdActionOfOrder]
assert_statement_coupled witness_skipLink4_fullThreeLayer_not_canonicalThreeQL
  [ThreeLayer.FullThreeLayer, skipLinkOrder4, canonicalRemSet, IsOrderLink,
   IsCanonicalKQuasiLayer]
assert_statement_coupled witness_small_canonicalThreeQL_polynomials
  [canonicalKQLLinkSum, canonicalKQuasiLayerOrders]
assert_statement_coupled witness_4d_linkAction_coupling
  [TwoLayerSuppression.bdCoeff4, canonicalKQLLinkActionSum4D, canonicalKQuasiLayerOrders]
assert_statement_coupled negative_control_theta_zero_exceeds_pow
  [TwoLayerSuppression.bdCoeff4, canonicalKQLLinkActionSum4D]

end PhysProof.Pregeometry.CanonicalKQuasiLayerLinkSum
