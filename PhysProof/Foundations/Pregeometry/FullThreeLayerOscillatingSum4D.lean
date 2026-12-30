import PhysProof.Foundations.Pregeometry.ThreeLayerOscillatingSum4D
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersSharp

/-! Full Three-Layer 4D BD Oscillating Sum — Labelled full 3-layer posets on Fin n (counted once): ‖∑ e^{iβS₄}‖/|Full₃| → 0 iff |cos(2β/√6)| < 1. Count suppression only; unlabelled orders and manifold dominance stay open. -/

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

theorem mem_fullThreeLayerFinset {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ fullThreeLayerFinset n ↔ ThreeLayer.FullThreeLayer P := by
  sorry

theorem card_fullThreeLayerFinset (n : ℕ) :
    (fullThreeLayerFinset n).card = ThreeLayer.threeLayerCount n := by
  sorry

theorem fullThreeLayerFinset_nonempty_iff (n : ℕ) :
    (fullThreeLayerFinset n).Nonempty ↔ 3 ≤ n := by
  sorry

theorem card_fullThreeLayerFinset_pos {n : ℕ} (hn : 3 ≤ n) :
    0 < (fullThreeLayerFinset n).card := by
  sorry

theorem fullLayeredOrdersOfPartition_pairwiseDisjoint (n : ℕ) :
    ((validThreeLayerPartitions n : Set (Fin n → Fin 3))).PairwiseDisjoint
      fullLayeredOrdersOfPartition := by
  sorry

theorem fullThreeLayerFinset_eq_disjiUnion (n : ℕ) :
    fullThreeLayerFinset n =
      (validThreeLayerPartitions n).disjiUnion fullLayeredOrdersOfPartition
        (fullLayeredOrdersOfPartition_pairwiseDisjoint n) := by
  sorry

theorem fullThreeLayerOscillatingSum4D_eq_sum_partitions (n maxK : ℕ) (β : ℝ) :
    fullThreeLayerOscillatingSum4D n maxK β =
      ∑ f ∈ validThreeLayerPartitions n, fullLayeredOscillatingSum4DOfPartition f maxK β := by
  sorry

theorem card_fullLayeredOrdersFinset {α : Type*} [Fintype α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) (hB : B.Nonempty) :
    (fullLayeredOrdersFinset A B C hAB hAC hBC).card =
      (2 ^ A.card - 1) ^ B.card * (2 ^ C.card - 1) ^ B.card := by
  sorry

theorem threeLayerCount_eq_sum_partitions (n : ℕ) :
    ThreeLayer.threeLayerCount n =
      ∑ f ∈ validThreeLayerPartitions n,
        (2 ^ (partBot f).card - 1) ^ (partMid f).card *
          (2 ^ (partTop f).card - 1) ^ (partMid f).card := by
  sorry

theorem card_nonFullLayeredOrdersFinset_le {α : Type*} [Fintype α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hcov : ∀ x : α, x ∈ A ∨ x ∈ B ∨ x ∈ C) (hB : B.Nonempty) :
    ((nonFullLayeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      (B.card : ℝ) * (1 / (2 : ℝ) ^ A.card + 1 / (2 : ℝ) ^ C.card) *
        (2 : ℝ) ^ (B.card * (A.card + C.card)) := by
  sorry

theorem norm_fullLayeredOscillatingSum4D_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    ‖fullLayeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ ≤
      (2 : ℝ) ^ (B.card * (A.card + C.card)) *
        (|Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
          threeLayerErrorPoly A.card B.card C.card * ((3 : ℝ) / 4) ^ B.card +
          (B.card : ℝ) * (1 / (2 : ℝ) ^ A.card + 1 / (2 : ℝ) ^ C.card)) := by
  sorry

theorem fullThreeLayerOscillatingSum4D_eq_three (n : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    fullThreeLayerOscillatingSum4D n maxK β = fullThreeLayerOscillatingSum4D n 3 β := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_eq_three (n : ℕ) {maxK : ℕ} (hK : 3 ≤ maxK) (β : ℝ) :
    fullThreeLayerOscillatingAvg4D n maxK β = fullThreeLayerOscillatingAvg4D n 3 β := by
  sorry

theorem bdActionOfOrder_4d_eq_int_mul_bdCoeff4 {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (maxK : ℕ) :
    ∃ M : ℤ, bdActionOfOrder P 4 maxK = (M : ℝ) * TwoLayerSuppression.bdCoeff4 := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_nonneg (n maxK : ℕ) (β : ℝ) :
    0 ≤ fullThreeLayerOscillatingAvg4D n maxK β := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_le_one (n maxK : ℕ) (β : ℝ) :
    fullThreeLayerOscillatingAvg4D n maxK β ≤ 1 := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_eventually_le_exp (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| < 1) :
    ∀ᶠ n in atTop, fullThreeLayerOscillatingAvg4D n maxK β ≤ ((39 : ℝ) / 40) ^ n := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_tendsto_zero (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| < 1) :
    Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n maxK β) atTop (𝓝 0) := by
  sorry

theorem abs_cos_half_bd4CouplingAngle_eq_one_iff (β : ℝ) :
    |Real.cos (bd4CouplingAngle β / 2)| = 1 ↔
      ∃ k : ℤ, bd4CouplingAngle β = (k : ℝ) * (2 * Real.pi) := by
  sorry

theorem fullThreeLayerOscillatingSum4D_eq_card_of_abs_cos_eq_one (n maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    fullThreeLayerOscillatingSum4D n maxK β = ((fullThreeLayerFinset n).card : ℂ) := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_eq_one_of_abs_cos_eq_one {n : ℕ} (hn : 3 ≤ n)
    (maxK : ℕ) {β : ℝ} (hβ : |Real.cos (bd4CouplingAngle β / 2)| = 1) :
    fullThreeLayerOscillatingAvg4D n maxK β = 1 := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_beta_zero {n : ℕ} (hn : 3 ≤ n) (maxK : ℕ) :
    fullThreeLayerOscillatingAvg4D n maxK 0 = 1 := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_tendsto_zero_iff (maxK : ℕ) (β : ℝ) :
    Tendsto (fun n : ℕ => fullThreeLayerOscillatingAvg4D n maxK β) atTop (𝓝 0) ↔
      |Real.cos (bd4CouplingAngle β / 2)| < 1 := by
  sorry

theorem fullThreeLayerOscillatingAvg4D_dichotomy (maxK : ℕ) (β : ℝ) :
    (∀ᶠ n in atTop, fullThreeLayerOscillatingAvg4D n maxK β ≤ ((39 : ℝ) / 40) ^ n) ∨
      (∀ n, 3 ≤ n → fullThreeLayerOscillatingAvg4D n maxK β = 1) := by
  sorry

theorem fullThreeLayerFinset_three_card :
    (fullThreeLayerFinset 3).card = 6 ∧ ThreeLayer.threeLayerCount 3 = 6 := by
  sorry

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
  sorry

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
  sorry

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

end PhysProof.Pregeometry.FullThreeLayerOscillatingSum4D
