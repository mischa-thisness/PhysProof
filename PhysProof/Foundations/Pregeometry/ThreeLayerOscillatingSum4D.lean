import PhysProof.Foundations.Pregeometry.BenincasaDowkerFourDimensionalCoefficients
import PhysProof.Foundations.Pregeometry.TwoLayerSuppression
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Three-Layer 4D BD Oscillating Sum — On fixed disjoint layers `a,b,c`, `‖∑ e^{iβS₄}‖ / 2^{b(a+c)} ≤ |cos(θ/2)|^{b(a+c)} + poly(a,b,c)(3/4)^b` for `θ=4β/√6`. Fixed-layer suppression vs count only; not manifold dominance. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.ThreeLayerOscillatingSum4D

open PhysProof.Pregeometry

open Classical in
@[instance_reducible]
def finCausalSet {α : Type*} [Fintype α] (P : PartialOrder α) : CausalSet α :=
  { toPartialOrder := P
    toLocallyFiniteOrder :=
      @LocallyFiniteOrder.ofIcc α P inferInstance
        (fun x y => Finset.univ.filter fun z => P.le x z ∧ P.le z y)
        (fun x y z => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    countable := Finite.to_countable }

def intervalCountOfOrder {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (k : ℕ) : ℕ :=
  @TwoLayerSuppression.intervalCount α (finCausalSet P) inferInstance inferInstance
    (fun x y => Classical.propDecidable (P.le x y)) k

def bdActionOfOrder {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (d maxK : ℕ) : ℝ :=
  @benincasaDowkerAction α (finCausalSet P) inferInstance inferInstance
    (fun x y => Classical.propDecidable (P.le x y)) d maxK

open Classical in
def commonIntermediaries {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (x y : α) : Finset α :=
  @openCausalInterval α (finCausalSet P) inferInstance inferInstance
    (fun u v => Classical.propDecidable (P.le u v)) x y

open Classical in
def layeredOrdersFinset {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Finset (PartialOrder α) :=
  haveI : Finite (PartialOrder α) := ThreeLayer.finite_partialOrder
  (Set.toFinite (ThreeLayer.layeredOrders A B C hAB hAC hBC)).toFinset

def bd4CouplingAngle (β : ℝ) : ℝ :=
  β * TwoLayerSuppression.bdCoeff4

def layeredOscillatingSum4D {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) : ℂ :=
  ∑ P ∈ layeredOrdersFinset A B C hAB hAC hBC,
    Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))

def layeredOscillatingAvg4D {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) : ℝ :=
  ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
    ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ)

open Classical in
def adjacentLayerLinkCount {α : Type*} [Fintype α]
    (A B C : Finset α) (P : PartialOrder α) : ℕ :=
  ((A ×ˢ B).filter fun p => P.lt p.1 p.2).card +
    ((B ×ˢ C).filter fun p => P.lt p.1 p.2).card

def layeredPureLinkSum4D {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (β : ℝ) : ℂ :=
  ∑ P ∈ layeredOrdersFinset A B C hAB hAC hBC,
    Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
      ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))

def HasFewIntermediaries {α : Type*} [Fintype α] [DecidableEq α]
    (A C : Finset α) (P : PartialOrder α) : Prop :=
  ∃ x ∈ A, ∃ y ∈ C, (commonIntermediaries P x y).card < 4

open Classical in
def pairFewIntermediariesOrders {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (x y : α) : Finset (PartialOrder α) :=
  (layeredOrdersFinset A B C hAB hAC hBC).filter fun P => (commonIntermediaries P x y).card < 4

open Classical in
def rareBadLayeredOrders {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    Finset (PartialOrder α) :=
  (layeredOrdersFinset A B C hAB hAC hBC).filter (HasFewIntermediaries A C)

def fewIntermediariesPoly (b : ℕ) : ℝ :=
  ∑ k ∈ Finset.range 4, (Nat.choose b k : ℝ) * ((1 : ℝ) / 3) ^ k

def fewIntermediariesCubic (b : ℕ) : ℝ :=
  1 + (b : ℝ) / 3 + (b : ℝ) ^ 2 / 18 + (b : ℝ) ^ 3 / 162

def threeLayerErrorPoly (a b c : ℕ) : ℝ :=
  2 * (a : ℝ) * (c : ℝ) * fewIntermediariesCubic b

def stdBotLayer (a b c : ℕ) : Finset (Fin (a + b + c)) :=
  Finset.univ.filter fun i : Fin (a + b + c) => i.val < a

def stdMidLayer (a b c : ℕ) : Finset (Fin (a + b + c)) :=
  Finset.univ.filter fun i : Fin (a + b + c) => a ≤ i.val ∧ i.val < a + b

def stdTopLayer (a b c : ℕ) : Finset (Fin (a + b + c)) :=
  Finset.univ.filter fun i : Fin (a + b + c) => a + b ≤ i.val

theorem stdLayers_disjoint (a b c : ℕ) :
    Disjoint (stdBotLayer a b c) (stdMidLayer a b c) ∧
    Disjoint (stdBotLayer a b c) (stdTopLayer a b c) ∧
    Disjoint (stdMidLayer a b c) (stdTopLayer a b c) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [Finset.disjoint_left] <;>
    intro x h1 h2 <;> simp only [stdBotLayer, stdMidLayer, stdTopLayer, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2 <;> omega

def stdLayeredOrders (a b c : ℕ) : Finset (PartialOrder (Fin (a + b + c))) :=
  layeredOrdersFinset (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2

def stdLayeredOscillatingSum4D (a b c maxK : ℕ) (β : ℝ) : ℂ :=
  layeredOscillatingSum4D (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2
    maxK β

def stdLayeredOscillatingAvg4D (a b c maxK : ℕ) (β : ℝ) : ℝ :=
  layeredOscillatingAvg4D (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2
    maxK β

def krLayeredOscillatingAvg4D (n maxK : ℕ) (β : ℝ) : ℝ :=
  layeredOscillatingAvg4D
    (TwoLayerSuppression.krBotLayer n)
    (TwoLayerSuppression.krMidLayer n)
    (TwoLayerSuppression.krTopLayer n)
    (TwoLayerSuppression.krLayers_disjoint n).1
    (TwoLayerSuppression.krLayers_disjoint n).2.1
    (TwoLayerSuppression.krLayers_disjoint n).2.2
    maxK β

@[instance_reducible]
def completeThreeLayerOrder (a b c : ℕ) : PartialOrder (Fin (a + b + c)) :=
  ThreeLayer.layeredOrder (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2
    (fun _ _ => True) (fun _ _ => True)

theorem stdLayers_card (a b c : ℕ) :
    (stdBotLayer a b c).card = a ∧
    (stdMidLayer a b c).card = b ∧
    (stdTopLayer a b c).card = c ∧
    stdBotLayer a b c ∪ stdMidLayer a b c ∪ stdTopLayer a b c = Finset.univ := by
  have hbot : (stdBotLayer a b c).card = a := by
    have hbij : (stdBotLayer a b c).card = (Finset.univ : Finset (Fin a)).card := by
      refine Finset.card_bij (fun i hi => ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x _ y _ h => Fin.ext (by simpa using congrArg Fin.val h))
        (fun j _ => ⟨⟨j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, rfl⟩)
    simpa [Fintype.card_fin] using hbij
  have hmid : (stdMidLayer a b c).card = b := by
    have hbij : (stdMidLayer a b c).card = (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_bij
        (fun i hi => ⟨i.val - a, by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => by
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have hv : x.val - a = y.val - a := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨a + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using hbij
  have htop : (stdTopLayer a b c).card = c := by
    have hbij : (stdTopLayer a b c).card = (Finset.univ : Finset (Fin c)).card := by
      refine Finset.card_bij
        (fun i hi => ⟨i.val - (a + b), by have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun x hx y hy h => by
          have hx' := (Finset.mem_filter.mp hx).2
          have hy' := (Finset.mem_filter.mp hy).2
          have hv : x.val - (a + b) = y.val - (a + b) := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega))
        (fun j _ => ⟨⟨a + b + j.val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, Fin.ext (by simp)⟩)
    simpa [Fintype.card_fin] using hbij
  have huniv : stdBotLayer a b c ∪ stdMidLayer a b c ∪ stdTopLayer a b c = Finset.univ := by
    ext i
    simp only [stdBotLayer, stdMidLayer, stdTopLayer, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    omega
  exact ⟨hbot, hmid, htop, huniv⟩

theorem mem_layeredOrdersFinset {α : Type*} [Fintype α]
    {A B C : Finset α} {hAB : Disjoint A B} {hAC : Disjoint A C} {hBC : Disjoint B C}
    {P : PartialOrder α} :
    P ∈ layeredOrdersFinset A B C hAB hAC hBC ↔
      P ∈ ThreeLayer.layeredOrders A B C hAB hAC hBC := by
  unfold layeredOrdersFinset
  exact Set.Finite.mem_toFinset _

theorem card_layeredOrdersFinset_eq_ncard {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (layeredOrdersFinset A B C hAB hAC hBC).card =
      (ThreeLayer.layeredOrders A B C hAB hAC hBC).ncard := by
  have : Finite (PartialOrder α) := ThreeLayer.finite_partialOrder
  unfold layeredOrdersFinset
  exact (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm

theorem card_layeredOrdersFinset {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (layeredOrdersFinset A B C hAB hAC hBC).card = 2 ^ (B.card * (A.card + C.card)) := by
  rw [card_layeredOrdersFinset_eq_ncard, ThreeLayer.layeredOrders_ncard]

theorem card_layeredOrdersFinset_pos {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    0 < (layeredOrdersFinset A B C hAB hAC hBC).card := by
  rw [card_layeredOrdersFinset]
  exact Nat.two_pow_pos _

private theorem bdCoefficient_four_values_bdCoeff4 :
    bdCoefficient 4 0 = -TwoLayerSuppression.bdCoeff4 ∧
    bdCoefficient 4 1 = 9 * TwoLayerSuppression.bdCoeff4 ∧
    bdCoefficient 4 2 = -(16 * TwoLayerSuppression.bdCoeff4) ∧
    bdCoefficient 4 3 = 8 * TwoLayerSuppression.bdCoeff4 ∧
    ∀ k, 4 ≤ k → bdCoefficient 4 k = 0 := by
  simpa [TwoLayerSuppression.bdCoeff4] using
    BenincasaDowkerFourDimensional.bdCoefficient_four_values

theorem bdActionOfOrder_4d_full {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) {maxK : ℕ} (hK : 3 ≤ maxK) :
    bdActionOfOrder P 4 maxK =
      TwoLayerSuppression.bdCoeff4 *
        ((Fintype.card α : ℝ)
          - (intervalCountOfOrder P 0 : ℝ)
          + 9 * (intervalCountOfOrder P 1 : ℝ)
          - 16 * (intervalCountOfOrder P 2 : ℝ)
          + 8 * (intervalCountOfOrder P 3 : ℝ)) := by
  unfold bdActionOfOrder intervalCountOfOrder
  rw [@TwoLayerSuppression.benincasaDowkerAction_eq_sum_intervalCount α (finCausalSet P)
    inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) 4 maxK]
  obtain ⟨h0, h1, h2, h3, h4⟩ := bdCoefficient_four_values_bdCoeff4
  have hsub : Finset.range 4 ⊆ Finset.range (maxK + 1) := Finset.range_mono (by omega)
  have hsum : (∑ k ∈ Finset.range (maxK + 1),
      bdCoefficient 4 k *
        (@TwoLayerSuppression.intervalCount α (finCausalSet P) inferInstance inferInstance
          (fun x y => Classical.propDecidable (P.le x y)) k : ℝ)) =
      ∑ k ∈ Finset.range 4,
        bdCoefficient 4 k *
          (@TwoLayerSuppression.intervalCount α (finCausalSet P) inferInstance inferInstance
            (fun x y => Classical.propDecidable (P.le x y)) k : ℝ) := by
    symm
    refine Finset.sum_subset hsub fun k _ hk => ?_
    have hk4 : 4 ≤ k := Nat.le_of_not_lt (by simpa [Finset.mem_range] using hk)
    rw [h4 k hk4, zero_mul]
  rw [hsum, TwoLayerSuppression.bdElementCoefficient_four]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [h0, h1, h2, h3]
  ring

theorem bdActionOfOrder_4d_eq_three {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) {maxK : ℕ} (hK : 3 ≤ maxK) :
    bdActionOfOrder P 4 maxK = bdActionOfOrder P 4 3 := by
  rw [bdActionOfOrder_4d_full P hK, bdActionOfOrder_4d_full P le_rfl]

private theorem mem_commonIntermediaries_iff {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (x y z : α) :
    z ∈ commonIntermediaries P x y ↔ P.lt x z ∧ P.lt z y := by
  let _ : PartialOrder α := P
  unfold commonIntermediaries openCausalInterval causalInterval
  simp only [Finset.mem_filter, Finset.mem_Icc]
  change (P.le x z ∧ P.le z y) ∧ z ≠ x ∧ z ≠ y ↔ P.lt x z ∧ P.lt z y
  constructor
  · rintro ⟨⟨hxz, hzy⟩, hzx, hzyne⟩
    exact ⟨lt_of_le_of_ne hxz hzx.symm, lt_of_le_of_ne hzy hzyne⟩
  · rintro ⟨hxz, hzy⟩
    exact ⟨⟨hxz.le, hzy.le⟩, hxz.ne', hzy.ne⟩

theorem commonIntermediaries_layeredOrder_bot_mid {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) (x : α) {y : α} (hy : y ∈ B) :
    commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y = ∅ := by
  ext z
  rw [mem_commonIntermediaries_iff, ThreeLayer.layeredOrder_lt, ThreeLayer.layeredOrder_lt]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨hxz, hzy⟩
  rcases hzy with ⟨hzA, -, -⟩ | ⟨-, hyC, -⟩ | ⟨-, hyC⟩
  · rcases hxz with ⟨-, hzB, -⟩ | ⟨-, hzC, -⟩ | ⟨-, hzC⟩
    · exact Finset.disjoint_left.mp hAB hzA hzB
    · exact Finset.disjoint_left.mp hAC hzA hzC
    · exact Finset.disjoint_left.mp hAC hzA hzC
  · exact Finset.disjoint_left.mp hBC hy hyC
  · exact Finset.disjoint_left.mp hBC hy hyC

theorem commonIntermediaries_layeredOrder_mid_top {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) {x : α} (hx : x ∈ B) (y : α) :
    commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y = ∅ := by
  ext z
  rw [mem_commonIntermediaries_iff, ThreeLayer.layeredOrder_lt, ThreeLayer.layeredOrder_lt]
  simp only [Finset.notMem_empty, iff_false]
  rintro ⟨hxz, hzy⟩
  rcases hxz with ⟨hxA, -, -⟩ | ⟨-, hzC, -⟩ | ⟨hxA, -⟩
  · exact Finset.disjoint_left.mp hAB hxA hx
  · rcases hzy with ⟨hzA, -, -⟩ | ⟨hzB, -, -⟩ | ⟨hzA, -⟩
    · exact Finset.disjoint_left.mp hAC hzA hzC
    · exact Finset.disjoint_left.mp hBC hzB hzC
    · exact Finset.disjoint_left.mp hAC hzA hzC
  · exact Finset.disjoint_left.mp hAB hxA hx

theorem mem_commonIntermediaries_layeredOrder_bot_top {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) {x y : α} (hx : x ∈ A) (hy : y ∈ C) (v : α) :
    v ∈ commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y ↔
      v ∈ B ∧ R x v ∧ S v y := by
  rw [mem_commonIntermediaries_iff, ThreeLayer.layeredOrder_lt, ThreeLayer.layeredOrder_lt]
  constructor
  · rintro ⟨hxv, hvy⟩
    rcases hxv with ⟨-, hvB, hRxv⟩ | ⟨hxB, -, -⟩ | ⟨-, hvC⟩
    · rcases hvy with ⟨-, hyB, -⟩ | ⟨-, -, hSvy⟩ | ⟨hvA, -⟩
      · exact absurd hyB (Finset.disjoint_right.mp hBC hy)
      · exact ⟨hvB, hRxv, hSvy⟩
      · exact absurd hvB (Finset.disjoint_left.mp hAB hvA)
    · exact absurd hxB (Finset.disjoint_left.mp hAB hx)
    · rcases hvy with ⟨hvA, -, -⟩ | ⟨hvB, -, -⟩ | ⟨hvA, -⟩
      · exact absurd hvC (Finset.disjoint_left.mp hAC hvA)
      · exact absurd hvC (Finset.disjoint_left.mp hBC hvB)
      · exact absurd hvC (Finset.disjoint_left.mp hAC hvA)
  · rintro ⟨hvB, hRxv, hSvy⟩
    exact ⟨Or.inl ⟨hx, hvB, hRxv⟩, Or.inr (Or.inl ⟨hvB, hy, hSvy⟩)⟩

theorem bdActionOfOrder_4d_of_not_hasFewIntermediaries {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} {hAB : Disjoint A B} {hAC : Disjoint A C} {hBC : Disjoint B C}
    {P : PartialOrder α} (hP : P ∈ layeredOrdersFinset A B C hAB hAC hBC)
    (hgood : ¬ HasFewIntermediaries A C P) (maxK : ℕ) :
    bdActionOfOrder P 4 maxK =
      TwoLayerSuppression.bdCoeff4 *
        ((Fintype.card α : ℝ) - (adjacentLayerLinkCount A B C P : ℝ)) := by
  classical
  obtain ⟨R, S, rfl⟩ := mem_layeredOrdersFinset.mp hP
  let P := ThreeLayer.layeredOrder A B C hAB hAC hBC R S
  obtain ⟨h0, -, -, -, h4⟩ := bdCoefficient_four_values_bdCoeff4
  have hterm : ∀ x y : α,
      (if P.le x y ∧ x ≠ y then
        ∑ k ∈ Finset.range (maxK + 1),
          bdCoefficient 4 k *
            (@orderIntervalCount α (finCausalSet P) inferInstance inferInstance
              (fun u v => Classical.propDecidable (P.le u v)) x y k : ℝ)
      else 0) =
      if ((x, y) ∈ A ×ˢ B ∧ P.lt x y) ∨ ((x, y) ∈ B ×ˢ C ∧ P.lt x y) then
        -TwoLayerSuppression.bdCoeff4
      else 0 := by
    intro x y
    have hlt_iff : (P.le x y ∧ x ≠ y) ↔ P.lt x y := (@lt_iff_le_and_ne _ P x y).symm
    by_cases hlt : P.lt x y
    · rw [ite_eq_left (hlt_iff.mpr hlt)]
      have hrel : ThreeLayer.LayerRel A B C R S x y :=
        (ThreeLayer.layeredOrder_lt hAB hAC hBC R S x y).mp hlt
      rcases hrel with ⟨hxA, hyB, _⟩ | ⟨hxB, hyC, _⟩ | ⟨hxA, hyC⟩
      · have hcond : ((x, y) ∈ A ×ˢ B ∧ P.lt x y) ∨ ((x, y) ∈ B ×ˢ C ∧ P.lt x y) :=
          Or.inl ⟨Finset.mem_product.mpr ⟨hxA, hyB⟩, hlt⟩
        rw [ite_eq_left hcond]
        have hemp : commonIntermediaries P x y = ∅ :=
          commonIntermediaries_layeredOrder_bot_mid hAB hAC hBC R S x hyB
        rw [Finset.sum_eq_single 0]
        · unfold orderIntervalCount
          change bdCoefficient 4 0 *
            ((if (commonIntermediaries P x y).card = 0 then 1 else 0 : ℕ) : ℝ) = _
          rw [hemp, Finset.card_empty, ite_eq_left rfl, Nat.cast_one, mul_one, h0]
        · intro k _ hk0
          unfold orderIntervalCount
          change bdCoefficient 4 k *
            ((if (commonIntermediaries P x y).card = k then 1 else 0 : ℕ) : ℝ) = 0
          rw [hemp, Finset.card_empty, ite_eq_right (Ne.symm hk0), Nat.cast_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ maxK)) hmem
      · have hcond : ((x, y) ∈ A ×ˢ B ∧ P.lt x y) ∨ ((x, y) ∈ B ×ˢ C ∧ P.lt x y) :=
          Or.inr ⟨Finset.mem_product.mpr ⟨hxB, hyC⟩, hlt⟩
        rw [ite_eq_left hcond]
        have hemp : commonIntermediaries P x y = ∅ :=
          commonIntermediaries_layeredOrder_mid_top hAB hAC hBC R S hxB y
        rw [Finset.sum_eq_single 0]
        · unfold orderIntervalCount
          change bdCoefficient 4 0 *
            ((if (commonIntermediaries P x y).card = 0 then 1 else 0 : ℕ) : ℝ) = _
          rw [hemp, Finset.card_empty, ite_eq_left rfl, Nat.cast_one, mul_one, h0]
        · intro k _ hk0
          unfold orderIntervalCount
          change bdCoefficient 4 k *
            ((if (commonIntermediaries P x y).card = k then 1 else 0 : ℕ) : ℝ) = 0
          rw [hemp, Finset.card_empty, ite_eq_right (Ne.symm hk0), Nat.cast_zero, mul_zero]
        · intro hmem
          exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ maxK)) hmem
      · have hcond : ¬ (((x, y) ∈ A ×ˢ B ∧ P.lt x y) ∨ ((x, y) ∈ B ×ˢ C ∧ P.lt x y)) := by
          rintro (⟨hmem, -⟩ | ⟨hmem, -⟩)
          · exact Finset.disjoint_left.mp hBC (Finset.mem_product.mp hmem).2 hyC
          · exact Finset.disjoint_left.mp hAB hxA (Finset.mem_product.mp hmem).1
        rw [ite_eq_right hcond]
        have hge4 : 4 ≤ (commonIntermediaries P x y).card := by
          by_contra hlt4
          exact hgood ⟨x, hxA, y, hyC, Nat.lt_of_not_ge hlt4⟩
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk4 : 4 ≤ k
        · rw [h4 k hk4, zero_mul]
        · unfold orderIntervalCount
          change bdCoefficient 4 k *
            ((if (commonIntermediaries P x y).card = k then 1 else 0 : ℕ) : ℝ) = 0
          have hne : (commonIntermediaries P x y).card ≠ k := by omega
          rw [ite_eq_right hne, Nat.cast_zero, mul_zero]
    · have hcond : ¬ (((x, y) ∈ A ×ˢ B ∧ P.lt x y) ∨ ((x, y) ∈ B ×ˢ C ∧ P.lt x y)) := by
        rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact hlt h
      rw [ite_eq_right (fun h => hlt (hlt_iff.mp h)), ite_eq_right hcond]
  unfold bdActionOfOrder benincasaDowkerAction
  change bdElementCoefficient 4 * (Fintype.card α : ℝ) +
    (∑ x : α, ∑ y : α,
      if P.le x y ∧ x ≠ y then
        ∑ k ∈ Finset.range (maxK + 1),
          bdCoefficient 4 k *
            (@orderIntervalCount α (finCausalSet P) inferInstance inferInstance
              (fun u v => Classical.propDecidable (P.le u v)) x y k : ℝ)
      else 0) = _
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type (f := fun p : α × α =>
      if (p ∈ A ×ˢ B ∧ P.lt p.1 p.2) ∨ (p ∈ B ×ˢ C ∧ P.lt p.1 p.2) then
        -TwoLayerSuppression.bdCoeff4
      else 0)]
  have hdisj : Disjoint ((A ×ˢ B).filter fun p => P.lt p.1 p.2)
      ((B ×ˢ C).filter fun p => P.lt p.1 p.2) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp (Finset.mem_filter.mp h1).1).1
      (Finset.mem_product.mp (Finset.mem_filter.mp h2).1).1
  have hsum_eq : (∑ p : α × α,
      if (p ∈ A ×ˢ B ∧ P.lt p.1 p.2) ∨ (p ∈ B ×ˢ C ∧ P.lt p.1 p.2) then
        -TwoLayerSuppression.bdCoeff4
      else 0) =
      -((adjacentLayerLinkCount A B C P : ℝ) * TwoLayerSuppression.bdCoeff4) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hfil : Finset.univ.filter (fun p : α × α =>
        (p ∈ A ×ˢ B ∧ P.lt p.1 p.2) ∨ (p ∈ B ×ˢ C ∧ P.lt p.1 p.2)) =
        ((A ×ˢ B).filter fun p => P.lt p.1 p.2) ∪ ((B ×ˢ C).filter fun p => P.lt p.1 p.2) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [hfil, Finset.card_union_of_disjoint hdisj]
    unfold adjacentLayerLinkCount
    push_cast
    ring
  rw [hsum_eq, TwoLayerSuppression.bdElementCoefficient_four]
  ring

private theorem exp_neg_I_mul_eq_cos_sub_sin (θ : ℝ) :
    Complex.exp (-(Complex.I * (θ : ℂ))) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
  have heq : -(Complex.I * (θ : ℂ)) = ((-θ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [heq, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem norm_one_add_exp_neg_I_mul (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 2 * |Real.cos (θ / 2)| := by
  have hsq : ‖(1 : ℂ) + Complex.exp (-(Complex.I * (θ : ℂ)))‖ ^ 2 =
      (2 * |Real.cos (θ / 2)|) ^ 2 := by
    rw [exp_neg_I_mul_eq_cos_sub_sin, Complex.sq_norm, Complex.normSq_apply]
    have hre : (1 + ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)).re = 1 + Real.cos θ := by
      simp only [Complex.add_re, Complex.one_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.ofReal_im, Complex.I_im]
      ring
    have him : (1 + ((Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I)).im = -Real.sin θ := by
      simp only [Complex.add_im, Complex.one_im, Complex.sub_im, Complex.ofReal_im, Complex.mul_im,
        Complex.ofReal_re, Complex.I_re, Complex.I_im]
      ring
    rw [hre, him]
    have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ by ring] at h
    have habs : |Real.cos (θ / 2)| ^ 2 = Real.cos (θ / 2) ^ 2 := sq_abs _
    nlinarith [Real.sin_sq_add_cos_sq θ]
  have hnn1 : 0 ≤ ‖(1 : ℂ) + Complex.exp (-(Complex.I * (θ : ℂ)))‖ := norm_nonneg _
  have hnn2 : 0 ≤ 2 * |Real.cos (θ / 2)| := by positivity
  nlinarith

@[instance_reducible]
private def edgeSetToLayeredOrder {α : Type*}
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (E : Finset (α × α)) : PartialOrder α :=
  ThreeLayer.layeredOrder A B C hAB hAC hBC (fun x y => (x, y) ∈ E) (fun x y => (x, y) ∈ E)

private theorem edgeSetToLayeredOrder_mem {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (E : Finset (α × α)) :
    edgeSetToLayeredOrder A B C hAB hAC hBC E ∈ layeredOrdersFinset A B C hAB hAC hBC :=
  mem_layeredOrdersFinset.mpr ⟨_, _, rfl⟩

private theorem edgeSetToLayeredOrder_inj {α : Type*} [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∀ E₁ ∈ (A ×ˢ B ∪ B ×ˢ C).powerset, ∀ E₂ ∈ (A ×ˢ B ∪ B ×ˢ C).powerset,
      edgeSetToLayeredOrder A B C hAB hAC hBC E₁ =
        edgeSetToLayeredOrder A B C hAB hAC hBC E₂ → E₁ = E₂ := by
  intro E₁ hE₁ E₂ hE₂ heq
  have h1 : E₁ ⊆ A ×ˢ B ∪ B ×ˢ C := Finset.mem_powerset.mp hE₁
  have h2 : E₂ ⊆ A ×ˢ B ∪ B ×ˢ C := Finset.mem_powerset.mp hE₂
  obtain ⟨hAB', hBC'⟩ := (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mp heq
  have hiff : ∀ p ∈ A ×ˢ B ∪ B ×ˢ C, p ∈ E₁ ↔ p ∈ E₂ := by
    rintro ⟨x, y⟩ hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact hAB' x (Finset.mem_product.mp hp).1 y (Finset.mem_product.mp hp).2
    · exact hBC' x (Finset.mem_product.mp hp).1 y (Finset.mem_product.mp hp).2
  ext p
  exact ⟨fun hp => (hiff p (h1 hp)).mp hp, fun hp => (hiff p (h2 hp)).mpr hp⟩

private theorem edgeSetToLayeredOrder_surj {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    ∀ P ∈ layeredOrdersFinset A B C hAB hAC hBC,
      ∃ E ∈ (A ×ˢ B ∪ B ×ˢ C).powerset, edgeSetToLayeredOrder A B C hAB hAC hBC E = P := by
  classical
  intro P hP
  obtain ⟨R, S, rfl⟩ := mem_layeredOrdersFinset.mp hP
  let T : Finset (α × α) := A ×ˢ B ∪ B ×ˢ C
  refine ⟨T.filter (fun p => (p.1 ∈ A ∧ R p.1 p.2) ∨ (p.1 ∈ B ∧ S p.1 p.2)),
    Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
  refine (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC _ _ _ _).mpr ⟨fun a ha b hb => ?_,
    fun b hb c hc => ?_⟩
  · simp [T, ha, hb, Finset.disjoint_left.mp hAB ha]
  · simp [T, hb, hc, Finset.disjoint_right.mp hAB hb]

private theorem adjacentLayerLinkCount_edgeSetToLayeredOrder {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {E : Finset (α × α)} (hE : E ∈ (A ×ˢ B ∪ B ×ˢ C).powerset) :
    adjacentLayerLinkCount A B C (edgeSetToLayeredOrder A B C hAB hAC hBC E) = E.card := by
  classical
  have hsub : E ⊆ A ×ˢ B ∪ B ×ˢ C := Finset.mem_powerset.mp hE
  have h1 : ((A ×ˢ B).filter fun p =>
      (edgeSetToLayeredOrder A B C hAB hAC hBC E).lt p.1 p.2) = E ∩ (A ×ˢ B) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hlt⟩
      exact ⟨(ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ hx hy).mp hlt, hx, hy⟩
    · rintro ⟨hxy, hx, hy⟩
      exact ⟨⟨hx, hy⟩, (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ hx hy).mpr hxy⟩
  have h2 : ((B ×ˢ C).filter fun p =>
      (edgeSetToLayeredOrder A B C hAB hAC hBC E).lt p.1 p.2) = E ∩ (B ×ˢ C) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_inter, Finset.mem_product]
    constructor
    · rintro ⟨⟨hx, hy⟩, hlt⟩
      exact ⟨(ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hx hy).mp hlt, hx, hy⟩
    · rintro ⟨hxy, hx, hy⟩
      exact ⟨⟨hx, hy⟩, (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hx hy).mpr hxy⟩
  have hdisj : Disjoint (E ∩ (A ×ˢ B)) (E ∩ (B ×ˢ C)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact Finset.disjoint_left.mp hAB
      (Finset.mem_product.mp (Finset.mem_inter.mp hp1).2).1
      (Finset.mem_product.mp (Finset.mem_inter.mp hp2).2).1
  unfold adjacentLayerLinkCount
  rw [h1, h2, ← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left,
    Finset.inter_eq_left.mpr hsub]

private theorem sum_powerset_pow_card {γ : Type*} (D : Finset γ) (z : ℂ) :
    ∑ S ∈ D.powerset, z ^ S.card = (1 + z) ^ D.card := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | insert a D ha ih =>
    have hdisj : Disjoint D.powerset (D.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      intro S hS1 hS2
      obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hS2
      exact ha (Finset.mem_powerset.mp hS1 (Finset.mem_insert_self a T))
    have hinj : Set.InjOn (insert a) (D.powerset : Set (Finset γ)) := by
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

theorem layeredPureLinkSum4D_eq {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (β : ℝ) :
    layeredPureLinkSum4D A B C hAB hAC hBC β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        ((1 : ℂ) + Complex.exp (-(Complex.I * (bd4CouplingAngle β : ℂ)))) ^
          (B.card * (A.card + C.card)) := by
  classical
  let T : Finset (α × α) := A ×ˢ B ∪ B ×ˢ C
  have hdisjT : Disjoint (A ×ˢ B) (B ×ˢ C) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hcardT : T.card = B.card * (A.card + C.card) := by
    rw [Finset.card_union_of_disjoint hdisjT, Finset.card_product, Finset.card_product]
    ring
  have hbij : layeredPureLinkSum4D A B C hAB hAC hBC β =
      ∑ E ∈ T.powerset,
        Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
          (Complex.exp (-(Complex.I * (bd4CouplingAngle β : ℂ)))) ^ E.card := by
    unfold layeredPureLinkSum4D
    symm
    refine Finset.sum_bij (fun E _ => edgeSetToLayeredOrder A B C hAB hAC hBC E)
      (fun E _ => edgeSetToLayeredOrder_mem A B C hAB hAC hBC E)
      (edgeSetToLayeredOrder_inj A B C hAB hAC hBC)
      (fun P hP => by
        obtain ⟨E, hE, rfl⟩ := edgeSetToLayeredOrder_surj A B C hAB hAC hBC P hP
        exact ⟨E, hE, rfl⟩)
      (fun E hE => ?_)
    rw [adjacentLayerLinkCount_edgeSetToLayeredOrder A B C hAB hAC hBC hE,
      ← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1
    ring
  rw [hbij, ← Finset.mul_sum, sum_powerset_pow_card, hcardT]

theorem norm_layeredPureLinkSum4D_div_card {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (β : ℝ) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredPureLinkSum4D A B C hAB hAC hBC β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) := by
  have hpos : (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) :=
    Nat.cast_pos.mpr (card_layeredOrdersFinset_pos A B C hAB hAC hBC)
  refine ⟨hpos, ?_⟩
  rw [layeredPureLinkSum4D_eq, card_layeredOrdersFinset, norm_mul, norm_pow]
  have hunit : ‖Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ))‖ = 1 := by
    have heq : Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ) =
        ((bd4CouplingAngle β * (Fintype.card α : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  rw [hunit, one_mul, norm_one_add_exp_neg_I_mul, Nat.cast_pow, Nat.cast_ofNat, ← div_pow]
  congr 1
  ring

private theorem card_disjoint_pairs_powerset {γ : Type*} [DecidableEq γ] (D : Finset γ) :
    ((D.powerset ×ˢ D.powerset).filter fun p => Disjoint p.1 p.2).card = 3 ^ D.card := by
  induction D using Finset.induction_on with
  | empty =>
    have hfil : ((∅ : Finset γ).powerset ×ˢ (∅ : Finset γ).powerset).filter
        (fun p => Disjoint p.1 p.2) = {(∅, ∅)} := by
      ext ⟨s, t⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.powerset_empty,
        Finset.mem_singleton, Prod.mk.injEq]
      exact ⟨fun h => h.1, fun ⟨hs, ht⟩ =>
        ⟨⟨hs, ht⟩, by rw [hs]; exact Finset.disjoint_empty_left _⟩⟩
    rw [hfil, Finset.card_singleton, Finset.card_empty, pow_zero]
  | insert a D ha ih =>
    let F := (D.powerset ×ˢ D.powerset).filter fun p => Disjoint p.1 p.2
    let F' := ((insert a D).powerset ×ˢ (insert a D).powerset).filter fun p => Disjoint p.1 p.2
    let f1 : Finset γ × Finset γ → Finset γ × Finset γ := fun p => (insert a p.1, p.2)
    let f2 : Finset γ × Finset γ → Finset γ × Finset γ := fun p => (p.1, insert a p.2)
    have hnot : ∀ p ∈ F, a ∉ p.1 ∧ a ∉ p.2 := by
      intro p hp
      have hm := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      exact ⟨fun h => ha (Finset.mem_powerset.mp hm.1 h),
        fun h => ha (Finset.mem_powerset.mp hm.2 h)⟩
    have hunion : F' = F ∪ F.image f1 ∪ F.image f2 := by
      ext ⟨s, t⟩
      simp only [F', F, f1, f2, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_powerset]
      constructor
      · rintro ⟨⟨hs, ht⟩, hdisj⟩
        by_cases has : a ∈ s
        · have hat : a ∉ t := Finset.disjoint_left.mp hdisj has
          left; right
          refine ⟨(s.erase a, t), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
          · intro x hx
            have hx' := hs (Finset.mem_of_mem_erase hx)
            rcases Finset.mem_insert.mp hx' with rfl | hxD
            · exact absurd rfl (Finset.ne_of_mem_erase hx)
            · exact hxD
          · intro x hx
            rcases Finset.mem_insert.mp (ht hx) with rfl | hxD
            · exact absurd hx hat
            · exact hxD
          · exact hdisj.mono_left (Finset.erase_subset a s)
          · exact Prod.ext (Finset.insert_erase has) rfl
        · by_cases hat : a ∈ t
          · right
            refine ⟨(s, t.erase a), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
            · intro x hx
              rcases Finset.mem_insert.mp (hs hx) with rfl | hxD
              · exact absurd hx has
              · exact hxD
            · intro x hx
              have hx' := ht (Finset.mem_of_mem_erase hx)
              rcases Finset.mem_insert.mp hx' with rfl | hxD
              · exact absurd rfl (Finset.ne_of_mem_erase hx)
              · exact hxD
            · exact hdisj.mono_right (Finset.erase_subset a t)
            · exact Prod.ext rfl (Finset.insert_erase hat)
          · left; left
            refine ⟨⟨?_, ?_⟩, hdisj⟩
            · intro x hx
              rcases Finset.mem_insert.mp (hs hx) with rfl | hxD
              · exact absurd hx has
              · exact hxD
            · intro x hx
              rcases Finset.mem_insert.mp (ht hx) with rfl | hxD
              · exact absurd hx hat
              · exact hxD
      · rintro ((⟨⟨hs, ht⟩, hdisj⟩ | ⟨⟨s0, t0⟩, ⟨⟨hs0, ht0⟩, hdisj⟩, heq⟩) |
          ⟨⟨s0, t0⟩, ⟨⟨hs0, ht0⟩, hdisj⟩, heq⟩)
        · exact ⟨⟨hs.trans (Finset.subset_insert a D), ht.trans (Finset.subset_insert a D)⟩, hdisj⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨Finset.insert_subset_insert a hs0, ht0.trans (Finset.subset_insert a D)⟩, ?_⟩
          exact Finset.disjoint_insert_left.mpr ⟨fun h => ha (ht0 h), hdisj⟩
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          refine ⟨⟨hs0.trans (Finset.subset_insert a D), Finset.insert_subset_insert a ht0⟩, ?_⟩
          exact Finset.disjoint_insert_right.mpr ⟨fun h => ha (hs0 h), hdisj⟩
    have hd1 : Disjoint F (F.image f1) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp2
      exact (hnot _ hp1).1 (Finset.mem_insert_self a q.1)
    have hd2 : Disjoint (F ∪ F.image f1) (F.image f2) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hp2
      rcases Finset.mem_union.mp hp1 with hp | hp
      · exact (hnot _ hp).2 (Finset.mem_insert_self a q.2)
      · obtain ⟨r, hr, heq⟩ := Finset.mem_image.mp hp
        have h2 : r.2 = insert a q.2 := congrArg Prod.snd heq
        exact (hnot r hr).2 (by rw [h2]; exact Finset.mem_insert_self a q.2)
    have hinj1 : Set.InjOn f1 (F : Set (Finset γ × Finset γ)) := by
      intro p hp q hq heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      refine Prod.ext ?_ h2
      ext x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h (hnot p hp).1, fun h => absurd h (hnot q hq).1⟩
      · have hm : x ∈ insert a p.1 ↔ x ∈ insert a q.1 := by rw [h1]
        simpa [Finset.mem_insert, hx] using hm
    have hinj2 : Set.InjOn f2 (F : Set (Finset γ × Finset γ)) := by
      intro p hp q hq heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      refine Prod.ext h1 ?_
      ext x
      by_cases hx : x = a
      · subst hx; exact ⟨fun h => absurd h (hnot p hp).2, fun h => absurd h (hnot q hq).2⟩
      · have hm : x ∈ insert a p.2 ↔ x ∈ insert a q.2 := by rw [h2]
        simpa [Finset.mem_insert, hx] using hm
    change F'.card = 3 ^ (insert a D).card
    rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_image_of_injOn hinj1, Finset.card_image_of_injOn hinj2,
      Finset.card_insert_of_notMem ha, pow_succ]
    change F.card + F.card + F.card = 3 ^ D.card * 3
    rw [ih]
    ring

private theorem card_inter_eq_k_powerset_mul {γ : Type*} [DecidableEq γ] (B : Finset γ) (k : ℕ) :
    ((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card = k).card * 3 ^ k =
      B.card.choose k * 3 ^ B.card := by
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := (B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card = k)
    (t := B.powersetCard k)
    (f := fun p : Finset γ × Finset γ => p.1 ∩ p.2)
    (fun p hp => by
      have hm := Finset.mem_filter.mp hp
      have hsub := Finset.mem_powerset.mp (Finset.mem_product.mp hm.1).1
      exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_left.trans hsub, hm.2⟩)
  rw [hfiber, Finset.sum_mul]
  have hterm : ∀ I ∈ B.powersetCard k,
      (((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card = k).filter
        fun p => p.1 ∩ p.2 = I).card * 3 ^ k = 3 ^ B.card := by
    intro I hI
    obtain ⟨hIB, hIcard⟩ := Finset.mem_powersetCard.mp hI
    have hle : k ≤ B.card := hIcard ▸ Finset.card_le_card hIB
    have hbij : (((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card = k).filter
        fun p => p.1 ∩ p.2 = I).card =
        (((B \ I).powerset ×ˢ (B \ I).powerset).filter fun q => Disjoint q.1 q.2).card := by
      refine Finset.card_bij (fun p _ => (p.1 \ I, p.2 \ I)) ?_ ?_ ?_
      · intro p hp
        have h1 := Finset.mem_filter.mp hp
        have h2 := Finset.mem_filter.mp h1.1
        have hm := Finset.mem_product.mp h2.1
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hm.1) subset_rfl),
           Finset.mem_powerset.mpr
            (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp hm.2) subset_rfl)⟩,
          ?_⟩
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        exact (Finset.mem_sdiff.mp hx1).2 (by
          rw [← h1.2]
          exact Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hx1).1, (Finset.mem_sdiff.mp hx2).1⟩)
      · intro p₁ hp₁ p₂ hp₂ heq
        have hi1 : p₁.1 ∩ p₁.2 = I := (Finset.mem_filter.mp hp₁).2
        have hi2 : p₂.1 ∩ p₂.2 = I := (Finset.mem_filter.mp hp₂).2
        have hsub11 : I ⊆ p₁.1 := hi1 ▸ Finset.inter_subset_left
        have hsub12 : I ⊆ p₁.2 := hi1 ▸ Finset.inter_subset_right
        have hsub21 : I ⊆ p₂.1 := hi2 ▸ Finset.inter_subset_left
        have hsub22 : I ⊆ p₂.2 := hi2 ▸ Finset.inter_subset_right
        have hf : p₁.1 \ I = p₂.1 \ I := congrArg Prod.fst heq
        have hs : p₁.2 \ I = p₂.2 \ I := congrArg Prod.snd heq
        refine Prod.ext ?_ ?_
        · rw [← Finset.sdiff_union_of_subset hsub11, hf, Finset.sdiff_union_of_subset hsub21]
        · rw [← Finset.sdiff_union_of_subset hsub12, hs, Finset.sdiff_union_of_subset hsub22]
      · intro q hq
        have hqm := Finset.mem_filter.mp hq
        have hqp := Finset.mem_product.mp hqm.1
        have hq1 : q.1 ⊆ B \ I := Finset.mem_powerset.mp hqp.1
        have hq2 : q.2 ⊆ B \ I := Finset.mem_powerset.mp hqp.2
        have hd1 : Disjoint q.1 I :=
          Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hq1 hx)).2
        have hd2 : Disjoint q.2 I :=
          Finset.disjoint_left.mpr fun x hx => (Finset.mem_sdiff.mp (hq2 hx)).2
        have hint : (q.1 ∪ I) ∩ (q.2 ∪ I) = I := by
          ext x
          simp only [Finset.mem_inter, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hxI, hx2 | hxI'⟩
            · exact absurd hx2 (Finset.disjoint_left.mp hqm.2 hx1)
            · exact hxI'
            · exact hxI
            · exact hxI
          · intro hxI
            exact ⟨Or.inr hxI, Or.inr hxI⟩
        refine ⟨(q.1 ∪ I, q.2 ∪ I), ?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_powerset.mpr (Finset.union_subset (hq1.trans Finset.sdiff_subset) hIB),
             Finset.mem_powerset.mpr (Finset.union_subset (hq2.trans Finset.sdiff_subset) hIB)⟩,
            by rw [hint, hIcard]⟩, hint⟩
        · exact Prod.ext (Finset.union_sdiff_cancel_right hd1) (Finset.union_sdiff_cancel_right hd2)
    rw [hbij, card_disjoint_pairs_powerset, Finset.card_sdiff_of_subset hIB, hIcard, ← pow_add,
      Nat.sub_add_cancel hle]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, Finset.card_powersetCard]

private theorem card_inter_lt_four_powerset_cast {γ : Type*} [DecidableEq γ] (B : Finset γ) :
    (((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card < 4).card : ℝ) =
      fewIntermediariesPoly B.card * (3 : ℝ) ^ B.card := by
  have hfiber := Finset.card_eq_sum_card_fiberwise
    (s := (B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card < 4)
    (t := Finset.range 4)
    (f := fun p : Finset γ × Finset γ => (p.1 ∩ p.2).card)
    (fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)
  rw [hfiber, Nat.cast_sum]
  unfold fewIntermediariesPoly
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk4 : k < 4 := Finset.mem_range.mp hk
  have hfil : ((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card < 4).filter
      (fun p => (p.1 ∩ p.2).card = k) =
      (B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card = k := by
    ext p
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨⟨hm, -⟩, heq⟩; exact ⟨hm, heq⟩
    · rintro ⟨hm, heq⟩; exact ⟨⟨hm, heq ▸ hk4⟩, heq⟩
  rw [hfil]
  have hmul : (((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card = k).card : ℝ) *
      (3 : ℝ) ^ k = (B.card.choose k : ℝ) * (3 : ℝ) ^ B.card := by
    exact_mod_cast card_inter_eq_k_powerset_mul B k
  have h3k : (3 : ℝ) ^ k ≠ 0 := by positivity
  rw [one_div, inv_pow]
  field_simp [h3k]
  linarith

private theorem card_pairFewIntermediariesOrders_eq_prod {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x y : α} (hx : x ∈ A) (hy : y ∈ C) :
    (pairFewIntermediariesOrders A B C hAB hAC hBC x y).card =
      ((((A ×ˢ B ∪ B ×ˢ C) \ (({x} ×ˢ B) ∪ (B ×ˢ {y}))).powerset) ×ˢ
        ((B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card < 4)).card := by
  classical
  let T : Finset (α × α) := A ×ˢ B ∪ B ×ˢ C
  let U : Finset (α × α) := ({x} ×ˢ B) ∪ (B ×ˢ {y})
  let V : Finset (α × α) := T \ U
  let BadPairs := (B.powerset ×ˢ B.powerset).filter fun p => (p.1 ∩ p.2).card < 4
  change (pairFewIntermediariesOrders A B C hAB hAC hBC x y).card =
    (V.powerset ×ˢ BadPairs).card
  refine Finset.card_bij
    (fun P _ =>
      let E := T.filter fun p =>
        (p.1 ∈ A ∧ p.2 ∈ B ∧ P.lt p.1 p.2) ∨ (p.1 ∈ B ∧ p.2 ∈ C ∧ P.lt p.1 p.2)
      (E ∩ V, (B.filter fun v => P.lt x v, B.filter fun v => P.lt v y)))
    ?_ ?_ ?_
  · intro P hP
    have hm := Finset.mem_filter.mp hP
    obtain ⟨R, S, rfl⟩ := mem_layeredOrdersFinset.mp hm.1
    refine Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr Finset.inter_subset_right, ?_⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
       Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩, ?_⟩
    have hinter : (B.filter fun v =>
        (ThreeLayer.layeredOrder A B C hAB hAC hBC R S).lt x v) ∩
        (B.filter fun v =>
        (ThreeLayer.layeredOrder A B C hAB hAC hBC R S).lt v y) =
        commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_filter,
        mem_commonIntermediaries_layeredOrder_bot_top hAB hAC hBC R S hx hy]
      constructor
      · rintro ⟨⟨hvB, hxv⟩, ⟨-, hvy⟩⟩
        exact ⟨hvB, (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC R S hx hvB).mp hxv,
          (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC R S hvB hy).mp hvy⟩
      · rintro ⟨hvB, hRxv, hSvy⟩
        exact ⟨⟨hvB, (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC R S hx hvB).mpr hRxv⟩,
          ⟨hvB, (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC R S hvB hy).mpr hSvy⟩⟩
    rw [hinter]
    exact hm.2
  · intro P₁ hP₁ P₂ hP₂ heq
    obtain ⟨R₁, S₁, rfl⟩ := mem_layeredOrdersFinset.mp (Finset.mem_filter.mp hP₁).1
    obtain ⟨R₂, S₂, rfl⟩ := mem_layeredOrdersFinset.mp (Finset.mem_filter.mp hP₂).1
    dsimp only at heq
    have hVeq := congrArg Prod.fst heq
    have hS1eq := congrArg (fun q => q.2.1) heq
    have hS2eq := congrArg (fun q => q.2.2) heq
    dsimp only at hVeq hS1eq hS2eq
    refine (ThreeLayer.layeredOrder_eq_iff hAB hAC hBC R₁ S₁ R₂ S₂).mpr ⟨fun a ha b hb => ?_,
      fun b hb c hc => ?_⟩
    · by_cases hax : a = x
      · subst hax
        have hmem : b ∈ B.filter (fun v =>
            (ThreeLayer.layeredOrder A B C hAB hAC hBC R₁ S₁).lt a v) ↔
            b ∈ B.filter (fun v =>
            (ThreeLayer.layeredOrder A B C hAB hAC hBC R₂ S₂).lt a v) := by rw [hS1eq]
        simp only [Finset.mem_filter, hb, true_and,
          ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ ha hb] at hmem
        exact hmem
      · have habV : (a, b) ∈ V := by
          refine Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha, hb⟩), ?_⟩
          intro hmemU
          rcases Finset.mem_union.mp hmemU with h1 | h2
          · exact hax (Finset.mem_singleton.mp (Finset.mem_product.mp h1).1)
          · exact Finset.disjoint_left.mp hAB ha (Finset.mem_product.mp h2).1
        have hmem : (a, b) ∈ (T.filter fun p =>
            (p.1 ∈ A ∧ p.2 ∈ B ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₁ S₁).lt p.1 p.2) ∨
            (p.1 ∈ B ∧ p.2 ∈ C ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₁ S₁).lt p.1 p.2)) ∩ V ↔
            (a, b) ∈ (T.filter fun p =>
            (p.1 ∈ A ∧ p.2 ∈ B ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₂ S₂).lt p.1 p.2) ∨
            (p.1 ∈ B ∧ p.2 ∈ C ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₂ S₂).lt p.1 p.2)) ∩ V := by
          rw [hVeq]
        have habT : (a, b) ∈ T := Finset.mem_union_left _ (Finset.mem_product.mpr ⟨ha, hb⟩)
        have hnaB : a ∉ B := Finset.disjoint_left.mp hAB ha
        simp only [Finset.mem_inter, habV, and_true, Finset.mem_filter, habT, true_and,
          ha, hb, hnaB, false_and, or_false,
          ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ ha hb] at hmem
        exact hmem
    · by_cases hcy : c = y
      · subst hcy
        have hmem : b ∈ B.filter (fun v =>
            (ThreeLayer.layeredOrder A B C hAB hAC hBC R₁ S₁).lt v c) ↔
            b ∈ B.filter (fun v =>
            (ThreeLayer.layeredOrder A B C hAB hAC hBC R₂ S₂).lt v c) := by rw [hS2eq]
        simp only [Finset.mem_filter, hb, true_and,
          ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hb hc] at hmem
        exact hmem
      · have hbcV : (b, c) ∈ V := by
          refine Finset.mem_sdiff.mpr
            ⟨Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hb, hc⟩), ?_⟩
          intro hmemU
          rcases Finset.mem_union.mp hmemU with h1 | h2
          · have hbx : b = x := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
            exact Finset.disjoint_left.mp hAB (hbx.symm ▸ hx) hb
          · exact hcy (Finset.mem_singleton.mp (Finset.mem_product.mp h2).2)
        have hmem : (b, c) ∈ (T.filter fun p =>
            (p.1 ∈ A ∧ p.2 ∈ B ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₁ S₁).lt p.1 p.2) ∨
            (p.1 ∈ B ∧ p.2 ∈ C ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₁ S₁).lt p.1 p.2)) ∩ V ↔
            (b, c) ∈ (T.filter fun p =>
            (p.1 ∈ A ∧ p.2 ∈ B ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₂ S₂).lt p.1 p.2) ∨
            (p.1 ∈ B ∧ p.2 ∈ C ∧
              (ThreeLayer.layeredOrder A B C hAB hAC hBC R₂ S₂).lt p.1 p.2)) ∩ V := by
          rw [hVeq]
        have hbcT : (b, c) ∈ T := Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hb, hc⟩)
        have hnbA : b ∉ A := Finset.disjoint_right.mp hAB hb
        simp only [Finset.mem_inter, hbcV, and_true, Finset.mem_filter, hbcT, true_and,
          hb, hc, hnbA, false_and, false_or,
          ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hb hc] at hmem
        exact hmem
  · rintro ⟨E_V, ⟨S₁, S₂⟩⟩ hq
    have hqp := Finset.mem_product.mp hq
    have hEV : E_V ⊆ V := Finset.mem_powerset.mp hqp.1
    have hS := Finset.mem_filter.mp hqp.2
    have hS1B : S₁ ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hS.1).1
    have hS2B : S₂ ⊆ B := Finset.mem_powerset.mp (Finset.mem_product.mp hS.1).2
    let E : Finset (α × α) := E_V ∪ ({x} ×ˢ S₁) ∪ (S₂ ×ˢ {y})
    let P := edgeSetToLayeredOrder A B C hAB hAC hBC E
    have hPxv : ∀ v ∈ B, P.lt x v ↔ v ∈ S₁ := by
      intro v hv
      change (ThreeLayer.layeredOrder A B C hAB hAC hBC
        (fun a b => (a, b) ∈ E) (fun a b => (a, b) ∈ E)).lt x v ↔ v ∈ S₁
      rw [ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ hx hv]
      simp only [E, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, true_and]
      constructor
      · rintro ((h1 | h2) | h3)
        · exfalso
          exact (Finset.mem_sdiff.mp (hEV h1)).2
            (Finset.mem_union_left _ (Finset.mem_product.mpr ⟨Finset.mem_singleton_self x, hv⟩))
        · exact h2
        · exact absurd (hS2B h3.1) (Finset.disjoint_left.mp hAB hx)
      · intro hv1
        exact Or.inl (Or.inr hv1)
    have hPvy : ∀ v ∈ B, P.lt v y ↔ v ∈ S₂ := by
      intro v hv
      change (ThreeLayer.layeredOrder A B C hAB hAC hBC
        (fun a b => (a, b) ∈ E) (fun a b => (a, b) ∈ E)).lt v y ↔ v ∈ S₂
      rw [ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hv hy]
      simp only [E, Finset.mem_union, Finset.mem_product, Finset.mem_singleton, and_true]
      constructor
      · rintro ((h1 | h2) | h3)
        · exfalso
          exact (Finset.mem_sdiff.mp (hEV h1)).2
            (Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hv, Finset.mem_singleton_self y⟩))
        · exact absurd (h2.1 ▸ hx) (Finset.disjoint_right.mp hAB hv)
        · exact h3
      · intro hv2
        exact Or.inr hv2
    have hPcomm : commonIntermediaries P x y = S₁ ∩ S₂ := by
      ext v
      dsimp only [P, edgeSetToLayeredOrder]
      rw [mem_commonIntermediaries_layeredOrder_bot_top hAB hAC hBC _ _ hx hy]
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hvB, hxv, hvy⟩
        exact ⟨(hPxv v hvB).mp
            ((ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ hx hvB).mpr hxv),
          (hPvy v hvB).mp
            ((ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hvB hy).mpr hvy)⟩
      · rintro ⟨hv1, hv2⟩
        have hvB := hS1B hv1
        exact ⟨hvB,
          (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ hx hvB).mp
            ((hPxv v hvB).mpr hv1),
          (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ hvB hy).mp
            ((hPvy v hvB).mpr hv2)⟩
    have hE_inter_V : ∀ p, p ∈ E → p ∈ V → p ∈ E_V := by
      intro p hmemE hpV
      rcases Finset.mem_union.mp hmemE with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2
        · exact h1
        · exfalso
          exact (Finset.mem_sdiff.mp hpV).2 (Finset.mem_union_left _ (Finset.mem_product.mpr
            ⟨(Finset.mem_product.mp h2).1, hS1B (Finset.mem_product.mp h2).2⟩))
      · exfalso
        exact (Finset.mem_sdiff.mp hpV).2 (Finset.mem_union_right _ (Finset.mem_product.mpr
          ⟨hS2B (Finset.mem_product.mp h3).1, (Finset.mem_product.mp h3).2⟩))
    refine ⟨P, Finset.mem_filter.mpr ⟨edgeSetToLayeredOrder_mem A B C hAB hAC hBC E,
      by rw [hPcomm]; exact hS.2⟩, ?_⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext ⟨a, b⟩
      simp only [Finset.mem_inter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨-, (⟨haA, hbB, hlt⟩ | ⟨haB, hbC, hlt⟩)⟩, habV⟩
        · exact hE_inter_V (a, b)
            ((ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ haA hbB).mp hlt) habV
        · exact hE_inter_V (a, b)
            ((ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ haB hbC).mp hlt) habV
      · intro hmem
        have habV := hEV hmem
        have habT := (Finset.mem_sdiff.mp habV).1
        have hmemE : (a, b) ∈ E := Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
        refine ⟨⟨habT, ?_⟩, habV⟩
        rcases Finset.mem_union.mp habT with h1 | h2
        · obtain ⟨haA, hbB⟩ := Finset.mem_product.mp h1
          exact Or.inl ⟨haA, hbB,
            (ThreeLayer.layeredOrder_lt_bottom_middle hAB hAC hBC _ _ haA hbB).mpr hmemE⟩
        · obtain ⟨haB, hbC⟩ := Finset.mem_product.mp h2
          exact Or.inr ⟨haB, hbC,
            (ThreeLayer.layeredOrder_lt_middle_top hAB hAC hBC _ _ haB hbC).mpr hmemE⟩
    · ext v
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hvB, hlt⟩ => (hPxv v hvB).mp hlt,
        fun hv1 => ⟨hS1B hv1, (hPxv v (hS1B hv1)).mpr hv1⟩⟩
    · ext v
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hvB, hlt⟩ => (hPvy v hvB).mp hlt,
        fun hv2 => ⟨hS2B hv2, (hPvy v (hS2B hv2)).mpr hv2⟩⟩

theorem card_pairFewIntermediariesOrders_div_card {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x y : α} (hx : x ∈ A) (hy : y ∈ C) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ((pairFewIntermediariesOrders A B C hAB hAC hBC x y).card : ℝ) /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
  have hpos : (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) :=
    Nat.cast_pos.mpr (card_layeredOrdersFinset_pos A B C hAB hAC hBC)
  refine ⟨hpos, ?_⟩
  let T : Finset (α × α) := A ×ˢ B ∪ B ×ˢ C
  let U : Finset (α × α) := ({x} ×ˢ B) ∪ (B ×ˢ {y})
  let V : Finset (α × α) := T \ U
  have hUT : U ⊆ T := by
    rintro ⟨p1, p2⟩ hp
    rcases Finset.mem_union.mp hp with hp | hp
    · obtain ⟨hpx, hpy⟩ := Finset.mem_product.mp hp
      dsimp only at hpx hpy
      rw [Finset.mem_singleton.mp hpx]
      exact Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hx, hpy⟩)
    · obtain ⟨hpx, hpy⟩ := Finset.mem_product.mp hp
      dsimp only at hpx hpy
      rw [Finset.mem_singleton.mp hpy]
      exact Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hpx, hy⟩)
  have hdisjU : Disjoint ({x} ×ˢ B) (B ×ˢ {y}) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have hpx : p.1 = x := Finset.mem_singleton.mp (Finset.mem_product.mp h1).1
    exact Finset.disjoint_left.mp hAB (hpx ▸ hx) (Finset.mem_product.mp h2).1
  have hcardU : U.card = 2 * B.card := by
    rw [Finset.card_union_of_disjoint hdisjU, Finset.card_product, Finset.card_product,
      Finset.card_singleton, Finset.card_singleton]
    ring
  have hdisjT : Disjoint (A ×ˢ B) (B ×ˢ C) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact Finset.disjoint_left.mp hAB (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hcardT : T.card = B.card * (A.card + C.card) := by
    rw [Finset.card_union_of_disjoint hdisjT, Finset.card_product, Finset.card_product]
    ring
  have hTU : T.card = V.card + U.card := (Finset.card_sdiff_add_card_eq_card hUT).symm
  have hcard_bad := card_pairFewIntermediariesOrders_eq_prod A B C hAB hAC hBC hx hy
  rw [hcard_bad, Finset.card_product, Finset.card_powerset, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, card_inter_lt_four_powerset_cast B, card_layeredOrdersFinset, ← hcardT,
    hTU, hcardU, pow_add, pow_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  have h2V : (2 : ℝ) ^ V.card ≠ 0 := by positivity
  have h4B : (((2 ^ 2 : ℕ) : ℝ)) ^ B.card = (4 : ℝ) ^ B.card := by norm_num
  rw [h4B, div_pow]
  field_simp [h2V]
  dsimp only [V, T, U]
  ring

theorem card_rareBadLayeredOrders_div_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      (A.card : ℝ) * (C.card : ℝ) * fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
  classical
  have hpos : (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) :=
    Nat.cast_pos.mpr (card_layeredOrdersFinset_pos A B C hAB hAC hBC)
  refine ⟨hpos, ?_⟩
  have hsub : rareBadLayeredOrders A B C hAB hAC hBC ⊆
      (A ×ˢ C).biUnion fun p => pairFewIntermediariesOrders A B C hAB hAC hBC p.1 p.2 := by
    intro P hP
    obtain ⟨hmem, x, hx, y, hy, hlt⟩ := Finset.mem_filter.mp hP
    exact Finset.mem_biUnion.mpr
      ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩, Finset.mem_filter.mpr ⟨hmem, hlt⟩⟩
  have hle : ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) ≤
      ∑ p ∈ A ×ˢ C, ((pairFewIntermediariesOrders A B C hAB hAC hBC p.1 p.2).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ)
      ≤ (∑ p ∈ A ×ˢ C, ((pairFewIntermediariesOrders A B C hAB hAC hBC p.1 p.2).card : ℝ)) /
          ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) :=
        div_le_div_of_nonneg_right hle hpos.le
    _ = ∑ p ∈ A ×ˢ C,
          ((pairFewIntermediariesOrders A B C hAB hAC hBC p.1 p.2).card : ℝ) /
            ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) := Finset.sum_div _ _ _
    _ = ∑ _p ∈ A ×ˢ C, fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
        refine Finset.sum_congr rfl fun p hp => ?_
        exact (card_pairFewIntermediariesOrders_div_card A B C hAB hAC hBC
          (Finset.mem_product.mp hp).1 (Finset.mem_product.mp hp).2).2
    _ = (A.card : ℝ) * (C.card : ℝ) * fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul]
        ring

private theorem two_mul_choose_two_le (b : ℕ) : 2 * b.choose 2 ≤ b ^ 2 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    nlinarith

private theorem six_mul_choose_three_le (b : ℕ) : 6 * b.choose 3 ≤ b ^ 3 := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h2 := two_mul_choose_two_le b
    rw [Nat.choose_succ_succ]
    nlinarith

theorem fewIntermediariesPoly_le_cubic (b : ℕ) :
    fewIntermediariesPoly b ≤ fewIntermediariesCubic b := by
  unfold fewIntermediariesPoly fewIntermediariesCubic
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [Nat.choose_zero_right, Nat.choose_one_right]
  have h2 : (2 : ℝ) * (b.choose 2 : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast two_mul_choose_two_le b
  have h3 : (6 : ℝ) * (b.choose 3 : ℝ) ≤ (b : ℝ) ^ 3 := by exact_mod_cast six_mul_choose_three_le b
  norm_num
  linarith

theorem norm_layeredOscillatingSum4D_sub_pureLink_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β -
        layeredPureLinkSum4D A B C hAB hAC hBC β‖ ≤
      2 * ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) := by
  classical
  unfold layeredOscillatingSum4D layeredPureLinkSum4D
  rw [← Finset.sum_sub_distrib]
  have hsub : rareBadLayeredOrders A B C hAB hAC hBC ⊆ layeredOrdersFinset A B C hAB hAC hBC :=
    Finset.filter_subset _ _
  have hzero : ∑ P ∈ layeredOrdersFinset A B C hAB hAC hBC,
      (Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) -
        Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
          ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))) =
      ∑ P ∈ rareBadLayeredOrders A B C hAB hAC hBC,
        (Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) -
          Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
            ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))) := by
    symm
    refine Finset.sum_subset hsub fun P hP hnot => ?_
    have hgood : ¬ HasFewIntermediaries A C P := fun hbad =>
      hnot (Finset.mem_filter.mpr ⟨hP, hbad⟩)
    rw [bdActionOfOrder_4d_of_not_hasFewIntermediaries hP hgood maxK]
    unfold bd4CouplingAngle
    push_cast
    have hexp : Complex.I * (β : ℂ) * ((TwoLayerSuppression.bdCoeff4 : ℂ) *
        ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ))) =
        Complex.I * ((β : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ)) *
          ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)) := by ring
    rw [hexp, sub_self]
  rw [hzero]
  calc
    ‖∑ P ∈ rareBadLayeredOrders A B C hAB hAC hBC,
        (Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) -
          Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
            ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ))))‖
      ≤ ∑ P ∈ rareBadLayeredOrders A B C hAB hAC hBC,
          ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) -
            Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
              ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _P ∈ rareBadLayeredOrders A B C hAB hAC hBC, (2 : ℝ) := by
        refine Finset.sum_le_sum fun P _ => ?_
        have h1 : ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ = 1 := by
          have heq : Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ) =
              ((β * bdActionOfOrder P 4 maxK : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        have h2 : ‖Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
            ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))‖ = 1 := by
          have heq : Complex.I * (bd4CouplingAngle β : ℂ) *
              ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)) =
              ((bd4CouplingAngle β *
                ((Fintype.card α : ℝ) - (adjacentLayerLinkCount A B C P : ℝ)) : ℝ) : ℂ) *
                Complex.I := by push_cast; ring
          rw [heq, Complex.norm_exp_ofReal_mul_I]
        calc
          ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ)) -
              Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
                ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))‖
            ≤ ‖Complex.exp (Complex.I * (β : ℂ) * (bdActionOfOrder P 4 maxK : ℂ))‖ +
                ‖Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) *
                  ((Fintype.card α : ℂ) - (adjacentLayerLinkCount A B C P : ℂ)))‖ :=
              norm_sub_le _ _
          _ = 2 := by rw [h1, h2]; norm_num
    _ = 2 * ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        ring

theorem norm_layeredOscillatingSum4D_div_card_le_sharp {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
        2 * (A.card : ℝ) * (C.card : ℝ) *
          fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
  have hpure := norm_layeredPureLinkSum4D_div_card A B C hAB hAC hBC β
  have hbad := card_rareBadLayeredOrders_div_card_le A B C hAB hAC hBC
  have hpos := hpure.1
  refine ⟨hpos, ?_⟩
  have htri : ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ ≤
      ‖layeredPureLinkSum4D A B C hAB hAC hBC β‖ +
        2 * ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) := by
    have h1 := norm_add_le (layeredPureLinkSum4D A B C hAB hAC hBC β)
      (layeredOscillatingSum4D A B C hAB hAC hBC maxK β -
        layeredPureLinkSum4D A B C hAB hAC hBC β)
    rw [add_sub_cancel] at h1
    have hdiff := norm_layeredOscillatingSum4D_sub_pureLink_le A B C hAB hAC hBC maxK β
    linarith
  calc
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ)
      ≤ (‖layeredPureLinkSum4D A B C hAB hAC hBC β‖ +
          2 * ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ)) /
          ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) :=
        div_le_div_of_nonneg_right htri hpos.le
    _ = ‖layeredPureLinkSum4D A B C hAB hAC hBC β‖ /
          ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) +
        2 * (((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) /
          ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ)) := by
        rw [add_div, mul_div_assoc]
    _ ≤ |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
        2 * ((A.card : ℝ) * (C.card : ℝ) * fewIntermediariesPoly B.card *
          ((3 : ℝ) / 4) ^ B.card) := by
        rw [hpure.2]
        linarith [hbad.2]
    _ = |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
        2 * (A.card : ℝ) * (C.card : ℝ) *
          fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by ring

theorem norm_layeredOscillatingSum4D_div_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
        threeLayerErrorPoly A.card B.card C.card * ((3 : ℝ) / 4) ^ B.card := by
  have hsharp := norm_layeredOscillatingSum4D_div_card_le_sharp A B C hAB hAC hBC maxK β
  refine ⟨hsharp.1, hsharp.2.trans ?_⟩
  unfold threeLayerErrorPoly
  have hcub := fewIntermediariesPoly_le_cubic B.card
  have hmul : 2 * (A.card : ℝ) * (C.card : ℝ) *
      fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card ≤
      2 * (A.card : ℝ) * (C.card : ℝ) *
        fewIntermediariesCubic B.card * ((3 : ℝ) / 4) ^ B.card := by
    have hnn1 : 0 ≤ 2 * (A.card : ℝ) * (C.card : ℝ) := by positivity
    have hnn2 : 0 ≤ ((3 : ℝ) / 4) ^ B.card := by positivity
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcub hnn1) hnn2
  linarith

theorem norm_stdLayeredOscillatingSum4D_div_card_le (a b c maxK : ℕ) (β : ℝ) :
    (0 : ℝ) < ((stdLayeredOrders a b c).card : ℝ) ∧
    (stdLayeredOrders a b c).card = 2 ^ (b * (a + c)) ∧
    ‖stdLayeredOscillatingSum4D a b c maxK β‖ / ((stdLayeredOrders a b c).card : ℝ) ≤
      |Real.cos (bd4CouplingAngle β / 2)| ^ (b * (a + c)) +
        threeLayerErrorPoly a b c * ((3 : ℝ) / 4) ^ b := by
  obtain ⟨ha, hb, hc, -⟩ := stdLayers_card a b c
  have hcard := card_layeredOrdersFinset (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2
  have hbound := norm_layeredOscillatingSum4D_div_card_le
    (stdBotLayer a b c) (stdMidLayer a b c) (stdTopLayer a b c)
    (stdLayers_disjoint a b c).1 (stdLayers_disjoint a b c).2.1 (stdLayers_disjoint a b c).2.2
    maxK β
  rw [ha, hb, hc] at hcard hbound
  exact ⟨hbound.1, hcard, hbound.2⟩

private theorem three_quarters_half_pow_le (n : ℕ) :
    ((3 : ℝ) / 4) ^ (n / 2) ≤ (8 : ℝ) / 7 * ((7 : ℝ) / 8) ^ n := by
  have hstep : ((3 : ℝ) / 4) ^ (n / 2) ≤ (((7 : ℝ) / 8) ^ 2) ^ (n / 2) :=
    pow_le_pow_left₀ (by norm_num) (by norm_num) (n / 2)
  have hexp : n ≤ 2 * (n / 2) + 1 := by omega
  have hpow : ((7 : ℝ) / 8) ^ (2 * (n / 2) + 1) ≤ ((7 : ℝ) / 8) ^ n :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp
  have hmul : ((7 : ℝ) / 8) * (((7 : ℝ) / 8) ^ 2) ^ (n / 2) =
      ((7 : ℝ) / 8) ^ (2 * (n / 2) + 1) := by
    rw [← pow_mul, pow_succ']
  have h1 : ((7 : ℝ) / 8) * ((3 : ℝ) / 4) ^ (n / 2) ≤ ((7 : ℝ) / 8) ^ n := by
    calc
      ((7 : ℝ) / 8) * ((3 : ℝ) / 4) ^ (n / 2)
        ≤ ((7 : ℝ) / 8) * (((7 : ℝ) / 8) ^ 2) ^ (n / 2) :=
          mul_le_mul_of_nonneg_left hstep (by norm_num)
      _ = ((7 : ℝ) / 8) ^ (2 * (n / 2) + 1) := hmul
      _ ≤ ((7 : ℝ) / 8) ^ n := hpow
  linarith

private theorem pow_five_mul_seven_eighths_step {n : ℕ} (hn : 100 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ (n + 1) ≤
      (15 : ℝ) / 16 * ((n : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ n) := by
  have hn' : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hratio : ((n : ℝ) + 1) ^ 5 * ((7 : ℝ) / 8) ≤ (15 : ℝ) / 16 * (n : ℝ) ^ 5 := by
    have hlin : (n : ℝ) + 1 ≤ (101 : ℝ) / 100 * (n : ℝ) := by linarith
    have h5 : ((n : ℝ) + 1) ^ 5 ≤ ((101 : ℝ) / 100 * (n : ℝ)) ^ 5 :=
      pow_le_pow_left₀ (by linarith) hlin 5
    rw [mul_pow] at h5
    have hnum : ((101 : ℝ) / 100) ^ 5 * ((7 : ℝ) / 8) ≤ (15 : ℝ) / 16 := by norm_num
    have hn5 : (0 : ℝ) ≤ (n : ℝ) ^ 5 := by positivity
    nlinarith
  rw [Nat.cast_add, Nat.cast_one, pow_succ ((7 : ℝ) / 8) n]
  have hpow : (0 : ℝ) ≤ ((7 : ℝ) / 8) ^ n := by positivity
  nlinarith

private theorem pow_five_mul_seven_eighths_bound (k : ℕ) :
    ((100 + k : ℕ) : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ (100 + k) ≤
      ((100 : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ 100) * ((15 : ℝ) / 16) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := pow_five_mul_seven_eighths_step (n := 100 + k) (by omega)
    rw [show 100 + (k + 1) = (100 + k) + 1 by omega, pow_succ]
    calc
      ((100 + k + 1 : ℕ) : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ (100 + k + 1)
        ≤ (15 : ℝ) / 16 * (((100 + k : ℕ) : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ (100 + k)) := hstep
      _ ≤ (15 : ℝ) / 16 * (((100 : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ 100) * ((15 : ℝ) / 16) ^ k) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = ((100 : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ 100) * (((15 : ℝ) / 16) ^ k * ((15 : ℝ) / 16)) := by
          ring

private theorem pow_five_mul_seven_eighths_tendsto_zero :
    Tendsto (fun n : ℕ => (n : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ n) atTop (𝓝 0) := by
  let C : ℝ := (100 : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ 100
  have hshift : Tendsto (fun k : ℕ => C * ((15 : ℝ) / 16) ^ k) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
      (by norm_num : (15 : ℝ) / 16 < 1)).const_mul C
    simpa using h
  have hlim : Tendsto (fun n : ℕ => C * ((15 : ℝ) / 16) ^ (n - 100)) atTop (𝓝 0) :=
    hshift.comp (tendsto_sub_atTop_nat 100)
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 100] with n hn
  have h := pow_five_mul_seven_eighths_bound (n - 100)
  rwa [Nat.add_sub_of_le hn] at h

theorem krLayeredOscillatingAvg4D_tendsto_zero (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| < 1) :
    Tendsto (fun n : ℕ => krLayeredOscillatingAvg4D n maxK β) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n : ℕ => n ^ 2 / 4) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop (4 * b + 4)] with n hn
    have h1 : 4 * b ≤ n ^ 2 := by nlinarith
    omega
  have hterm1 : Tendsto (fun n : ℕ => |Real.cos (bd4CouplingAngle β / 2)| ^ (n ^ 2 / 4))
      atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg _) hβ).comp hsq
  have hterm2 : Tendsto (fun n : ℕ => (10 : ℝ) * ((n : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ n))
      atTop (𝓝 0) := by
    simpa using pow_five_mul_seven_eighths_tendsto_zero.const_mul (10 : ℝ)
  have hsum : Tendsto (fun n : ℕ =>
      |Real.cos (bd4CouplingAngle β / 2)| ^ (n ^ 2 / 4) +
        (10 : ℝ) * ((n : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ n)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  refine squeeze_zero' (Eventually.of_forall fun n => by
    unfold krLayeredOscillatingAvg4D layeredOscillatingAvg4D
    exact div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hbound := (norm_layeredOscillatingSum4D_div_card_le
    (TwoLayerSuppression.krBotLayer n)
    (TwoLayerSuppression.krMidLayer n)
    (TwoLayerSuppression.krTopLayer n)
    (TwoLayerSuppression.krLayers_disjoint n).1
    (TwoLayerSuppression.krLayers_disjoint n).2.1
    (TwoLayerSuppression.krLayers_disjoint n).2.2
    maxK β).2
  obtain ⟨hbot, hmid, htop, -, htot⟩ := TwoLayerSuppression.krLayers_card n
  rw [hbot, hmid, htop] at hbound
  have hexp : n / 2 * (n / 4 + TwoLayerSuppression.krTopSize n) = n ^ 2 / 4 := by
    rw [← TwoLayerSuppression.kr_exponent_eq_quarter_sq n]
    ring
  rw [hexp] at hbound
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ha_le : ((n / 4 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 4
  have hb_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n 2
  have hc_le : (TwoLayerSuppression.krTopSize n : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show TwoLayerSuppression.krTopSize n ≤ n by omega)
  have hcub : fewIntermediariesCubic (n / 2) ≤ 4 * (n : ℝ) ^ 3 := by
    unfold fewIntermediariesCubic
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn1
    have h2 : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) ^ 3 := hb_le.trans (le_self_pow₀ hn1 (by decide))
    have h3 : ((n / 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by
      have hsq' : ((n / 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 2
      have hle' : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 := by nlinarith
      exact hsq'.trans hle'
    have h4 : ((n / 2 : ℕ) : ℝ) ^ 3 ≤ (n : ℝ) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hb_le 3
    linarith
  have hpoly : threeLayerErrorPoly (n / 4) (n / 2) (TwoLayerSuppression.krTopSize n) ≤
      8 * (n : ℝ) ^ 5 := by
    unfold threeLayerErrorPoly
    have hprod : ((n / 4 : ℕ) : ℝ) * (TwoLayerSuppression.krTopSize n : ℝ) ≤ (n : ℝ) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (n / 4),
        Nat.cast_nonneg (α := ℝ) (TwoLayerSuppression.krTopSize n)]
    have hcub_nn : 0 ≤ fewIntermediariesCubic (n / 2) := by
      unfold fewIntermediariesCubic; positivity
    nlinarith
  have herr : threeLayerErrorPoly (n / 4) (n / 2) (TwoLayerSuppression.krTopSize n) *
      ((3 : ℝ) / 4) ^ (n / 2) ≤ (10 : ℝ) * ((n : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ n) := by
    have h1 := mul_le_mul hpoly (three_quarters_half_pow_le n) (by positivity) (by positivity)
    have hnn : (0 : ℝ) ≤ (n : ℝ) ^ 5 * ((7 : ℝ) / 8) ^ n := by positivity
    linarith
  unfold krLayeredOscillatingAvg4D layeredOscillatingAvg4D
  linarith

private theorem intervalCountOfOrder_completeThreeLayerOrder_one (b k : ℕ) :
    intervalCountOfOrder (completeThreeLayerOrder 1 b 1) k =
      (if k = 0 then 2 * b else 0) + (if k = b then 1 else 0) := by
  classical
  let P := completeThreeLayerOrder 1 b 1
  let A := stdBotLayer 1 b 1
  let B := stdMidLayer 1 b 1
  let C := stdTopLayer 1 b 1
  have hdisj := stdLayers_disjoint 1 b 1
  obtain ⟨hAcard, hBcard, hCcard, hU⟩ := stdLayers_card 1 b 1
  have hterm : ∀ x y : Fin (1 + b + 1),
      (if P.le x y ∧ x ≠ y then
        @orderIntervalCount (Fin (1 + b + 1)) (finCausalSet P) inferInstance inferInstance
          (fun u v => Classical.propDecidable (P.le u v)) x y k
      else 0) =
      (if (x, y) ∈ A ×ˢ B ∪ B ×ˢ C then (if k = 0 then 1 else 0) else 0) +
      (if (x, y) ∈ A ×ˢ C then (if k = b then 1 else 0) else 0) := by
    intro x y
    have hlt_iff : (P.le x y ∧ x ≠ y) ↔ P.lt x y := (@lt_iff_le_and_ne _ P x y).symm
    by_cases hlt : P.lt x y
    · rw [ite_eq_left (hlt_iff.mpr hlt)]
      have hrel : ThreeLayer.LayerRel A B C (fun _ _ => True) (fun _ _ => True) x y :=
        (ThreeLayer.layeredOrder_lt hdisj.1 hdisj.2.1 hdisj.2.2 _ _ x y).mp hlt
      rcases hrel with ⟨hxA, hyB, -⟩ | ⟨hxB, hyC, -⟩ | ⟨hxA, hyC⟩
      · have h1 : (x, y) ∈ A ×ˢ B ∪ B ×ˢ C :=
          Finset.mem_union_left _ (Finset.mem_product.mpr ⟨hxA, hyB⟩)
        have h2 : (x, y) ∉ A ×ˢ C := fun hm =>
          Finset.disjoint_left.mp hdisj.2.2 hyB (Finset.mem_product.mp hm).2
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
        have hemp : commonIntermediaries P x y = ∅ :=
          commonIntermediaries_layeredOrder_bot_mid hdisj.1 hdisj.2.1 hdisj.2.2 _ _ x hyB
        unfold orderIntervalCount
        change (if (commonIntermediaries P x y).card = k then 1 else 0) = if k = 0 then 1 else 0
        rw [hemp, Finset.card_empty]
        by_cases hk0 : k = 0 <;> simp [hk0, Ne.symm]
      · have h1 : (x, y) ∈ A ×ˢ B ∪ B ×ˢ C :=
          Finset.mem_union_right _ (Finset.mem_product.mpr ⟨hxB, hyC⟩)
        have h2 : (x, y) ∉ A ×ˢ C := fun hm =>
          Finset.disjoint_left.mp hdisj.1 (Finset.mem_product.mp hm).1 hxB
        rw [ite_eq_left h1, ite_eq_right h2, add_zero]
        have hemp : commonIntermediaries P x y = ∅ :=
          commonIntermediaries_layeredOrder_mid_top hdisj.1 hdisj.2.1 hdisj.2.2 _ _ hxB y
        unfold orderIntervalCount
        change (if (commonIntermediaries P x y).card = k then 1 else 0) = if k = 0 then 1 else 0
        rw [hemp, Finset.card_empty]
        by_cases hk0 : k = 0 <;> simp [hk0, Ne.symm]
      · have h1 : (x, y) ∉ A ×ˢ B ∪ B ×ˢ C := by
          intro hm
          rcases Finset.mem_union.mp hm with h1 | h2
          · exact Finset.disjoint_left.mp hdisj.2.2 (Finset.mem_product.mp h1).2 hyC
          · exact Finset.disjoint_left.mp hdisj.1 hxA (Finset.mem_product.mp h2).1
        have h2 : (x, y) ∈ A ×ˢ C := Finset.mem_product.mpr ⟨hxA, hyC⟩
        rw [ite_eq_right h1, ite_eq_left h2, zero_add]
        have hcomm : commonIntermediaries P x y = B := by
          ext v
          change v ∈ commonIntermediaries (ThreeLayer.layeredOrder A B C hdisj.1 hdisj.2.1 hdisj.2.2
            (fun _ _ => True) (fun _ _ => True)) x y ↔ v ∈ B
          rw [mem_commonIntermediaries_layeredOrder_bot_top hdisj.1 hdisj.2.1 hdisj.2.2 _ _ hxA hyC]
          simp [B]
        unfold orderIntervalCount
        change (if (commonIntermediaries P x y).card = k then 1 else 0) = if k = b then 1 else 0
        rw [hcomm, hBcard]
        by_cases hkb : k = b <;> simp [hkb, Ne.symm]
    · have h1 : (x, y) ∉ A ×ˢ B ∪ B ×ˢ C := by
        intro hm
        rcases Finset.mem_union.mp hm with h1 | h2
        · obtain ⟨hxA, hyB⟩ := Finset.mem_product.mp h1
          exact hlt
            ((ThreeLayer.layeredOrder_lt_bottom_middle hdisj.1 hdisj.2.1 hdisj.2.2 _ _ hxA hyB).mpr
              trivial)
        · obtain ⟨hxB, hyC⟩ := Finset.mem_product.mp h2
          exact hlt
            ((ThreeLayer.layeredOrder_lt_middle_top hdisj.1 hdisj.2.1 hdisj.2.2 _ _ hxB hyC).mpr
              trivial)
      have h2 : (x, y) ∉ A ×ˢ C := fun hm =>
        hlt (ThreeLayer.layeredOrder_bottom_lt_top hdisj.1 hdisj.2.1 hdisj.2.2 _ _
          (Finset.mem_product.mp hm).1 (Finset.mem_product.mp hm).2)
      rw [ite_eq_right (fun h => hlt (hlt_iff.mp h)), ite_eq_right h1, ite_eq_right h2, add_zero]
  unfold intervalCountOfOrder TwoLayerSuppression.intervalCount
  change (∑ x : Fin (1 + b + 1), ∑ y : Fin (1 + b + 1),
    if P.le x y ∧ x ≠ y then
      @orderIntervalCount (Fin (1 + b + 1)) (finCausalSet P) inferInstance inferInstance
        (fun u v => Classical.propDecidable (P.le u v)) x y k
    else 0) = _
  simp_rw [hterm]
  rw [← Fintype.sum_prod_type (f := fun p : Fin (1 + b + 1) × Fin (1 + b + 1) =>
      (if p ∈ A ×ˢ B ∪ B ×ˢ C then (if k = 0 then 1 else 0) else 0) +
      (if p ∈ A ×ˢ C then (if k = b then 1 else 0) else 0)), Finset.sum_add_distrib]
  have hdisjAB_BC : Disjoint (A ×ˢ B) (B ×ˢ C) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact Finset.disjoint_left.mp hdisj.1 (Finset.mem_product.mp h1).1 (Finset.mem_product.mp h2).1
  have hs1 : (∑ p : Fin (1 + b + 1) × Fin (1 + b + 1),
      if p ∈ A ×ˢ B ∪ B ×ˢ C then (if k = 0 then 1 else 0) else 0) =
      if k = 0 then 2 * b else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      Finset.card_union_of_disjoint hdisjAB_BC, Finset.card_product, Finset.card_product,
      hAcard, hBcard, hCcard]
    by_cases hk0 : k = 0
    · simp [hk0]; ring
    · simp [hk0]
  have hs2 : (∑ p : Fin (1 + b + 1) × Fin (1 + b + 1),
      if p ∈ A ×ˢ C then (if k = b then 1 else 0) else 0) =
      if k = b then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
      Finset.card_product, hAcard, hCcard, one_mul, one_mul]
  rw [hs1, hs2]

theorem witness_full_4d_action_intervals :
    intervalCountOfOrder (completeThreeLayerOrder 1 1 1) 0 = 2 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 1 1) 1 = 1 ∧
    bdActionOfOrder (completeThreeLayerOrder 1 1 1) 4 3 = TwoLayerSuppression.bdCoeff4 * 10 ∧
    bdActionOfOrder (completeThreeLayerOrder 1 1 1) 4 3 ≠
      TwoLayerSuppression.bdCoeff4 * ((3 : ℝ) - 2) ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 2 1) 0 = 4 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 2 1) 2 = 1 ∧
    bdActionOfOrder (completeThreeLayerOrder 1 2 1) 4 3 = TwoLayerSuppression.bdCoeff4 * (-16) ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 3 1) 0 = 6 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 3 1) 3 = 1 ∧
    bdActionOfOrder (completeThreeLayerOrder 1 3 1) 4 3 = TwoLayerSuppression.bdCoeff4 * 7 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 4 1) 0 = 8 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 4 1) 1 = 0 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 4 1) 2 = 0 ∧
    intervalCountOfOrder (completeThreeLayerOrder 1 4 1) 3 = 0 ∧
    ¬ HasFewIntermediaries (stdBotLayer 1 4 1) (stdTopLayer 1 4 1) (completeThreeLayerOrder 1 4 1) ∧
    bdActionOfOrder (completeThreeLayerOrder 1 4 1) 4 3 = TwoLayerSuppression.bdCoeff4 * (-2) := by
  have h1 := intervalCountOfOrder_completeThreeLayerOrder_one 1
  have h2 := intervalCountOfOrder_completeThreeLayerOrder_one 2
  have h3 := intervalCountOfOrder_completeThreeLayerOrder_one 3
  have h4 := intervalCountOfOrder_completeThreeLayerOrder_one 4
  have ha1 : bdActionOfOrder (completeThreeLayerOrder 1 1 1) 4 3 =
      TwoLayerSuppression.bdCoeff4 * 10 := by
    rw [bdActionOfOrder_4d_full _ le_rfl, Fintype.card_fin, h1 0, h1 1, h1 2, h1 3]
    norm_num
  have ha1_ne : bdActionOfOrder (completeThreeLayerOrder 1 1 1) 4 3 ≠
      TwoLayerSuppression.bdCoeff4 * ((3 : ℝ) - 2) := by
    rw [ha1]
    have hc4 := TwoLayerSuppression.bdCoeff4_pos
    intro heq
    nlinarith
  have ha2 : bdActionOfOrder (completeThreeLayerOrder 1 2 1) 4 3 =
      TwoLayerSuppression.bdCoeff4 * (-16) := by
    rw [bdActionOfOrder_4d_full _ le_rfl, Fintype.card_fin, h2 0, h2 1, h2 2, h2 3]
    norm_num
  have ha3 : bdActionOfOrder (completeThreeLayerOrder 1 3 1) 4 3 =
      TwoLayerSuppression.bdCoeff4 * 7 := by
    rw [bdActionOfOrder_4d_full _ le_rfl, Fintype.card_fin, h3 0, h3 1, h3 2, h3 3]
    norm_num
  have ha4 : bdActionOfOrder (completeThreeLayerOrder 1 4 1) 4 3 =
      TwoLayerSuppression.bdCoeff4 * (-2) := by
    rw [bdActionOfOrder_4d_full _ le_rfl, Fintype.card_fin, h4 0, h4 1, h4 2, h4 3]
    norm_num
  have hgood4 : ¬ HasFewIntermediaries (stdBotLayer 1 4 1) (stdTopLayer 1 4 1)
      (completeThreeLayerOrder 1 4 1) := by
    rintro ⟨x, hx, y, hy, hlt⟩
    have hcomm : commonIntermediaries (completeThreeLayerOrder 1 4 1) x y = stdMidLayer 1 4 1 := by
      ext v
      unfold completeThreeLayerOrder
      rw [mem_commonIntermediaries_layeredOrder_bot_top _ _ _ _ _ hx hy]
      simp
    rw [hcomm, (stdLayers_card 1 4 1).2.1] at hlt
    omega
  refine ⟨by simpa using h1 0, by simpa using h1 1, ha1, ha1_ne,
    by simpa using h2 0, by simpa using h2 2, ha2,
    by simpa using h3 0, by simpa using h3 3, ha3,
    by simpa using h4 0, by simpa using h4 1, by simpa using h4 2, by simpa using h4 3,
    hgood4, ha4⟩

theorem witness_strict_suppression_4d :
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) = Real.pi ∧
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) = 2 * Real.pi / 3 ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) / 2)| = 1 / 2 ∧
    (0 : ℝ) < ((stdLayeredOrders 1 24 1).card : ℝ) ∧
    ‖stdLayeredOscillatingSum4D 1 24 1 3 (Real.pi * Real.sqrt 6 / 4)‖ /
        ((stdLayeredOrders 1 24 1).card : ℝ) < 1 / 3 ∧
    ‖stdLayeredOscillatingSum4D 1 24 1 3 (Real.pi * Real.sqrt 6 / 6)‖ /
        ((stdLayeredOrders 1 24 1).card : ℝ) < 1 / 3 ∧
    krLayeredOscillatingAvg4D 120 3 (Real.pi * Real.sqrt 6 / 6) < 1 / 10 := by
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hθ1 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 4) = Real.pi := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [h6]
  have hθ2 : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) = 2 * Real.pi / 3 := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [h6]
    ring
  have hcos2 : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 6) / 2)| = 1 / 2 := by
    rw [hθ2, show 2 * Real.pi / 3 / 2 = Real.pi / 3 by ring, Real.cos_pi_div_three]
    norm_num
  have hb1 := norm_stdLayeredOscillatingSum4D_div_card_le 1 24 1 3 (Real.pi * Real.sqrt 6 / 4)
  have hb2 := norm_stdLayeredOscillatingSum4D_div_card_le 1 24 1 3 (Real.pi * Real.sqrt 6 / 6)
  have hlt1 : ‖stdLayeredOscillatingSum4D 1 24 1 3 (Real.pi * Real.sqrt 6 / 4)‖ /
      ((stdLayeredOrders 1 24 1).card : ℝ) < 1 / 3 := by
    have h := hb1.2.2
    rw [hθ1, Real.cos_pi_div_two, abs_zero] at h
    unfold threeLayerErrorPoly fewIntermediariesCubic at h
    exact lt_of_le_of_lt h (by norm_num)
  have hlt2 : ‖stdLayeredOscillatingSum4D 1 24 1 3 (Real.pi * Real.sqrt 6 / 6)‖ /
      ((stdLayeredOrders 1 24 1).card : ℝ) < 1 / 3 := by
    have h := hb2.2.2
    rw [hcos2] at h
    unfold threeLayerErrorPoly fewIntermediariesCubic at h
    exact lt_of_le_of_lt h (by norm_num)
  have hkr : krLayeredOscillatingAvg4D 120 3 (Real.pi * Real.sqrt 6 / 6) < 1 / 10 := by
    have h := (norm_layeredOscillatingSum4D_div_card_le
      (TwoLayerSuppression.krBotLayer 120)
      (TwoLayerSuppression.krMidLayer 120)
      (TwoLayerSuppression.krTopLayer 120)
      (TwoLayerSuppression.krLayers_disjoint 120).1
      (TwoLayerSuppression.krLayers_disjoint 120).2.1
      (TwoLayerSuppression.krLayers_disjoint 120).2.2
      3 (Real.pi * Real.sqrt 6 / 6)).2
    obtain ⟨hbot, hmid, htop, -, -⟩ := TwoLayerSuppression.krLayers_card 120
    have hbot30 : (TwoLayerSuppression.krBotLayer 120).card = 30 := by rw [hbot]
    have hmid60 : (TwoLayerSuppression.krMidLayer 120).card = 60 := by rw [hmid]
    have htop30 : (TwoLayerSuppression.krTopLayer 120).card = 30 := by
      rw [htop]; unfold TwoLayerSuppression.krTopSize; decide
    rw [hbot30, hmid60, htop30, hcos2] at h
    have hpow : ((1 : ℝ) / 2) ^ 3600 ≤ ((1 : ℝ) / 2) ^ 10 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by decide)
    have hpow34 : ((3 : ℝ) / 4) ^ 60 ≤ ((1 : ℝ) / 31) ^ 5 := by
      have h12 : ((3 : ℝ) / 4) ^ 12 ≤ (1 : ℝ) / 31 := by norm_num
      have heq : ((3 : ℝ) / 4) ^ 60 = (((3 : ℝ) / 4) ^ 12) ^ 5 := by
        rw [← pow_mul]
      rw [heq]
      exact pow_le_pow_left₀ (by positivity) h12 5
    unfold krLayeredOscillatingAvg4D layeredOscillatingAvg4D
    unfold threeLayerErrorPoly fewIntermediariesCubic at h
    push_cast at h
    have hcoeff : (0 : ℝ) ≤ 2 * (30 : ℝ) * (30 : ℝ) *
        (1 + (60 : ℝ) / 3 + (60 : ℝ) ^ 2 / 18 + (60 : ℝ) ^ 3 / 162) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hpow34 hcoeff
    have hnum : ((1 : ℝ) / 2) ^ 10 + 2 * (30 : ℝ) * (30 : ℝ) *
        (1 + (60 : ℝ) / 3 + (60 : ℝ) ^ 2 / 18 + (60 : ℝ) ^ 3 / 162) *
          ((1 : ℝ) / 31) ^ 5 < 1 / 10 := by norm_num
    exact lt_of_le_of_lt (h.trans (add_le_add hpow hmul)) hnum
  exact ⟨hθ1, hθ2, hcos2, hb1.1, hlt1, hlt2, hkr⟩

theorem control_beta_zero_no_suppression {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) :
    bd4CouplingAngle 0 = 0 ∧
    |Real.cos (bd4CouplingAngle 0 / 2)| = 1 ∧
    layeredOscillatingSum4D A B C hAB hAC hBC maxK 0 =
      ((layeredOrdersFinset A B C hAB hAC hBC).card : ℂ) ∧
    layeredOscillatingAvg4D A B C hAB hAC hBC maxK 0 = 1 := by
  have hθ : bd4CouplingAngle 0 = 0 := by unfold bd4CouplingAngle; ring
  have hcos : |Real.cos (bd4CouplingAngle 0 / 2)| = 1 := by
    rw [hθ, zero_div, Real.cos_zero, abs_one]
  have hsum : layeredOscillatingSum4D A B C hAB hAC hBC maxK 0 =
      ((layeredOrdersFinset A B C hAB hAC hBC).card : ℂ) := by
    unfold layeredOscillatingSum4D
    simp
  have havg : layeredOscillatingAvg4D A B C hAB hAC hBC maxK 0 = 1 := by
    unfold layeredOscillatingAvg4D
    rw [hsum, Complex.norm_natCast]
    exact div_self (Nat.cast_pos.mpr (card_layeredOrdersFinset_pos A B C hAB hAC hBC)).ne'
  exact ⟨hθ, hcos, hsum, havg⟩

private theorem bdActionOfOrder_4d_int_mul {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) (maxK : ℕ) :
    ∃ M : ℤ, bdActionOfOrder P 4 maxK = (M : ℝ) * TwoLayerSuppression.bdCoeff4 := by
  unfold bdActionOfOrder
  rw [@TwoLayerSuppression.benincasaDowkerAction_eq_sum_intervalCount α (finCausalSet P)
    inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) 4 maxK,
    TwoLayerSuppression.bdElementCoefficient_four]
  obtain ⟨h0, h1, h2, h3, h4⟩ := bdCoefficient_four_values_bdCoeff4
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

theorem control_theta_two_pi_no_suppression {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) :
    Real.pi * Real.sqrt 6 / 2 ≠ 0 ∧
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) = 2 * Real.pi ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 ∧
    layeredOscillatingSum4D A B C hAB hAC hBC maxK (Real.pi * Real.sqrt 6 / 2) =
      ((layeredOrdersFinset A B C hAB hAC hBC).card : ℂ) ∧
    layeredOscillatingAvg4D A B C hAB hAC hBC maxK (Real.pi * Real.sqrt 6 / 2) = 1 := by
  have h6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hβne : Real.pi * Real.sqrt 6 / 2 ≠ 0 := by positivity
  have hθ : bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) = 2 * Real.pi := by
    unfold bd4CouplingAngle TwoLayerSuppression.bdCoeff4
    field_simp [h6]
    ring
  have hcos : |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 := by
    rw [hθ, show 2 * Real.pi / 2 = Real.pi by ring, Real.cos_pi, abs_neg, abs_one]
  have hsum : layeredOscillatingSum4D A B C hAB hAC hBC maxK (Real.pi * Real.sqrt 6 / 2) =
      ((layeredOrdersFinset A B C hAB hAC hBC).card : ℂ) := by
    unfold layeredOscillatingSum4D
    have hterm : ∀ P ∈ layeredOrdersFinset A B C hAB hAC hBC,
        Complex.exp (Complex.I * ((Real.pi * Real.sqrt 6 / 2 : ℝ) : ℂ) *
          (bdActionOfOrder P 4 maxK : ℂ)) = 1 := by
      intro P _
      obtain ⟨M, hM⟩ := bdActionOfOrder_4d_int_mul P maxK
      rw [hM]
      have harg : Complex.I * ((Real.pi * Real.sqrt 6 / 2 : ℝ) : ℂ) *
          (((M : ℝ) * TwoLayerSuppression.bdCoeff4 : ℝ) : ℂ) =
          (M : ℂ) * (2 * Real.pi * Complex.I) := by
        have hreal : (Real.pi * Real.sqrt 6 / 2) * ((M : ℝ) * TwoLayerSuppression.bdCoeff4) =
            (M : ℝ) * (2 * Real.pi) := by
          calc
            (Real.pi * Real.sqrt 6 / 2) * ((M : ℝ) * TwoLayerSuppression.bdCoeff4)
              = (M : ℝ) * bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) := by
                unfold bd4CouplingAngle; ring
            _ = (M : ℝ) * (2 * Real.pi) := by rw [hθ]
        calc
          Complex.I * ((Real.pi * Real.sqrt 6 / 2 : ℝ) : ℂ) *
              (((M : ℝ) * TwoLayerSuppression.bdCoeff4 : ℝ) : ℂ)
            = (((Real.pi * Real.sqrt 6 / 2) *
                ((M : ℝ) * TwoLayerSuppression.bdCoeff4) : ℝ) : ℂ) * Complex.I := by
              push_cast; ring
          _ = (((M : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by rw [hreal]
          _ = (M : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I M
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one]
  have havg : layeredOscillatingAvg4D A B C hAB hAC hBC maxK (Real.pi * Real.sqrt 6 / 2) = 1 := by
    unfold layeredOscillatingAvg4D
    rw [hsum, Complex.norm_natCast]
    exact div_self (Nat.cast_pos.mpr (card_layeredOrdersFinset_pos A B C hAB hAC hBC)).ne'
  exact ⟨hβne, hθ, hcos, hsum, havg⟩

theorem control_empty_bot_or_top_exact {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hEmpty : A = ∅ ∨ C = ∅) (maxK : ℕ) (β : ℝ) :
    rareBadLayeredOrders A B C hAB hAC hBC = ∅ ∧
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) := by
  classical
  have hnoBad : ∀ P : PartialOrder α, ¬ HasFewIntermediaries A C P := by
    intro P ⟨x, hx, y, hy, _⟩
    rcases hEmpty with rfl | rfl
    · exact Finset.notMem_empty x hx
    · exact Finset.notMem_empty y hy
  have hemp : rareBadLayeredOrders A B C hAB hAC hBC = ∅ := by
    unfold rareBadLayeredOrders
    rw [Finset.filter_eq_empty_iff]
    intro P _
    exact hnoBad P
  have hdiff := norm_layeredOscillatingSum4D_sub_pureLink_le A B C hAB hAC hBC maxK β
  rw [hemp, Finset.card_empty, Nat.cast_zero, mul_zero] at hdiff
  have heq : layeredOscillatingSum4D A B C hAB hAC hBC maxK β =
      layeredPureLinkSum4D A B C hAB hAC hBC β :=
    sub_eq_zero.mp (norm_le_zero_iff.mp hdiff)
  have hpure := norm_layeredPureLinkSum4D_div_card A B C hAB hAC hBC β
  rw [heq]
  exact ⟨hemp, hpure.1, hpure.2⟩

assert_no_sorry stdLayers_disjoint
assert_no_sorry stdLayers_card
assert_no_sorry mem_layeredOrdersFinset
assert_no_sorry card_layeredOrdersFinset_eq_ncard
assert_no_sorry card_layeredOrdersFinset
assert_no_sorry card_layeredOrdersFinset_pos
assert_no_sorry bdActionOfOrder_4d_full
assert_no_sorry bdActionOfOrder_4d_eq_three
assert_no_sorry commonIntermediaries_layeredOrder_bot_mid
assert_no_sorry commonIntermediaries_layeredOrder_mid_top
assert_no_sorry mem_commonIntermediaries_layeredOrder_bot_top
assert_no_sorry bdActionOfOrder_4d_of_not_hasFewIntermediaries
assert_no_sorry norm_one_add_exp_neg_I_mul
assert_no_sorry layeredPureLinkSum4D_eq
assert_no_sorry norm_layeredPureLinkSum4D_div_card
assert_no_sorry card_pairFewIntermediariesOrders_div_card
assert_no_sorry card_rareBadLayeredOrders_div_card_le
assert_no_sorry fewIntermediariesPoly_le_cubic
assert_no_sorry norm_layeredOscillatingSum4D_sub_pureLink_le
assert_no_sorry norm_layeredOscillatingSum4D_div_card_le_sharp
assert_no_sorry norm_layeredOscillatingSum4D_div_card_le
assert_no_sorry norm_stdLayeredOscillatingSum4D_div_card_le
assert_no_sorry krLayeredOscillatingAvg4D_tendsto_zero
assert_no_sorry witness_full_4d_action_intervals
assert_no_sorry witness_strict_suppression_4d
assert_no_sorry control_beta_zero_no_suppression
assert_no_sorry control_theta_two_pi_no_suppression
assert_no_sorry control_empty_bot_or_top_exact

assert_pure_kernel finCausalSet
assert_pure_kernel intervalCountOfOrder
assert_pure_kernel bdActionOfOrder
assert_pure_kernel commonIntermediaries
assert_pure_kernel layeredOrdersFinset
assert_pure_kernel bd4CouplingAngle
assert_pure_kernel layeredOscillatingSum4D
assert_pure_kernel layeredOscillatingAvg4D
assert_pure_kernel adjacentLayerLinkCount
assert_pure_kernel layeredPureLinkSum4D
assert_pure_kernel HasFewIntermediaries
assert_pure_kernel pairFewIntermediariesOrders
assert_pure_kernel rareBadLayeredOrders
assert_pure_kernel fewIntermediariesPoly
assert_pure_kernel fewIntermediariesCubic
assert_pure_kernel threeLayerErrorPoly
assert_pure_kernel stdBotLayer
assert_pure_kernel stdMidLayer
assert_pure_kernel stdTopLayer
assert_pure_kernel stdLayers_disjoint
assert_pure_kernel stdLayers_card
assert_pure_kernel stdLayeredOrders
assert_pure_kernel stdLayeredOscillatingSum4D
assert_pure_kernel stdLayeredOscillatingAvg4D
assert_pure_kernel krLayeredOscillatingAvg4D
assert_pure_kernel completeThreeLayerOrder
assert_pure_kernel mem_layeredOrdersFinset
assert_pure_kernel card_layeredOrdersFinset_eq_ncard
assert_pure_kernel card_layeredOrdersFinset
assert_pure_kernel card_layeredOrdersFinset_pos
assert_pure_kernel bdActionOfOrder_4d_full
assert_pure_kernel bdActionOfOrder_4d_eq_three
assert_pure_kernel commonIntermediaries_layeredOrder_bot_mid
assert_pure_kernel commonIntermediaries_layeredOrder_mid_top
assert_pure_kernel mem_commonIntermediaries_layeredOrder_bot_top
assert_pure_kernel bdActionOfOrder_4d_of_not_hasFewIntermediaries
assert_pure_kernel norm_one_add_exp_neg_I_mul
assert_pure_kernel layeredPureLinkSum4D_eq
assert_pure_kernel norm_layeredPureLinkSum4D_div_card
assert_pure_kernel card_pairFewIntermediariesOrders_div_card
assert_pure_kernel card_rareBadLayeredOrders_div_card_le
assert_pure_kernel fewIntermediariesPoly_le_cubic
assert_pure_kernel norm_layeredOscillatingSum4D_sub_pureLink_le
assert_pure_kernel norm_layeredOscillatingSum4D_div_card_le_sharp
assert_pure_kernel norm_layeredOscillatingSum4D_div_card_le
assert_pure_kernel norm_stdLayeredOscillatingSum4D_div_card_le
assert_pure_kernel krLayeredOscillatingAvg4D_tendsto_zero
assert_pure_kernel witness_full_4d_action_intervals
assert_pure_kernel witness_strict_suppression_4d
assert_pure_kernel control_beta_zero_no_suppression
assert_pure_kernel control_theta_two_pi_no_suppression
assert_pure_kernel control_empty_bot_or_top_exact

assert_statement_coupled mem_layeredOrdersFinset [layeredOrdersFinset, ThreeLayer.layeredOrders]
assert_statement_coupled card_layeredOrdersFinset_eq_ncard
  [layeredOrdersFinset, ThreeLayer.layeredOrders]
assert_statement_coupled card_layeredOrdersFinset [layeredOrdersFinset]
assert_statement_coupled bdActionOfOrder_4d_full
  [bdActionOfOrder, TwoLayerSuppression.bdCoeff4, intervalCountOfOrder]
assert_statement_coupled bdActionOfOrder_4d_eq_three [bdActionOfOrder]
assert_statement_coupled commonIntermediaries_layeredOrder_bot_mid
  [commonIntermediaries, ThreeLayer.layeredOrder]
assert_statement_coupled commonIntermediaries_layeredOrder_mid_top
  [commonIntermediaries, ThreeLayer.layeredOrder]
assert_statement_coupled mem_commonIntermediaries_layeredOrder_bot_top
  [commonIntermediaries, ThreeLayer.layeredOrder]
assert_statement_coupled bdActionOfOrder_4d_of_not_hasFewIntermediaries
  [bdActionOfOrder, layeredOrdersFinset, HasFewIntermediaries,
   TwoLayerSuppression.bdCoeff4, adjacentLayerLinkCount]
assert_statement_coupled layeredPureLinkSum4D_eq [layeredPureLinkSum4D, bd4CouplingAngle]
assert_statement_coupled norm_layeredPureLinkSum4D_div_card
  [layeredPureLinkSum4D, layeredOrdersFinset, bd4CouplingAngle]
assert_statement_coupled card_pairFewIntermediariesOrders_div_card
  [pairFewIntermediariesOrders, layeredOrdersFinset, fewIntermediariesPoly]
assert_statement_coupled card_rareBadLayeredOrders_div_card_le
  [rareBadLayeredOrders, layeredOrdersFinset, fewIntermediariesPoly]
assert_statement_coupled fewIntermediariesPoly_le_cubic
  [fewIntermediariesPoly, fewIntermediariesCubic]
assert_statement_coupled norm_layeredOscillatingSum4D_sub_pureLink_le
  [layeredOscillatingSum4D, layeredPureLinkSum4D, rareBadLayeredOrders]
assert_statement_coupled norm_layeredOscillatingSum4D_div_card_le_sharp
  [layeredOscillatingSum4D, layeredOrdersFinset, bd4CouplingAngle, fewIntermediariesPoly]
assert_statement_coupled norm_layeredOscillatingSum4D_div_card_le
  [layeredOscillatingSum4D, layeredOrdersFinset, bd4CouplingAngle, threeLayerErrorPoly]
assert_statement_coupled norm_stdLayeredOscillatingSum4D_div_card_le
  [stdLayeredOscillatingSum4D, stdLayeredOrders, bd4CouplingAngle, threeLayerErrorPoly]
assert_statement_coupled krLayeredOscillatingAvg4D_tendsto_zero
  [krLayeredOscillatingAvg4D, bd4CouplingAngle]
assert_statement_coupled witness_full_4d_action_intervals
  [completeThreeLayerOrder, intervalCountOfOrder, bdActionOfOrder,
   TwoLayerSuppression.bdCoeff4, HasFewIntermediaries]
assert_statement_coupled witness_strict_suppression_4d
  [stdLayeredOscillatingSum4D, stdLayeredOrders, krLayeredOscillatingAvg4D, bd4CouplingAngle]
assert_statement_coupled control_beta_zero_no_suppression
  [layeredOscillatingSum4D, layeredOscillatingAvg4D, layeredOrdersFinset, bd4CouplingAngle]
assert_statement_coupled control_theta_two_pi_no_suppression
  [layeredOscillatingSum4D, layeredOscillatingAvg4D, layeredOrdersFinset, bd4CouplingAngle]
assert_statement_coupled control_empty_bot_or_top_exact
  [rareBadLayeredOrders, layeredOscillatingSum4D, layeredOrdersFinset, bd4CouplingAngle]

end PhysProof.Pregeometry.ThreeLayerOscillatingSum4D
