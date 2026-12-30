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
  sorry

theorem mem_layeredOrdersFinset {α : Type*} [Fintype α]
    {A B C : Finset α} {hAB : Disjoint A B} {hAC : Disjoint A C} {hBC : Disjoint B C}
    {P : PartialOrder α} :
    P ∈ layeredOrdersFinset A B C hAB hAC hBC ↔
      P ∈ ThreeLayer.layeredOrders A B C hAB hAC hBC := by
  sorry

theorem card_layeredOrdersFinset_eq_ncard {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (layeredOrdersFinset A B C hAB hAC hBC).card =
      (ThreeLayer.layeredOrders A B C hAB hAC hBC).ncard := by
  sorry

theorem card_layeredOrdersFinset {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (layeredOrdersFinset A B C hAB hAC hBC).card = 2 ^ (B.card * (A.card + C.card)) := by
  sorry

theorem card_layeredOrdersFinset_pos {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    0 < (layeredOrdersFinset A B C hAB hAC hBC).card := by
  sorry

theorem bdActionOfOrder_4d_full {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) {maxK : ℕ} (hK : 3 ≤ maxK) :
    bdActionOfOrder P 4 maxK =
      TwoLayerSuppression.bdCoeff4 *
        ((Fintype.card α : ℝ)
          - (intervalCountOfOrder P 0 : ℝ)
          + 9 * (intervalCountOfOrder P 1 : ℝ)
          - 16 * (intervalCountOfOrder P 2 : ℝ)
          + 8 * (intervalCountOfOrder P 3 : ℝ)) := by
  sorry

theorem bdActionOfOrder_4d_eq_three {α : Type*} [Fintype α] [DecidableEq α]
    (P : PartialOrder α) {maxK : ℕ} (hK : 3 ≤ maxK) :
    bdActionOfOrder P 4 maxK = bdActionOfOrder P 4 3 := by
  sorry

theorem commonIntermediaries_layeredOrder_bot_mid {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) {x y : α} (hx : x ∈ A) (hy : y ∈ B) :
    commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y = ∅ := by
  sorry

theorem commonIntermediaries_layeredOrder_mid_top {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) {x y : α} (hx : x ∈ B) (hy : y ∈ C) :
    commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y = ∅ := by
  sorry

theorem mem_commonIntermediaries_layeredOrder_bot_top {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (R S : α → α → Prop) {x y : α} (hx : x ∈ A) (hy : y ∈ C) (v : α) :
    v ∈ commonIntermediaries (ThreeLayer.layeredOrder A B C hAB hAC hBC R S) x y ↔
      v ∈ B ∧ R x v ∧ S v y := by
  sorry

theorem bdActionOfOrder_4d_of_not_hasFewIntermediaries {α : Type*} [Fintype α] [DecidableEq α]
    {A B C : Finset α} {hAB : Disjoint A B} {hAC : Disjoint A C} {hBC : Disjoint B C}
    {P : PartialOrder α} (hP : P ∈ layeredOrdersFinset A B C hAB hAC hBC)
    (hgood : ¬ HasFewIntermediaries A C P) (maxK : ℕ) :
    bdActionOfOrder P 4 maxK =
      TwoLayerSuppression.bdCoeff4 *
        ((Fintype.card α : ℝ) - (adjacentLayerLinkCount A B C P : ℝ)) := by
  sorry

theorem norm_one_add_exp_neg_I_mul (θ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (-(Complex.I * (θ : ℂ)))‖ = 2 * |Real.cos (θ / 2)| := by
  sorry

theorem layeredPureLinkSum4D_eq {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (β : ℝ) :
    layeredPureLinkSum4D A B C hAB hAC hBC β =
      Complex.exp (Complex.I * (bd4CouplingAngle β : ℂ) * (Fintype.card α : ℂ)) *
        ((1 : ℂ) + Complex.exp (-(Complex.I * (bd4CouplingAngle β : ℂ)))) ^
          (B.card * (A.card + C.card)) := by
  sorry

theorem norm_layeredPureLinkSum4D_div_card {α : Type*} [Fintype α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (β : ℝ) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredPureLinkSum4D A B C hAB hAC hBC β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) := by
  sorry

theorem card_pairFewIntermediariesOrders_div_card {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    {x y : α} (hx : x ∈ A) (hy : y ∈ C) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ((pairFewIntermediariesOrders A B C hAB hAC hBC x y).card : ℝ) /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
  sorry

theorem card_rareBadLayeredOrders_div_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      (A.card : ℝ) * (C.card : ℝ) * fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
  sorry

theorem fewIntermediariesPoly_le_cubic (b : ℕ) :
    fewIntermediariesPoly b ≤ fewIntermediariesCubic b := by
  sorry

theorem norm_layeredOscillatingSum4D_sub_pureLink_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β -
        layeredPureLinkSum4D A B C hAB hAC hBC β‖ ≤
      2 * ((rareBadLayeredOrders A B C hAB hAC hBC).card : ℝ) := by
  sorry

theorem norm_layeredOscillatingSum4D_div_card_le_sharp {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
        2 * (A.card : ℝ) * (C.card : ℝ) *
          fewIntermediariesPoly B.card * ((3 : ℝ) / 4) ^ B.card := by
  sorry

theorem norm_layeredOscillatingSum4D_div_card_le {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) (β : ℝ) :
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ≤
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) +
        threeLayerErrorPoly A.card B.card C.card * ((3 : ℝ) / 4) ^ B.card := by
  sorry

theorem norm_stdLayeredOscillatingSum4D_div_card_le (a b c maxK : ℕ) (β : ℝ) :
    (0 : ℝ) < ((stdLayeredOrders a b c).card : ℝ) ∧
    (stdLayeredOrders a b c).card = 2 ^ (b * (a + c)) ∧
    ‖stdLayeredOscillatingSum4D a b c maxK β‖ / ((stdLayeredOrders a b c).card : ℝ) ≤
      |Real.cos (bd4CouplingAngle β / 2)| ^ (b * (a + c)) +
        threeLayerErrorPoly a b c * ((3 : ℝ) / 4) ^ b := by
  sorry

theorem krLayeredOscillatingAvg4D_tendsto_zero (maxK : ℕ) {β : ℝ}
    (hβ : |Real.cos (bd4CouplingAngle β / 2)| < 1) :
    Tendsto (fun n : ℕ => krLayeredOscillatingAvg4D n maxK β) atTop (𝓝 0) := by
  sorry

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
  sorry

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
  sorry

theorem control_beta_zero_no_suppression {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) :
    bd4CouplingAngle 0 = 0 ∧
    |Real.cos (bd4CouplingAngle 0 / 2)| = 1 ∧
    layeredOscillatingSum4D A B C hAB hAC hBC maxK 0 =
      ((layeredOrdersFinset A B C hAB hAC hBC).card : ℂ) ∧
    layeredOscillatingAvg4D A B C hAB hAC hBC maxK 0 = 1 := by
  sorry

theorem control_theta_two_pi_no_suppression {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (maxK : ℕ) :
    Real.pi * Real.sqrt 6 / 2 ≠ 0 ∧
    bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) = 2 * Real.pi ∧
    |Real.cos (bd4CouplingAngle (Real.pi * Real.sqrt 6 / 2) / 2)| = 1 ∧
    layeredOscillatingSum4D A B C hAB hAC hBC maxK (Real.pi * Real.sqrt 6 / 2) =
      ((layeredOrdersFinset A B C hAB hAC hBC).card : ℂ) ∧
    layeredOscillatingAvg4D A B C hAB hAC hBC maxK (Real.pi * Real.sqrt 6 / 2) = 1 := by
  sorry

theorem control_empty_bot_or_top_exact {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Finset α) (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hEmpty : A = ∅ ∨ C = ∅) (maxK : ℕ) (β : ℝ) :
    rareBadLayeredOrders A B C hAB hAC hBC = ∅ ∧
    (0 : ℝ) < ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) ∧
    ‖layeredOscillatingSum4D A B C hAB hAC hBC maxK β‖ /
        ((layeredOrdersFinset A B C hAB hAC hBC).card : ℝ) =
      |Real.cos (bd4CouplingAngle β / 2)| ^ (B.card * (A.card + C.card)) := by
  sorry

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
assert_pure_kernel stdLayeredOrders
assert_pure_kernel stdLayeredOscillatingSum4D
assert_pure_kernel stdLayeredOscillatingAvg4D
assert_pure_kernel krLayeredOscillatingAvg4D
assert_pure_kernel completeThreeLayerOrder

end PhysProof.Pregeometry.ThreeLayerOscillatingSum4D
