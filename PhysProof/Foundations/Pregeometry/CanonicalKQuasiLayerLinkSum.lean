import PhysProof.Foundations.Pregeometry.TwoLayerOscillatingSum
import PhysProof.Foundations.Pregeometry.ThreeLayerOrdersDimension

/-! Canonical k-Quasi-Layer Link Action Sum — For the link action (not full 4D BD) at cos(βc₄) ≤ -1/2, the sum over canonical ≤k-quasi-layered orders has norm ≤ (2k-1)^n, o(2D order count); B6 stays open. -/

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
  sorry

theorem linkCount_eq_intervalCount_zero {n : ℕ} (P : PartialOrder (Fin n)) :
    linkCount P =
      @TwoLayerSuppression.intervalCount (Fin n) (TwoLayerOscillatingSum.finCausalSet P)
        inferInstance inferInstance (fun x y => Classical.propDecidable (P.le x y)) 0 := by
  sorry

theorem linkAction4D_eq_bdActionOfOrder_zero {n : ℕ} (P : PartialOrder (Fin n)) :
    linkAction4D P = TwoLayerOscillatingSum.bdActionOfOrder P 4 0 := by
  sorry

theorem canonicalKQuasiLayerOrders_mono {k₁ k₂ n : ℕ} (h : k₁ ≤ k₂) :
    canonicalKQuasiLayerOrders k₁ n ⊆ canonicalKQuasiLayerOrders k₂ n := by
  sorry

theorem canonicalKQuasiLayerOrders_one_eq_singleton (n : ℕ) :
    canonicalKQuasiLayerOrders 1 n = {ThreeLayer.discreteOrder n} := by
  sorry

theorem canonicalKQuasiLayerOrders_two_eq_twoLayerOrders (n : ℕ) :
    canonicalKQuasiLayerOrders 2 n = TwoLayerOscillatingSum.twoLayerOrders n := by
  sorry

theorem canonicalKQLLinkSum_two_eq_twoLayerWeightSum (n : ℕ) (z : ℂ) :
    canonicalKQLLinkSum 2 n z = TwoLayerOscillatingSum.twoLayerWeightSum n z := by
  sorry

theorem canonicalKQLLinkSum_eq_closedForm (k n : ℕ) (z : ℂ) :
    canonicalKQLLinkSum k n z = canonicalKQLLinkClosedForm k n z := by
  sorry

theorem canonicalKQLLinkClosedForm_one (n : ℕ) (z : ℂ) :
    canonicalKQLLinkClosedForm 1 n z = 1 := by
  sorry

theorem canonicalKQLLinkClosedForm_three (n : ℕ) (z : ℂ) :
    canonicalKQLLinkClosedForm 3 n z = canonicalThreeQLLinkClosedForm n z := by
  sorry

theorem norm_canonicalKQLLinkSum_le_pow (k n : ℕ) (hk : 1 ≤ k) {z : ℂ}
    (hz : ‖1 + z‖ ≤ 1) :
    ‖canonicalKQLLinkSum k n z‖ ≤ (2 * (k : ℝ) - 1) ^ n := by
  sorry

theorem canonicalKQLLinkActionSum4D_eq (k n : ℕ) (β : ℝ) :
    canonicalKQLLinkActionSum4D k n β =
      Complex.exp (Complex.I * (β : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ)) *
        canonicalKQLLinkSum k n
          (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4)) := by
  sorry

theorem norm_canonicalKQLLinkActionSum4D_eq (k n : ℕ) (β : ℝ) :
    ‖canonicalKQLLinkActionSum4D k n β‖ =
      ‖canonicalKQLLinkSum k n
        (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4))‖ := by
  sorry

theorem norm_canonicalKQLLinkSum_4d_le (k n : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    ‖canonicalKQLLinkSum k n
      (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4))‖ ≤
      (2 * (k : ℝ) - 1) ^ n := by
  sorry

theorem norm_canonicalKQLLinkActionSum4D_le (k n : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    ‖canonicalKQLLinkActionSum4D k n β‖ ≤ (2 * (k : ℝ) - 1) ^ n := by
  sorry

theorem factorial_le_minkowskiTwoOrderCount (n : ℕ) :
    n.factorial ≤ ThreeLayer.minkowskiTwoOrderCount n := by
  sorry

theorem canonicalKQLLinkAction4DToMinkowskiTwoRatio_le (k n : ℕ) (hk : 1 ≤ k) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (n.factorial : ℝ) ∧
    canonicalKQLLinkAction4DToMinkowskiTwoRatio k n β ≤
      (2 * (k : ℝ) - 1) ^ n / (n.factorial : ℝ) := by
  sorry

theorem canonicalKQLLinkSum_div_minkowskiTwoOrderCount_tendsto_zero (k : ℕ) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    Filter.Tendsto
      (fun n => canonicalKQLLinkSumToMinkowskiTwoRatio k n
        (TwoLayerOscillatingSum.phaseWeight (β * TwoLayerSuppression.bdCoeff4)))
      Filter.atTop (nhds 0) := by
  sorry

theorem canonicalKQLLinkActionSum4D_div_minkowskiTwoOrderCount_tendsto_zero (k : ℕ) {β : ℝ}
    (hcos : Real.cos (β * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    Filter.Tendsto
      (fun n => canonicalKQLLinkAction4DToMinkowskiTwoRatio k n β)
      Filter.atTop (nhds 0) := by
  sorry

theorem two_pow_quarter_sq_le_card_canonicalKQL {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ (canonicalKQuasiLayerOrders k n).card := by
  sorry

theorem two_pow_quarter_sq_le_card_canonicalThreeQL (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ (canonicalKQuasiLayerOrders 3 n).card := by
  sorry

theorem canonicalThreeQLLinkSum_neg_one (n : ℕ) (hn : 1 ≤ n) :
    canonicalKQLLinkSum 3 n (-1) = -((-2 : ℂ) ^ n) + 2 * (-1 : ℂ) ^ n + 1 := by
  sorry

theorem norm_canonicalThreeQLLinkSum_neg_one (n : ℕ) (hn : 1 ≤ n) :
    ‖canonicalKQLLinkSum 3 n (-1)‖ = (2 : ℝ) ^ n - 2 - (-1 : ℝ) ^ n := by
  sorry

theorem witness_chain3_canonicalThreeQL_and_linkAction_ne_fullBD4 :
    ThreeLayer.HasThreeChain chain3Order ∧
    IsCanonicalKQuasiLayer 3 3 chain3Order ∧
    linkCount chain3Order = 2 ∧
    linkAction4D chain3Order = TwoLayerSuppression.bdCoeff4 ∧
    TwoLayerOscillatingSum.bdActionOfOrder chain3Order 4 3 = 10 * TwoLayerSuppression.bdCoeff4 ∧
    linkAction4D chain3Order ≠ TwoLayerOscillatingSum.bdActionOfOrder chain3Order 4 3 := by
  sorry

theorem witness_skipLink4_fullThreeLayer_not_canonicalThreeQL :
    ThreeLayer.FullThreeLayer skipLinkOrder4 ∧
    canonicalRemSet skipLinkOrder4 3 = ∅ ∧
    IsOrderLink skipLinkOrder4 1 3 ∧
    ¬ IsCanonicalKQuasiLayer 3 4 skipLinkOrder4 := by
  sorry

theorem witness_small_canonicalThreeQL_polynomials (z : ℂ) :
    canonicalKQLLinkSum 3 0 z = 1 ∧
    canonicalKQLLinkSum 3 1 z = 1 ∧
    canonicalKQLLinkSum 3 2 z = 1 + 2 * z ∧
    canonicalKQLLinkSum 3 3 z = 1 + 6 * z + 12 * z ^ 2 ∧
    (canonicalKQuasiLayerOrders 3 3).card = 19 ∧
    (canonicalKQuasiLayerOrders 3 4).card = 171 := by
  sorry

theorem witness_4d_linkAction_coupling :
    Real.cos ((Real.pi * Real.sqrt 6 / 4) * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ) ∧
    ‖canonicalKQLLinkActionSum4D 3 3 (Real.pi * Real.sqrt 6 / 4)‖ = 7 ∧
    ‖canonicalKQLLinkActionSum4D 3 4 (Real.pi * Real.sqrt 6 / 4)‖ = 13 ∧
    ‖canonicalKQLLinkActionSum4D 3 4 (Real.pi * Real.sqrt 6 / 4)‖ <
      ((canonicalKQuasiLayerOrders 3 4).card : ℝ) := by
  sorry

theorem negative_control_theta_zero_exceeds_pow (k : ℕ) (hk : 2 ≤ k) :
    -(1 / 2 : ℝ) < Real.cos (0 * TwoLayerSuppression.bdCoeff4) ∧
    (2 * (k : ℝ) - 1) ^ (4 * k) < ‖canonicalKQLLinkActionSum4D k (4 * k) 0‖ := by
  sorry

assert_pure_kernel mem_canonicalKQuasiLayerOrders

end PhysProof.Pregeometry.CanonicalKQuasiLayerLinkSum
