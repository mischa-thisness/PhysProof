import PhysProof.Foundations.InformationTheory.CompassionateDecision
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Causal Intervention Separation — Textbook Pearl rung-2 separation on two yes/no quantities: X causes Y, Y causes X, or a common cause with no arrow between X and Y share a law, not interventions; no counterfactuals or understanding. -/

namespace PhysProof.Metatheory.CausalInterventionSeparation

open Real Finset
open PhysProof.InformationTheory PhysProof.InformationTheory.Bayes PhysProof.CompassionateDecision
open scoped BigOperators

noncomputable def pushforwardFinDist
    {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (p : FinDist α) (f : α → β) : FinDist β where
  prob := fun b => ∑ a : α, if f a = b then p.prob a else 0
  nonneg := fun b => Finset.sum_nonneg fun a _ => by
    split_ifs
    · exact p.nonneg a
    · exact le_rfl
  sum_one := by
    rw [Finset.sum_comm]
    have hinner : ∀ a ∈ (Finset.univ : Finset α),
        (∑ b : β, if f a = b then p.prob a else 0) = p.prob a := by
      intro a _
      simp
    rw [Finset.sum_congr rfl hinner, p.sum_one]

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive BinaryCausalGraph where
  | xToY
  | yToX
  | confounded
  deriving DecidableEq, Repr

set_option genInjectivity false in
set_option genSizeOfSpec false in
inductive BinarySCM (U : Type) [Fintype U] where
  | xToY (noise : FinDist U) (fX : U → Bool) (fY : U → Bool → Bool)
  | yToX (noise : FinDist U) (fY : U → Bool) (fX : U → Bool → Bool)
  | confounded (noise : FinDist U) (fX : U → Bool) (fY : U → Bool)

def BinarySCM.graph {U : Type} [Fintype U] : BinarySCM U → BinaryCausalGraph
  | .xToY _ _ _ => .xToY
  | .yToX _ _ _ => .yToX
  | .confounded _ _ _ => .confounded

noncomputable def BinarySCM.obsDist {U : Type} [Fintype U] :
    BinarySCM U → FinDist (Bool × Bool)
  | .xToY noise fX fY =>
    pushforwardFinDist noise fun u => let x := fX u; (x, fY u x)
  | .yToX noise fY fX =>
    pushforwardFinDist noise fun u => let y := fY u; (fX u y, y)
  | .confounded noise fX fY =>
    pushforwardFinDist noise fun u => (fX u, fY u)

noncomputable def BinarySCM.doXDist {U : Type} [Fintype U] :
    BinarySCM U → Bool → FinDist Bool
  | .xToY noise _ fY, x => pushforwardFinDist noise fun u => fY u x
  | .yToX noise fY _, _ => pushforwardFinDist noise fY
  | .confounded noise _ fY, _ => pushforwardFinDist noise fY

noncomputable def BinarySCM.doYDist {U : Type} [Fintype U] :
    BinarySCM U → Bool → FinDist Bool
  | .xToY noise fX _, _ => pushforwardFinDist noise fX
  | .yToX noise _ fX, y => pushforwardFinDist noise fun u => fX u y
  | .confounded noise fX _, _ => pushforwardFinDist noise fX

noncomputable def unconfoundedXToY
    {UX UY : Type} [Fintype UX] [Fintype UY]
    (pX : FinDist UX) (pY : FinDist UY)
    (fX : UX → Bool) (fY : UY → Bool → Bool) : BinarySCM (UX × UY) :=
  .xToY (pX.prod pY) (fun u => fX u.1) (fun u x => fY u.2 x)

noncomputable def unconfoundedYToX
    {UY UX : Type} [Fintype UY] [Fintype UX]
    (pY : FinDist UY) (pX : FinDist UX)
    (fY : UY → Bool) (fX : UX → Bool → Bool) : BinarySCM (UY × UX) :=
  .yToX (pY.prod pX) (fun u => fY u.1) (fun u y => fX u.2 y)

theorem observational_compression_underdetermines_interventions :
    ∃ (M₁ M₂ M₃ : BinarySCM (Bool × Bool))
      (pX₁ pY₁ pY₂ pX₂ : FinDist Bool)
      (fX₁ : Bool → Bool) (fY₁ : Bool → Bool → Bool)
      (fY₂ : Bool → Bool) (fX₂ : Bool → Bool → Bool)
      (noise₃ : FinDist (Bool × Bool))
      (fX₃ fY₃ : Bool × Bool → Bool),
      M₁ = unconfoundedXToY pX₁ pY₁ fX₁ fY₁ ∧
      M₂ = unconfoundedYToX pY₂ pX₂ fY₂ fX₂ ∧
      M₃ = .confounded noise₃ fX₃ fY₃ ∧
      M₁.graph = .xToY ∧ M₂.graph = .yToX ∧ M₃.graph = .confounded ∧
      M₁.obsDist = M₂.obsDist ∧ M₁.obsDist = M₃.obsDist ∧
      (∀ xy, 0 < M₁.obsDist.prob xy) ∧
      (∀ q : FinDist (Bool × Bool), (∀ xy, 0 < q.prob xy) →
        crossEntropy M₁.obsDist q = crossEntropy M₂.obsDist q ∧
        crossEntropy M₁.obsDist q = crossEntropy M₃.obsDist q ∧
        klDivD M₁.obsDist q = klDivD M₂.obsDist q ∧
        klDivD M₁.obsDist q = klDivD M₃.obsDist q ∧
        (klDivD M₁.obsDist q = 0 ↔ q = M₁.obsDist)) ∧
      (1 / 3 : ℝ) ≤ totalVariation (M₁.doXDist true) (M₂.doXDist true) ∧
      (1 / 3 : ℝ) ≤ totalVariation (M₁.doXDist true) (M₃.doXDist true) ∧
      (1 / 3 : ℝ) ≤ totalVariation (M₂.doYDist true) (M₁.doYDist true) ∧
      (1 / 3 : ℝ) ≤ totalVariation (M₂.doYDist true) (M₃.doYDist true) ∧
      (∃ loss : Bool → ℝ,
        (∀ y, 0 ≤ loss y ∧ loss y ≤ 1) ∧
        (1 / 3 : ℝ) ≤
          |expectation (M₁.doXDist true) loss - expectation (M₂.doXDist true) loss| ∧
        (1 / 3 : ℝ) ≤
          |expectation (M₁.doXDist true) loss - expectation (M₃.doXDist true) loss|) ∧
      (∃ loss : Bool → ℝ,
        (∀ x, 0 ≤ loss x ∧ loss x ≤ 1) ∧
        (1 / 3 : ℝ) ≤
          |expectation (M₂.doYDist true) loss - expectation (M₁.doYDist true) loss| ∧
        (1 / 3 : ℝ) ≤
          |expectation (M₂.doYDist true) loss - expectation (M₃.doYDist true) loss|) := by
  let pHalf : FinDist Bool := fairCoin
  let pBias : FinDist Bool :=
    { prob := fun b => if b then 5 / 6 else 1 / 6
      nonneg := fun b => by cases b <;> norm_num
      sum_one := by rw [Fintype.sum_bool]; norm_num }
  let noise₃ : FinDist (Bool × Bool) :=
    { prob := fun xy => if xy.1 = xy.2 then 5 / 12 else 1 / 12
      nonneg := fun xy => by rcases xy with ⟨x, y⟩; cases x <;> cases y <;> norm_num
      sum_one := by rw [Fintype.sum_prod_type]; simp; norm_num }
  let fX₁ : Bool → Bool := id
  let fY₁ : Bool → Bool → Bool := fun u x => if u then x else !x
  let fY₂ : Bool → Bool := id
  let fX₂ : Bool → Bool → Bool := fun u y => if u then y else !y
  let M₁ : BinarySCM (Bool × Bool) := unconfoundedXToY pHalf pBias fX₁ fY₁
  let M₂ : BinarySCM (Bool × Bool) := unconfoundedYToX pHalf pBias fY₂ fX₂
  let M₃ : BinarySCM (Bool × Bool) := .confounded noise₃ Prod.fst Prod.snd
  have hobs1 : ∀ xy : Bool × Bool, M₁.obsDist.prob xy = noise₃.prob xy := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;>
      simp [M₁, unconfoundedXToY, BinarySCM.obsDist, pushforwardFinDist, FinDist.prod,
        pHalf, fairCoin, pBias, noise₃, fX₁, fY₁, Fintype.sum_prod_type] <;>
      norm_num
  have hobs2 : ∀ xy : Bool × Bool, M₂.obsDist.prob xy = noise₃.prob xy := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;>
      simp [M₂, unconfoundedYToX, BinarySCM.obsDist, pushforwardFinDist, FinDist.prod,
        pHalf, fairCoin, pBias, noise₃, fY₂, fX₂, Fintype.sum_prod_type] <;>
      norm_num
  have hobs3 : ∀ xy : Bool × Bool, M₃.obsDist.prob xy = noise₃.prob xy := by
    rintro ⟨x, y⟩
    cases x <;> cases y <;>
      simp [M₃, BinarySCM.obsDist, pushforwardFinDist, noise₃]
  have hobs12 : M₁.obsDist = M₂.obsDist := FinDist.ext fun xy => by rw [hobs1, hobs2]
  have hobs13 : M₁.obsDist = M₃.obsDist := FinDist.ext fun xy => by rw [hobs1, hobs3]
  have hpos1 : ∀ xy : Bool × Bool, 0 < M₁.obsDist.prob xy := by
    rintro ⟨x, y⟩
    rw [hobs1]
    cases x <;> cases y <;> simp [noise₃]
  have hdoX1 : ∀ y : Bool, (M₁.doXDist true).prob y = if y then 5 / 6 else 1 / 6 := by
    intro y
    cases y <;>
      simp [M₁, unconfoundedXToY, BinarySCM.doXDist, pushforwardFinDist, FinDist.prod,
        pHalf, fairCoin, pBias, fY₁, Fintype.sum_prod_type] <;>
      norm_num
  have hdoX2 : ∀ y : Bool, (M₂.doXDist true).prob y = 1 / 2 := by
    intro y
    cases y <;>
      simp [M₂, unconfoundedYToX, BinarySCM.doXDist, pushforwardFinDist, FinDist.prod,
        pHalf, fairCoin, pBias, fY₂, Fintype.sum_prod_type] <;>
      norm_num
  have hdoX3 : ∀ y : Bool, (M₃.doXDist true).prob y = 1 / 2 := by
    intro y
    cases y <;>
      simp [M₃, BinarySCM.doXDist, pushforwardFinDist, noise₃, Fintype.sum_prod_type] <;>
      norm_num
  have hdoY2 : ∀ x : Bool, (M₂.doYDist true).prob x = if x then 5 / 6 else 1 / 6 := by
    intro x
    cases x <;>
      simp [M₂, unconfoundedYToX, BinarySCM.doYDist, pushforwardFinDist, FinDist.prod,
        pHalf, fairCoin, pBias, fX₂, Fintype.sum_prod_type] <;>
      norm_num
  have hdoY1 : ∀ x : Bool, (M₁.doYDist true).prob x = 1 / 2 := by
    intro x
    cases x <;>
      simp [M₁, unconfoundedXToY, BinarySCM.doYDist, pushforwardFinDist, FinDist.prod,
        pHalf, fairCoin, pBias, fX₁, Fintype.sum_prod_type] <;>
      norm_num
  have hdoY3 : ∀ x : Bool, (M₃.doYDist true).prob x = 1 / 2 := by
    intro x
    cases x <;>
      simp [M₃, BinarySCM.doYDist, pushforwardFinDist, noise₃, Fintype.sum_prod_type] <;>
      norm_num
  refine ⟨M₁, M₂, M₃, pHalf, pBias, pHalf, pBias, fX₁, fY₁, fY₂, fX₂, noise₃, Prod.fst, Prod.snd,
    rfl, rfl, rfl, rfl, rfl, rfl, hobs12, hobs13, hpos1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨by rw [hobs12], by rw [hobs13], by rw [hobs12], by rw [hobs13], ?_⟩
    exact (klDivD_eq_zero_iff M₁.obsDist q hq).trans eq_comm
  · unfold totalVariation
    rw [Fintype.sum_bool, hdoX1 true, hdoX1 false, hdoX2 true, hdoX2 false]
    norm_num
  · unfold totalVariation
    rw [Fintype.sum_bool, hdoX1 true, hdoX1 false, hdoX3 true, hdoX3 false]
    norm_num
  · unfold totalVariation
    rw [Fintype.sum_bool, hdoY2 true, hdoY2 false, hdoY1 true, hdoY1 false]
    norm_num
  · unfold totalVariation
    rw [Fintype.sum_bool, hdoY2 true, hdoY2 false, hdoY3 true, hdoY3 false]
    norm_num
  · refine ⟨fun b => if b then (1 : ℝ) else 0, fun y => by cases y <;> norm_num, ?_, ?_⟩
    · unfold expectation
      rw [Fintype.sum_bool, Fintype.sum_bool, hdoX1 true, hdoX1 false, hdoX2 true, hdoX2 false]
      norm_num
    · unfold expectation
      rw [Fintype.sum_bool, Fintype.sum_bool, hdoX1 true, hdoX1 false, hdoX3 true, hdoX3 false]
      norm_num
  · refine ⟨fun b => if b then (1 : ℝ) else 0, fun x => by cases x <;> norm_num, ?_, ?_⟩
    · unfold expectation
      rw [Fintype.sum_bool, Fintype.sum_bool, hdoY2 true, hdoY2 false, hdoY1 true, hdoY1 false]
      norm_num
    · unfold expectation
      rw [Fintype.sum_bool, Fintype.sum_bool, hdoY2 true, hdoY2 false, hdoY3 true, hdoY3 false]
      norm_num

private theorem unconfoundedXToY_obsDist_prob
    {UX UY : Type} [Fintype UX] [Fintype UY]
    (pX : FinDist UX) (pY : FinDist UY)
    (fX : UX → Bool) (fY : UY → Bool → Bool) (x y : Bool) :
    (unconfoundedXToY pX pY fX fY).obsDist.prob (x, y) =
      (∑ uX : UX, if fX uX = x then pX.prob uX else 0) *
        (∑ uY : UY, if fY uY x = y then pY.prob uY else 0) := by
  change (∑ u : UX × UY,
      if (fX u.1, fY u.2 (fX u.1)) = (x, y) then pX.prob u.1 * pY.prob u.2 else 0) = _
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun uX _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun uY _ => ?_
  by_cases hx : fX uX = x
  · by_cases hy : fY uY x = y <;> simp [hx, hy]
  · simp [hx]

private theorem unconfoundedXToY_obsDist_fst_prob
    {UX UY : Type} [Fintype UX] [Fintype UY]
    (pX : FinDist UX) (pY : FinDist UY)
    (fX : UX → Bool) (fY : UY → Bool → Bool) (x : Bool) :
    (unconfoundedXToY pX pY fX fY).obsDist.fst.prob x =
      ∑ uX : UX, if fX uX = x then pX.prob uX else 0 := by
  rw [FinDist.fst_prob]
  simp_rw [unconfoundedXToY_obsDist_prob]
  rw [← Finset.mul_sum]
  have hsum : (∑ y : Bool, ∑ uY : UY, if fY uY x = y then pY.prob uY else 0) = 1 :=
    (pushforwardFinDist pY (fun uY => fY uY x)).sum_one
  rw [hsum, mul_one]

private theorem unconfoundedXToY_doXDist_prob
    {UX UY : Type} [Fintype UX] [Fintype UY]
    (pX : FinDist UX) (pY : FinDist UY)
    (fX : UX → Bool) (fY : UY → Bool → Bool) (x y : Bool) :
    ((unconfoundedXToY pX pY fX fY).doXDist x).prob y =
      ∑ uY : UY, if fY uY x = y then pY.prob uY else 0 := by
  change (∑ u : UX × UY, if fY u.2 x = y then pX.prob u.1 * pY.prob u.2 else 0) = _
  rw [Fintype.sum_prod_type]
  have hterm : ∀ uX ∈ (Finset.univ : Finset UX),
      (∑ uY : UY, if fY uY x = y then pX.prob uX * pY.prob uY else 0) =
        pX.prob uX * ∑ uY : UY, if fY uY x = y then pY.prob uY else 0 := by
    intro uX _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun uY _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, pX.sum_one, one_mul]

private theorem unconfoundedXToY_doXDist_eq_condSnd
    {UX UY : Type} [Fintype UX] [Fintype UY]
    (pX : FinDist UX) (pY : FinDist UY)
    (fX : UX → Bool) (fY : UY → Bool → Bool) (x : Bool)
    (hx : 0 < (unconfoundedXToY pX pY fX fY).obsDist.fst.prob x) :
    (unconfoundedXToY pX pY fX fY).doXDist x =
      condSnd (unconfoundedXToY pX pY fX fY).obsDist x hx := by
  refine FinDist.ext fun y => ?_
  change ((unconfoundedXToY pX pY fX fY).doXDist x).prob y =
    (unconfoundedXToY pX pY fX fY).obsDist.prob (x, y) /
      (unconfoundedXToY pX pY fX fY).obsDist.fst.prob x
  have hne : (∑ uX : UX, if fX uX = x then pX.prob uX else 0) ≠ 0 := by
    rw [← unconfoundedXToY_obsDist_fst_prob pX pY fX fY x]
    exact hx.ne'
  rw [unconfoundedXToY_obsDist_prob, unconfoundedXToY_obsDist_fst_prob,
    unconfoundedXToY_doXDist_prob]
  exact (mul_div_cancel_left₀ _ hne).symm

theorem unconfounded_known_direction_determines_intervention_control
    {UX₁ UY₁ UX₂ UY₂ : Type}
    [Fintype UX₁] [Fintype UY₁] [Fintype UX₂] [Fintype UY₂]
    (pX₁ : FinDist UX₁) (pY₁ : FinDist UY₁) (fX₁ : UX₁ → Bool) (fY₁ : UY₁ → Bool → Bool)
    (pX₂ : FinDist UX₂) (pY₂ : FinDist UY₂) (fX₂ : UX₂ → Bool) (fY₂ : UY₂ → Bool → Bool)
    (hobs : (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist =
      (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).obsDist)
    (hfullX : ∀ x : Bool, 0 < (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist.fst.prob x) :
    ∀ x : Bool,
      (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).doXDist x =
        condSnd (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist x (hfullX x) ∧
      (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).doXDist x =
        (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).doXDist x ∧
      totalVariation
        ((unconfoundedXToY pX₁ pY₁ fX₁ fY₁).doXDist x)
        ((unconfoundedXToY pX₂ pY₂ fX₂ fY₂).doXDist x) = 0 := by
  intro x
  have h1 : (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).doXDist x =
      condSnd (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist x (hfullX x) :=
    unconfoundedXToY_doXDist_eq_condSnd pX₁ pY₁ fX₁ fY₁ x (hfullX x)
  have hfullX₂ : 0 < (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).obsDist.fst.prob x :=
    hobs ▸ hfullX x
  have h2 : (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).doXDist x =
      condSnd (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).obsDist x hfullX₂ :=
    unconfoundedXToY_doXDist_eq_condSnd pX₂ pY₂ fX₂ fY₂ x hfullX₂
  have hcond : condSnd (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist x (hfullX x) =
      condSnd (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).obsDist x hfullX₂ := by
    refine FinDist.ext fun y => ?_
    change (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist.prob (x, y) /
        (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).obsDist.fst.prob x =
      (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).obsDist.prob (x, y) /
        (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).obsDist.fst.prob x
    rw [hobs]
  have hdo : (unconfoundedXToY pX₁ pY₁ fX₁ fY₁).doXDist x =
      (unconfoundedXToY pX₂ pY₂ fX₂ fY₂).doXDist x :=
    h1.trans (hcond.trans h2.symm)
  refine ⟨h1, hdo, ?_⟩
  rw [hdo]
  simp [totalVariation]

assert_no_sorry observational_compression_underdetermines_interventions
assert_no_sorry unconfounded_known_direction_determines_intervention_control

assert_pure_kernel observational_compression_underdetermines_interventions
assert_pure_kernel unconfounded_known_direction_determines_intervention_control

assert_statement_coupled observational_compression_underdetermines_interventions
  [BinarySCM, unconfoundedXToY, unconfoundedYToX, BinarySCM.obsDist,
   BinarySCM.doXDist, BinarySCM.doYDist, crossEntropy, klDivD, totalVariation, expectation]
assert_statement_coupled unconfounded_known_direction_determines_intervention_control
  [unconfoundedXToY, BinarySCM.obsDist, BinarySCM.doXDist, condSnd, totalVariation]

end PhysProof.Metatheory.CausalInterventionSeparation
