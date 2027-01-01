import PhysProof.Foundations.InformationTheory.CompassionateDecision

/-! Causal Intervention Separation — Unconfounded xToY/yToX & confounded 2-var binary SCM triple exists: same full-support law, 1/3 TV on do(X=true)/do(Y=true); unconfounded xToY identified if P(X=x)>0; no counterfactuals/understanding. -/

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
  sorry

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
  sorry

end PhysProof.Metatheory.CausalInterventionSeparation
