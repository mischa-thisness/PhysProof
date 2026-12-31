import PhysProof.Linter
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.CausalOrderFromBitsLimits
import PhysProof.Foundations.InformationTheory.ShannonEntropy

/-! Causal Order Game — Classical 3-player binary game separating fixed order (5/8), adaptive order (3/4), and non-causal circleRule (1), with 2-player collapse; does not show nature has causal loops or time travel. -/

namespace PhysProof.Pregeometry.CausalOrderGame

open PhysProof.Pregeometry.CausalOrderFromBits PhysProof.InformationTheory
open scoped BigOperators

universe u

def targetBit (j : Fin 3) (x : Fin 3 → Bool) : Bool :=
  !x (j + 1) && x (j + 2)

abbrev winsOn (x : Fin 3 → Bool) (guess : Fin 3 → Bool) : Prop :=
  ∀ j : Fin 3, guess j = targetBit j x

def winCount (play : (Fin 3 → Bool) → (Fin 3 → Bool)) : ℕ :=
  (Finset.univ.filter fun x : Fin 3 → Bool => winsOn x (play x)).card

noncomputable def winProb (play : (Fin 3 → Bool) → (Fin 3 → Bool)) : ℝ :=
  (winCount play : ℝ) / 8

noncomputable def expectedWinProb {ι : Type u} [Fintype ι]
    (d : FinDist ι) (strat : ι → (Fin 3 → Bool) → (Fin 3 → Bool)) : ℝ :=
  ∑ k : ι, d.prob k * winProb (strat k)

theorem winProb_eq_uniform_avg (play : (Fin 3 → Bool) → (Fin 3 → Bool)) :
    winProb play =
      ∑ x : Fin 3 → Bool, (1 / 8 : ℝ) * if winsOn x (play x) then 1 else 0 := by
  sorry

theorem expectedWinProb_eq_joint_avg {ι : Type u} [Fintype ι]
    (d : FinDist ι) (strat : ι → (Fin 3 → Bool) → (Fin 3 → Bool)) :
    expectedWinProb d strat =
      ∑ x : Fin 3 → Bool, (1 / 8 : ℝ) *
        ∑ k : ι, d.prob k * if winsOn x (strat k x) then 1 else 0 := by
  sorry

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure FixedOrderStrategy where
  order : Equiv.Perm (Fin 3)
  firstGuess : Bool → Bool
  secondGuess : Bool → Bool → Bool
  thirdGuess : Bool → Bool → Bool → Bool

def FixedOrderStrategy.play (s : FixedOrderStrategy) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun j =>
    if j = s.order 0 then s.firstGuess (x (s.order 0))
    else if j = s.order 1 then s.secondGuess (x (s.order 0)) (x (s.order 1))
    else s.thirdGuess (x (s.order 0)) (x (s.order 1)) (x (s.order 2))

def RespectsFixedOrder (π : Equiv.Perm (Fin 3))
    (play : (Fin 3 → Bool) → (Fin 3 → Bool)) : Prop :=
  (∀ x y : Fin 3 → Bool, x (π 0) = y (π 0) → play x (π 0) = play y (π 0)) ∧
  (∀ x y : Fin 3 → Bool, x (π 0) = y (π 0) → x (π 1) = y (π 1) →
    play x (π 1) = play y (π 1))

theorem fixedOrderStrategy_respectsFixedOrder (s : FixedOrderStrategy) :
    RespectsFixedOrder s.order s.play := by
  sorry

theorem exists_fixedOrderStrategy_of_respectsFixedOrder (π : Equiv.Perm (Fin 3))
    (play : (Fin 3 → Bool) → (Fin 3 → Bool)) (hord : RespectsFixedOrder π play) :
    ∃ s : FixedOrderStrategy, s.order = π ∧ s.play = play := by
  sorry

theorem fixedOrder_winCount_le (s : FixedOrderStrategy) :
    winCount s.play ≤ 5 := by
  sorry

theorem fixedOrder_winProb_le (s : FixedOrderStrategy) :
    winProb s.play ≤ 5 / 8 := by
  sorry

theorem winProb_le_five_eighths_of_fixedOrder (π : Equiv.Perm (Fin 3))
    (play : (Fin 3 → Bool) → (Fin 3 → Bool)) (hord : RespectsFixedOrder π play) :
    winProb play ≤ 5 / 8 := by
  sorry

theorem mixed_fixedOrder_winProb_le {ι : Type u} [Fintype ι]
    (d : FinDist ι) (s : ι → FixedOrderStrategy) :
    expectedWinProb d (fun k => (s k).play) ≤ 5 / 8 := by
  sorry

def cyclePerm : Equiv.Perm (Fin 3) where
  toFun j := j + 1
  invFun j := j + 2
  left_inv j := by fin_cases j <;> rfl
  right_inv j := by fin_cases j <;> rfl

def fixedOrderWitness : FixedOrderStrategy where
  order := Equiv.refl (Fin 3)
  firstGuess := fun _ => false
  secondGuess := fun x0 _ => x0
  thirdGuess := fun x0 x1 _ => !x0 && x1

def fixedOrderWitnessRot : FixedOrderStrategy where
  order := cyclePerm
  firstGuess := fun _ => false
  secondGuess := fun x0 _ => x0
  thirdGuess := fun x0 x1 _ => !x0 && x1

theorem fixedOrderWitness_winCount :
    winCount fixedOrderWitness.play = 5 := by
  sorry

theorem fixedOrderWitness_winProb :
    winProb fixedOrderWitness.play = 5 / 8 := by
  sorry

theorem uniform_mixed_fixedOrder_achieves_five_eighths :
    expectedWinProb (uniformDist Bool)
      (fun b => (if b then fixedOrderWitness else fixedOrderWitnessRot).play) = 5 / 8 := by
  sorry

def secondPlayer (first : Fin 3) (reverse : Bool) : Fin 3 :=
  if reverse then first + 2 else first + 1

def thirdPlayer (first : Fin 3) (reverse : Bool) : Fin 3 :=
  if reverse then first + 1 else first + 2

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AdaptiveOrderStrategy where
  first : Fin 3
  firstGuess : Bool → Bool
  chooseReverse : Bool → Bool
  secondGuess : Bool → Bool → Bool
  thirdGuess : Bool → Bool → Bool → Bool

def AdaptiveOrderStrategy.second (s : AdaptiveOrderStrategy) (b : Bool) : Fin 3 :=
  secondPlayer s.first (s.chooseReverse b)

def AdaptiveOrderStrategy.third (s : AdaptiveOrderStrategy) (b : Bool) : Fin 3 :=
  thirdPlayer s.first (s.chooseReverse b)

def AdaptiveOrderStrategy.play (s : AdaptiveOrderStrategy) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  fun j =>
    if j = s.first then s.firstGuess (x s.first)
    else if j = s.second (x s.first) then
      s.secondGuess (x s.first) (x (s.second (x s.first)))
    else
      s.thirdGuess (x s.first) (x (s.second (x s.first))) (x (s.third (x s.first)))

def FixedOrderStrategy.toAdaptive (s : FixedOrderStrategy) : AdaptiveOrderStrategy where
  first := s.order 0
  firstGuess := s.firstGuess
  chooseReverse := fun _ => decide (s.order 1 = s.order 0 + 2)
  secondGuess := s.secondGuess
  thirdGuess := s.thirdGuess

theorem fixedOrderStrategy_toAdaptive_play (s : FixedOrderStrategy) :
    s.toAdaptive.play = s.play := by
  sorry

theorem adaptiveOrderStrategy_order_distinct (s : AdaptiveOrderStrategy) (b : Bool) :
    s.second b ≠ s.first ∧ s.third b ≠ s.first ∧ s.third b ≠ s.second b := by
  sorry

theorem adaptiveOrderStrategy_no_future_signaling (s : AdaptiveOrderStrategy) :
    (∀ x y : Fin 3 → Bool, x s.first = y s.first → s.play x s.first = s.play y s.first) ∧
    (∀ x y : Fin 3 → Bool, x s.first = y s.first →
      x (s.second (x s.first)) = y (s.second (x s.first)) →
      s.play x (s.second (x s.first)) = s.play y (s.second (x s.first))) := by
  sorry

theorem exists_adaptiveOrderStrategy_of_causalTree (i₀ : Fin 3) (next : Bool → Fin 3)
    (hnext : ∀ b : Bool, next b ≠ i₀) (play : (Fin 3 → Bool) → (Fin 3 → Bool))
    (hfirst : ∀ x y : Fin 3 → Bool, x i₀ = y i₀ → play x i₀ = play y i₀)
    (hsecond : ∀ x y : Fin 3 → Bool, x i₀ = y i₀ →
      x (next (x i₀)) = y (next (x i₀)) →
      play x (next (x i₀)) = play y (next (x i₀))) :
    ∃ s : AdaptiveOrderStrategy, s.first = i₀ ∧ (∀ b : Bool, s.second b = next b) ∧
      s.play = play := by
  sorry

theorem winCount_le_six_of_blind_first (i₀ : Fin 3)
    (play : (Fin 3 → Bool) → (Fin 3 → Bool))
    (hblind : ∀ x y : Fin 3 → Bool, x i₀ = y i₀ → play x i₀ = play y i₀) :
    winCount play ≤ 6 := by
  sorry

theorem winProb_le_three_fourths_of_blind_first (i₀ : Fin 3)
    (play : (Fin 3 → Bool) → (Fin 3 → Bool))
    (hblind : ∀ x y : Fin 3 → Bool, x i₀ = y i₀ → play x i₀ = play y i₀) :
    winProb play ≤ 3 / 4 := by
  sorry

theorem adaptiveOrder_winCount_le (s : AdaptiveOrderStrategy) :
    winCount s.play ≤ 6 := by
  sorry

theorem adaptiveOrder_winProb_le (s : AdaptiveOrderStrategy) :
    winProb s.play ≤ 3 / 4 := by
  sorry

theorem mixed_adaptiveOrder_winProb_le {ι : Type u} [Fintype ι]
    (d : FinDist ι) (s : ι → AdaptiveOrderStrategy) :
    expectedWinProb d (fun k => (s k).play) ≤ 3 / 4 := by
  sorry

def adaptiveOrderWitness : AdaptiveOrderStrategy where
  first := 0
  firstGuess := fun _ => false
  chooseReverse := fun x0 => x0
  secondGuess := fun _ _ => false
  thirdGuess := fun x0 xSec _ => xor x0 xSec

def adaptiveOrderWitnessRot : AdaptiveOrderStrategy where
  first := 1
  firstGuess := fun _ => false
  chooseReverse := fun x0 => x0
  secondGuess := fun _ _ => false
  thirdGuess := fun x0 xSec _ => xor x0 xSec

theorem adaptiveOrderWitness_winCount :
    winCount adaptiveOrderWitness.play = 6 := by
  sorry

theorem adaptiveOrderWitness_winProb :
    winProb adaptiveOrderWitness.play = 3 / 4 := by
  sorry

theorem adaptiveOrderWitness_not_fixedOrder (π : Equiv.Perm (Fin 3)) :
    ¬ RespectsFixedOrder π adaptiveOrderWitness.play := by
  sorry

theorem uniform_mixed_adaptiveOrder_achieves_three_fourths :
    expectedWinProb (uniformDist Bool)
      (fun b => (if b then adaptiveOrderWitness else adaptiveOrderWitnessRot).play) = 3 / 4 := by
  sorry

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure LocalProcessStrategy where
  send : Fin 3 → Bool → Bool → Bool
  guess : Fin 3 → Bool → Bool → Bool

noncomputable def processPlay
    {ω : Fin 3 → (Fin 3 → Bool) → Bool}
    (hω : Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) ω)
    (strat : LocalProcessStrategy) (x : Fin 3 → Bool) : Fin 3 → Bool :=
  let a := (hω (fun j => strat.send j (x j))).choose
  fun j => strat.guess j (x j) (ω j a)

def forwardAndReport : LocalProcessStrategy where
  send := fun _ xj _ => xj
  guess := fun _ _ inBit => inBit

theorem circleRule_forwardAndReport_fixedPoint (x : Fin 3 → Bool) :
    (circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose = x ∧
    ∀ j : Fin 3,
      circleRule j ((circleRule_consistent (fun j => forwardAndReport.send j (x j))).choose) =
        targetBit j x := by
  sorry

theorem circleRule_forwardAndReport_winsOn (x : Fin 3 → Bool) :
    winsOn x (processPlay circleRule_consistent forwardAndReport x) := by
  sorry

theorem circleRule_forwardAndReport_winCount :
    winCount (processPlay circleRule_consistent forwardAndReport) = 8 := by
  sorry

theorem circleRule_forwardAndReport_winProb :
    winProb (processPlay circleRule_consistent forwardAndReport) = 1 := by
  sorry

theorem circleRule_beats_all_causal_mixtures {ι : Type u} [Fintype ι]
    (d : FinDist ι) (s : ι → AdaptiveOrderStrategy) :
    expectedWinProb d (fun k => (s k).play) <
      winProb (processPlay circleRule_consistent forwardAndReport) := by
  sorry

def sampleInputFailCausal : Fin 3 → Bool :=
  ![false, false, true]

def sampleInputAdaptiveBeatsFixed : Fin 3 → Bool :=
  ![true, true, true]

theorem sample_game_runs :
    ¬ winsOn sampleInputFailCausal (fixedOrderWitness.play sampleInputFailCausal) ∧
    ¬ winsOn sampleInputFailCausal (adaptiveOrderWitness.play sampleInputFailCausal) ∧
    winsOn sampleInputFailCausal
      (processPlay circleRule_consistent forwardAndReport sampleInputFailCausal) ∧
    ¬ winsOn sampleInputAdaptiveBeatsFixed
      (fixedOrderWitness.play sampleInputAdaptiveBeatsFixed) ∧
    winsOn sampleInputAdaptiveBeatsFixed
      (adaptiveOrderWitness.play sampleInputAdaptiveBeatsFixed) := by
  sorry

noncomputable def twoPlayerProcessPlay {I O X A : Fin 2 → Type u}
    {ω : ∀ j : Fin 2, (∀ i, A i) → X j} (hω : Consistent ω)
    (send : ∀ j : Fin 2, I j → X j → A j)
    (guess : ∀ j : Fin 2, I j → X j → O j)
    (x : ∀ j : Fin 2, I j) : ∀ j : Fin 2, O j :=
  let a := (hω (fun j => send j (x j))).choose
  fun j => guess j (x j) (ω j a)

theorem twoPlayer_admits_fixedOrder {X A : Fin 2 → Type u}
    {ω : ∀ j : Fin 2, (∀ i, A i) → X j} (h : AtMostOneOutcome ω) :
    ∃ π : Equiv.Perm (Fin 2),
      (∀ a b : ∀ i, A i, ω (π 0) a = ω (π 0) b) ∧
      (∀ a b : ∀ i, A i, a (π 0) = b (π 0) → ω (π 1) a = ω (π 1) b) := by
  sorry

theorem twoPlayer_processPlay_respects_fixedOrder {I O X A : Fin 2 → Type u}
    {ω : ∀ j : Fin 2, (∀ i, A i) → X j} (hω : Consistent ω) :
    ∃ π : Equiv.Perm (Fin 2),
      ∀ (send : ∀ j : Fin 2, I j → X j → A j)
        (guess : ∀ j : Fin 2, I j → X j → O j)
        (x y : ∀ j : Fin 2, I j),
        x (π 0) = y (π 0) →
          twoPlayerProcessPlay hω send guess x (π 0) =
            twoPlayerProcessPlay hω send guess y (π 0) := by
  sorry

def oneWayBit (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  if j = 1 then a 0 else false

def twoPlayerSwap (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  a (j + 1)

theorem oneWayBit_consistent_and_signaling :
    Consistent (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit ∧
    Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit 0 1 ∧
    ¬ Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) oneWayBit 1 0 := by
  sorry

theorem twoPlayerSwap_not_atMostOneOutcome :
    Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPlayerSwap 0 1 ∧
    Influences (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPlayerSwap 1 0 ∧
    ¬ AtMostOneOutcome (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPlayerSwap := by
  sorry

theorem three_player_causal_order_separation :
    (∀ s : FixedOrderStrategy, winProb s.play ≤ 5 / 8) ∧
    (∀ (ι : Type) [Fintype ι] (d : FinDist ι) (s : ι → FixedOrderStrategy),
      expectedWinProb d (fun k => (s k).play) ≤ 5 / 8) ∧
    (∃ s : FixedOrderStrategy, winProb s.play = 5 / 8) ∧
    (∀ s : AdaptiveOrderStrategy, winProb s.play ≤ 3 / 4) ∧
    (∀ (ι : Type) [Fintype ι] (d : FinDist ι) (s : ι → AdaptiveOrderStrategy),
      expectedWinProb d (fun k => (s k).play) ≤ 3 / 4) ∧
    (∃ s : AdaptiveOrderStrategy, winProb s.play = 3 / 4) ∧
    (Consistent (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule ∧
      winProb (processPlay circleRule_consistent forwardAndReport) = 1) ∧
    (∀ (X A : Fin 2 → Type) (ω : ∀ j : Fin 2, (∀ i, A i) → X j),
      AtMostOneOutcome ω →
        ∃ π : Equiv.Perm (Fin 2),
          (∀ a b : ∀ i, A i, ω (π 0) a = ω (π 0) b) ∧
          (∀ a b : ∀ i, A i, a (π 0) = b (π 0) → ω (π 1) a = ω (π 1) b)) := by
  sorry

end PhysProof.Pregeometry.CausalOrderGame
