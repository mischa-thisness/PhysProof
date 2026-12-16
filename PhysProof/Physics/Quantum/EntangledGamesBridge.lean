import Mathlib.Util.AssertNoSorry
import OAI.Probability.EntangledGames.Main
import PhysProof.Physics.Quantum.EntangledGames
import PhysProof.Util.AssertPureKernel

/-! Entangled Games Parallel Repetition Bridge — Native exponential threshold parallel-repetition bound on `PhysProof.EntangledGames`. -/

namespace PhysProof.EntangledGames

noncomputable section

def toOaiGame {x y a b : ℕ} (G : Game x y a b) :
    OAI.ThresholdParallelRepetition.Game x y a b where
  questionProb := G.questionProb
  questionProb_nonneg := G.questionProb_nonneg
  questionProb_sum := G.questionProb_sum
  accepts := G.accepts

def toOaiStrategy {X Y A B : Type} [Fintype A] [Fintype B] (S : Strategy X Y A B) :
    OAI.ThresholdParallelRepetition.Strategy X Y A B where
  dimA := S.dimA
  dimB := S.dimB
  state := S.state
  state_unit := S.state_unit
  alice := S.alice
  bob := S.bob
  alice_pos := S.alice_pos
  bob_pos := S.bob_pos
  alice_total := S.alice_total
  bob_total := S.bob_total

def ofOaiStrategy {X Y A B : Type} [Fintype A] [Fintype B]
    (S : OAI.ThresholdParallelRepetition.Strategy X Y A B) :
    Strategy X Y A B where
  dimA := S.dimA
  dimB := S.dimB
  state := S.state
  state_unit := S.state_unit
  alice := S.alice
  bob := S.bob
  alice_pos := S.alice_pos
  bob_pos := S.bob_pos
  alice_total := S.alice_total
  bob_total := S.bob_total

private lemma strategy_born_eq {X Y A B : Type} [Fintype A] [Fintype B]
    (S : Strategy X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    S.born x y a b = (toOaiStrategy S).born x y a b :=
  rfl

private lemma successProbability_eq {x y a b : ℕ} (G : Game x y a b)
    (S : SingleStrategy x y a b) :
    successProbability G S =
      OAI.ThresholdParallelRepetition.successProbability (toOaiGame G) (toOaiStrategy S) :=
  rfl

private lemma entangledValue_eq {x y a b : ℕ} (G : Game x y a b) :
    entangledValue G = OAI.ThresholdParallelRepetition.entangledValue (toOaiGame G) := by
  unfold entangledValue OAI.ThresholdParallelRepetition.entangledValue
  congr 1
  ext r
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨toOaiStrategy S, rfl⟩
  · rintro ⟨S, rfl⟩
    exact ⟨ofOaiStrategy S, rfl⟩

private lemma wins_eq {x y a b k : ℕ} (G : Game x y a b)
    (xs : Fin k → Fin (x + 1)) (ys : Fin k → Fin (y + 1))
    (as : Fin k → Fin (a + 1)) (bs : Fin k → Fin (b + 1)) :
    wins G xs ys as bs =
      OAI.ThresholdParallelRepetition.wins (toOaiGame G) xs ys as bs :=
  rfl

private lemma thresholdProbability_eq {x y a b k : ℕ} (G : Game x y a b) (δ : ℝ)
    (S : RepeatedStrategy x y a b k) :
    thresholdProbability G δ S =
      OAI.ThresholdParallelRepetition.thresholdProbability (toOaiGame G) δ (toOaiStrategy S) := by
  unfold thresholdProbability OAI.ThresholdParallelRepetition.thresholdProbability
  simp only [entangledValue_eq, wins_eq]
  rfl

private lemma thresholdValue_eq {x y a b k : ℕ} (G : Game x y a b) (δ : ℝ) :
    thresholdValue (k := k) G δ =
      OAI.ThresholdParallelRepetition.thresholdValue (k := k) (toOaiGame G) δ := by
  unfold thresholdValue OAI.ThresholdParallelRepetition.thresholdValue
  congr 1
  ext r
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨toOaiStrategy S, (thresholdProbability_eq G δ S).symm⟩
  · rintro ⟨S, rfl⟩
    exact ⟨ofOaiStrategy S, thresholdProbability_eq G δ (ofOaiStrategy S)⟩

theorem threshold_parallel_repetition :
    ∃ κ₀ : ℝ, 0 < κ₀ ∧
      ∀ (x y a b : ℕ) (G : Game x y a b), entangledValue G < 1 →
      ∀ (δ : ℝ), 0 < δ → δ < 1 - entangledValue G →
      ∀ (k : ℕ), 1 ≤ k →
        (∀ S : RepeatedStrategy x y a b k,
          thresholdProbability G δ S ≤
            Real.exp (-κ₀ * δ ^ 13 / (1 + Real.log (((a + 1) * (b + 1) : ℕ) : ℝ)) * k)) ∧
        thresholdValue (k := k) G δ ≤
          Real.exp (-κ₀ * δ ^ 13 / (1 + Real.log (((a + 1) * (b + 1) : ℕ) : ℝ)) * k) := by
  obtain ⟨κ₀, hκ₀, hmain⟩ := OAI.ThresholdParallelRepetition.threshold_parallel_repetition
  refine ⟨κ₀, hκ₀, fun x y a b G hG δ hδ hδv k hk => ?_⟩
  rw [entangledValue_eq] at hG hδv
  obtain ⟨hstrat, hval⟩ := hmain x y a b (toOaiGame G) hG δ hδ hδv k hk
  refine ⟨fun S => ?_, ?_⟩
  · rw [thresholdProbability_eq]
    exact hstrat (toOaiStrategy S)
  · rw [thresholdValue_eq]
    exact hval

assert_no_sorry threshold_parallel_repetition
assert_pure_kernel threshold_parallel_repetition

end

end PhysProof.EntangledGames
