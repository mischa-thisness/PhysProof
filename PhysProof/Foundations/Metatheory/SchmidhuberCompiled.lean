import PhysProof.Foundations.AlgorithmicInfo.KolmogorovUncomputable
import PhysProof.Foundations.InformationTheory.CompressionProgress
import PhysProof.Foundations.InformationTheory.BayesMixture
import PhysProof.Foundations.InformationTheory.CuriosityRewards
import PhysProof.Foundations.InformationTheory.PrequentialProgress
import PhysProof.Foundations.InformationTheory.BayesLearnerProgress
import PhysProof.Foundations.InformationTheory.SourceCoding
import PhysProof.Foundations.ItFromBit.ShortGapDetector
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Schmidhuber Compiled — J. Schmidhuber, "Simple Algorithmic Theory of Subjective Beauty, Novelty, Surprise, Interestingness, Attention, Curiosity, Creativity, Art, Science, Music, Jokes", J. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.SchmidhuberCompiled

open PhysProof.InformationTheory
open PhysProof.InformationTheory.Bayes
open PhysProof.InformationTheory.CuriosityRewards
open PhysProof.InformationTheory.CompressionProgress
open PhysProof.InformationTheory.PrequentialProgress
open PhysProof.InformationTheory.BayesLearnerProgress
open PhysProof.KolmogorovUncomputable

inductive SchmidhuberClaim
  | universeHistoryComputable
  | shortestProgramNotFindable
  | incrementalCompressionSearch
  | newtonCompressesFallingApples
  | relativityYieldsFurtherProgress
  | lifelongStreamFitsInBrain
  | storeEverything
  | predictorsAreCompressors
  | rewardIsBitsSaved
  | oldCompressorOnGrownHistory
  | rewardInsideItsOwnHistory
  | controllerMaximisesExpectedProgress
  | maximizeLearningCurveSteepness
  | universalMethodsAndConstantSlowdowns
  | resourceChargedMeasure
  | pastExplanationHelpsFuture
  | curiosityMayKillTheCat
  | symbolsAreByproducts
  | selfSymbolProfits
  | selfSymbolCalledConscious
  | beautyProportionalToBits
  | prototypeFaceIsBeautiful
  | mostBeautifulIsShortest
  | interestingnessIsDerivative
  | beautifulNotNecessarilyInteresting
  | interestingWhileProcessNotOver
  | darkRoomIsBoring
  | whiteNoiseIsBoring
  | traditionalSurpriseRejected
  | boredByApparentlyIncompressible
  | discoveryIsLargeBreakthrough
  | observerIsAParameter
  | musicNeitherFamiliarNorWeird
  | twelveToneRatios
  | wholeShorterThanParts
  | knownJokeNotFunny
  | unsupervisedLearningIsCompression
  | improvementNotError
  | noiseLeavesParametersUnchanged
  | klRewardIsInformationGain
  | ittiBaldiExplainsAttention
  | s4CitationRecords
  | algorithmicZeroSumGames
  | intrinsicSpeedsExternal
  | progressMeasureExamples
  | figuresNeedFewBits
  | computableProgressMeasure
  | rewardStrongestAtFastestImprovement
  | rewardVanishesAtPerfection
  | interpretiveAndHistoricalRemarks
  deriving DecidableEq, Inhabited, Repr, BEq

inductive SchmidhuberVerdict
  | provenInHouse
  | correctedInHouse
  | definitionalReading
  | scopeBoundary
  | citedTheorem
  | empiricallyAnchored
  | selfMeasured
  | permanentGap
  | notFormalized
  | outOfScope
  deriving DecidableEq, Inhabited, Repr, BEq

def classifySchmidhuberClaim : SchmidhuberClaim → SchmidhuberVerdict
  | .universeHistoryComputable            => .outOfScope
  | .shortestProgramNotFindable           => .provenInHouse
  | .incrementalCompressionSearch         => .outOfScope
  | .newtonCompressesFallingApples        => .outOfScope
  | .relativityYieldsFurtherProgress      => .outOfScope
  | .lifelongStreamFitsInBrain            => .outOfScope
  | .storeEverything                      => .outOfScope
  | .predictorsAreCompressors             => .provenInHouse
  | .rewardIsBitsSaved                    => .definitionalReading
  | .oldCompressorOnGrownHistory          => .scopeBoundary
  | .rewardInsideItsOwnHistory            => .notFormalized
  | .controllerMaximisesExpectedProgress  => .notFormalized
  | .maximizeLearningCurveSteepness       => .scopeBoundary
  | .universalMethodsAndConstantSlowdowns => .citedTheorem
  | .resourceChargedMeasure               => .provenInHouse
  | .pastExplanationHelpsFuture           => .scopeBoundary
  | .curiosityMayKillTheCat               => .permanentGap
  | .symbolsAreByproducts                 => .scopeBoundary
  | .selfSymbolProfits                    => .notFormalized
  | .selfSymbolCalledConscious            => .outOfScope
  | .beautyProportionalToBits             => .correctedInHouse
  | .prototypeFaceIsBeautiful             => .outOfScope
  | .mostBeautifulIsShortest              => .definitionalReading
  | .interestingnessIsDerivative          => .definitionalReading
  | .beautifulNotNecessarilyInteresting   => .definitionalReading
  | .interestingWhileProcessNotOver       => .scopeBoundary
  | .darkRoomIsBoring                     => .scopeBoundary
  | .whiteNoiseIsBoring                   => .scopeBoundary
  | .traditionalSurpriseRejected          => .scopeBoundary
  | .boredByApparentlyIncompressible      => .scopeBoundary
  | .discoveryIsLargeBreakthrough         => .outOfScope
  | .observerIsAParameter                 => .scopeBoundary
  | .musicNeitherFamiliarNorWeird         => .outOfScope
  | .twelveToneRatios                     => .outOfScope
  | .wholeShorterThanParts                => .scopeBoundary
  | .knownJokeNotFunny                    => .scopeBoundary
  | .unsupervisedLearningIsCompression    => .scopeBoundary
  | .improvementNotError                  => .provenInHouse
  | .noiseLeavesParametersUnchanged       => .scopeBoundary
  | .klRewardIsInformationGain            => .definitionalReading
  | .ittiBaldiExplainsAttention           => .outOfScope
  | .s4CitationRecords                    => .outOfScope
  | .algorithmicZeroSumGames              => .outOfScope
  | .intrinsicSpeedsExternal              => .outOfScope
  | .progressMeasureExamples              => .scopeBoundary
  | .figuresNeedFewBits                   => .outOfScope
  | .computableProgressMeasure            => .scopeBoundary
  | .rewardStrongestAtFastestImprovement  => .definitionalReading
  | .rewardVanishesAtPerfection           => .scopeBoundary
  | .interpretiveAndHistoricalRemarks     => .outOfScope

theorem shortest_program_unfindable :
    (∀ k : ℕ, ¬ ∃ g : ℕ → ℕ, Computable g ∧
      ∀ x, x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (g x)) 0 ∧
        bitLen (g x) ≤ bitLen (Kc x) + k) ∧
    ¬ Computable Kc :=
  ⟨no_computable_finder_up_to_additive_bits, Kc_not_computable⟩

theorem in_tree_K_not_computable_of_simulates (U : UniversalInterpreter)
    (d : ℕ → List UInt8) (hd : Function.Injective d)
    (s : ℕ → ℕ) (hs : Computable s)
    (hsim : ∀ e x, x ∈ Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code e) 0 →
      U.eval (s e) = some (d x)) :
    ¬ Computable (fun x : ℕ => kolmogorovComplexity U (d x)) :=
  K_not_computable_of_simulates U d hd s hs hsim

theorem predictors_are_codes {α : Type*} [Fintype α] (p q : FinDist α)
    (hq : ∀ i, 0 < q.prob i) :
    (∃ ℓ : α → ℕ, kraftAdmissible ℓ ∧ crossEntropyB p q ≤ L p ℓ ∧ L p ℓ < crossEntropyB p q + 1) ∧
    (∀ ℓ : α → ℕ, kraftAdmissible ℓ → Hb p ≤ L p ℓ) :=
  ⟨crossEntropy_coding_theorem p q hq, fun ℓ h => entropy_le_expected_length p ℓ h⟩

theorem reward_ledger {R : Type*} [AddCommGroup R] (C : ℕ → ℕ → R) (n : ℕ) :
    totalProgress C n = ∑ t ∈ Finset.range n, marginalCost C t + C 0 0 - C n n :=
  totalProgress_eq_marginalCost_add_endpoints C n

theorem per_symbol_reward_total {α : Type*} [Fintype α] (q : ℕ → FinDist α) (x : ℕ → α)
    (n : ℕ) :
    totalProgress (codeLen q x) n
      = ∑ t ∈ Finset.range n, infoContent (q t) (x t) - codeLen q x n n :=
  total_reward_eq q x n

theorem steepness_boundary :
    (∀ (C : ℕ → ℕ → ℝ) (n : ℕ), totalProgress (lazySchedule C n) n - totalProgress C n
      = ∑ t ∈ Finset.range n, ((C 0 (t + 1) - C 0 t) - marginalCost C t)) ∧
    (∀ γ : ℝ, γ < 1 → ∃ (n : ℕ) (C : ℕ → ℕ → ℝ), (∀ s t, 0 ≤ C s t) ∧
      (∀ t, t < n → marginalCost C t ≤ C 0 (t + 1) - C 0 t) ∧
      totalProgress C n < totalProgress (lazySchedule C n) n ∧
      discountedProgress γ (lazySchedule C n) n < discountedProgress γ C n) :=
  ⟨fun C n => procrastination_gap C n, fun γ h1 => discount_reverses_for_every_gamma γ h1⟩

theorem resource_charged_cost_computable :
    (∀ x : ℕ, IsLeast (Set.range (fun t => fuelCost t x)) (KT x)) ∧
    (∃ K : ℕ → ℕ, Computable K ∧ ∀ x, IsLeast (Set.range (fun t => fuelCost t x)) (K x)) ∧
    (Computable KT ∧ ¬ Computable Kc ∧ ∀ x t, bitLen (Kc x) ≤ fuelCost t x) :=
  ⟨KT_isLeast, min_fuelCost_computable, fuel_aware_computable_limit_not⟩

theorem past_helps_future_boundary {X X' Θ : Type*} [Fintype X] [Fintype X'] [Fintype Θ]
    (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X') :
    (0 ≤ ∑ p : X × X', (predJoint w K₁ K₂).prob p *
          ((- Real.log (evidence w K₂ p.2)) - (- Real.log (predAfter w K₁ K₂ p.1 p.2))) ∧
      ∑ p : X × X', (predJoint w K₁ K₂).prob p *
          ((- Real.log (evidence w K₂ p.2)) - (- Real.log (predAfter w K₁ K₂ p.1 p.2)))
        ≤ mutualInfo (mixJoint w K₁)) ∧
    ∑ p : Fin 2 × Fin 2, (fairOrConstK 0).prob p.1 * (fairOrConstK 0).prob p.2 *
        ((- Real.log (evidence (uniformDist (Fin 3)) fairOrConstK p.2))
          - (- Real.log (predAfter (uniformDist (Fin 3)) fairOrConstK fairOrConstK p.1 p.2)))
      < 0 :=
  ⟨expected_logLoss_saving_bounds w K₁ K₂, saving_negative_under_truth⟩

theorem sign_of_beauty :
    (∀ (c : ℝ) (bits : ℕ → ℝ) (t : ℕ), bits (t + 1) < bits t →
      (0 < c * bits (t + 1) - c * bits t ↔ c < 0)) ∧
    (∀ c : ℝ, 0 < c → ∀ bits : ℕ → ℝ,
      (∀ t, 0 ≤ c * bits (t + 1) - c * bits t) ↔ Monotone bits) ∧
    (∀ c : ℝ, 0 < c → ∀ bits : ℕ → ℝ,
      (∀ t, 0 ≤ (-(c * bits (t + 1))) - (-(c * bits t))) ↔ Antitone bits) :=
  ⟨fun c bits t h => interestingness_pos_iff_neg_constant c bits t h,
   fun c hc bits => printed_sign_interest_nonneg_iff c hc bits,
   fun c hc bits => repaired_sign_interest_nonneg_iff c hc bits⟩

theorem integer_bit_count_derivative_vanishes (c : ℝ) (f : ℝ → ℤ) (t d : ℝ)
    (h : HasDerivAt (fun s => c * (f s : ℝ)) d t) : d = 0 :=
  hasDerivAt_const_mul_intCast_eq_zero c f t d h

theorem no_update_no_reward {R : Type*} [AddCommGroup R] (C : ℕ → ℕ → R)
    (hC : ∀ s s' t, C s t = C s' t) (n : ℕ) : totalProgress C n = 0 :=
  constant_predictor_earns_zero C hC n

theorem process_over_boundary :
    (∀ L : ℕ → ℕ, Antitone L → ∃ T, ∀ t, T ≤ t → L (t + 1) = L t) ∧
    (∃ s x, interest s x = 0 ∧ ∃ t, s ≤ t ∧ KcFuel t x < KcFuel s x) ∧
    (∀ c : ℕ, ∃ x t, c ≤ t ∧ 0 < interest t x) :=
  ⟨fun L hL => nat_code_eventually_constant L hL, plateau_before_progress, late_interest⟩

theorem dark_room_three_conventions :
    (∀ t : ℕ, 0 < stepReward darkCode t ∧
      ((t : ℝ) + 1) / ((t : ℝ) + 2) ^ 2 ≤ stepReward darkCode t ∧
      stepReward darkCode t ≤ 1 / ((t : ℝ) + 3)) ∧
    (∀ t : ℕ, 3 ≤ t → stepReward (fun s u => (⌈darkCode s u / Real.log 2⌉₊ : ℤ)) t = 0) ∧
    (∀ t : ℕ, stepReward darkTwoPartCode t < 0) :=
  ⟨fun t => ⟨dark_real_reward_pos t, dark_real_reward_ge t, dark_real_reward_le t⟩,
   fun t ht => dark_integer_bits_zero t ht, dark_two_part_net_neg⟩

theorem white_noise_boundary {X Θ : Type*} [Fintype X] [Fintype Θ] [DecidableEq X] :
    (∀ (w : FinDist Θ) (k : FinDist X), mutualInfo (mixJoint w (fun _ => k)) = 0) ∧
    (∀ p : FinDist X, (∀ d : FinDist (X × X), d.fst = p → mutualInfo d = 0) ↔ H p = 0) ∧
    (∀ (p : FinDist X) (x : X), 0 < p.prob x →
      bayesSurprise (reveal p) x - infoContent (reveal p).snd x = 0) :=
  ⟨fun w k => mutualInfo_mixJoint_const w k, fun p => boring_for_every_observer_iff p,
   fun p x hx => reveal_surprise_minus_model_cost p x hx⟩

theorem surprise_vs_information {X Θ : Type*} [Fintype X] [Fintype Θ] :
    (∀ (w : FinDist Θ) (K : Θ → FinDist X) (x : X) (h : 0 < evidence w K x),
      infoContent (mixJoint w K).fst x
        = infoGain w K x h + ∑ θ, (bayesUpdate w K x h).prob θ * infoContent (K θ) x) ∧
    (∀ d : FinDist (X × Θ), ∑ a, d.fst.prob a * bayesSurprise d a = mutualInfo d) ∧
    (H (mixJoint skewCoin (fun θ : Fin 2 => dirac θ)).fst
        < H (mixJoint skewCoin (fun _ : Fin 2 => uniformDist (Fin 2))).fst ∧
      mutualInfo (mixJoint skewCoin (fun _ : Fin 2 => uniformDist (Fin 2))) = 0 ∧
      mutualInfo (mixJoint skewCoin (fun _ : Fin 2 => uniformDist (Fin 2)))
        < mutualInfo (mixJoint skewCoin (fun θ : Fin 2 => dirac θ))) := by
  refine ⟨fun w K x h => infoContent_eq_infoGain_add_posterior_infoContent w K x h,
    fun d => expected_bayesSurprise_eq_mutualInfo d, ?_⟩
  have hf : (mixJoint skewCoin (fun θ : Fin 2 => dirac θ)).fst = skewCoin := fst_reveal skewCoin
  have hm : mutualInfo (mixJoint skewCoin (fun θ : Fin 2 => dirac θ)) = H skewCoin :=
    mutualInfo_reveal skewCoin
  have h0 := mutualInfo_mixJoint_const skewCoin (uniformDist (Fin 2))
  refine ⟨?_, h0, ?_⟩
  · rw [fst_mixJoint_const, H_uniform_eq_log_card, hf, Fintype.card_fin]
    exact_mod_cast H_skewCoin_lt_log_two
  · rw [h0, hm]
    exact H_skewCoin_pos

theorem apparent_boredom_boundary :
    (∀ g : ℕ → ℕ → ℕ, Computable₂ g → (∀ x, ∃ T, ∀ t, T ≤ t → g t x = Kc x) →
      ¬ ∃ B : ℕ → ℕ, Computable B ∧ ∀ x t, B x ≤ t → g t x = g (B x) x) ∧
    ¬ REPred (fun p : ℕ × ℕ => ∀ t, p.1 ≤ t → KcFuel t p.2 = KcFuel p.1 p.2) ∧
    (∀ x : ℕ, ComputablePred (fun s : ℕ => ∀ t, s ≤ t → KcFuel t x = KcFuel s x)) :=
  ⟨fun g hg hlim => no_computable_boredom_time_any_observer g hg hlim, permanent_not_re,
   permanent_decidable_per_datum⟩

theorem observer_dependence {X : Type*} [Fintype X] (p : FinDist X) :
    (∀ d : FinDist (X × X), d.fst = p → mutualInfo d = 0) ↔ H p = 0 :=
  boring_for_every_observer_iff p

theorem whole_vs_parts {α β : Type*} [Fintype α] [Fintype β] (d : FinDist (α × β)) :
    mutualInfo d = H d.fst + H d.snd - H d ∧ 0 ≤ mutualInfo d :=
  ⟨rfl, mutualInfo_nonneg d⟩

theorem known_joke_boundary {X Θ : Type*} [Fintype X] [Fintype Θ]
    (w : FinDist Θ) (K : Θ → FinDist X) (x : X) (h : 0 < evidence w K x)
    (hdet : ∀ θ, (K θ).prob x = 0 ∨ (K θ).prob x = 1) (hnew : evidence w K x < 1) :
    (0 < infoGain w K x h ∧
      infoGain w K x h = - Real.log (evidence w K x) ∧
      infoGain (bayesUpdate w K x h) K x (evidence_bayesUpdate_pos w K x h) = 0) ∧
    (∃ h' : 0 < evidence (uniformDist (Fin 2)) swingK 0,
      0 < infoGain (bayesUpdate (uniformDist (Fin 2)) swingK 0 h') swingK 0
        (evidence_bayesUpdate_pos (uniformDist (Fin 2)) swingK 0 h')) :=
  ⟨known_joke_not_funny w K x h hdet hnew, retold_noisy_still_informative⟩

theorem cluster_code_chain_rule {X Θ : Type*} [Fintype X] [Fintype Θ]
    (w : FinDist Θ) (K : Θ → FinDist X) :
    H (mixJoint w K) = H w + ∑ θ, w.prob θ * H (K θ) :=
  H_mixJoint w K

theorem error_vs_improvement {X Θ : Type*} [Fintype X] [Fintype Θ] :
    (∀ (w : FinDist Θ) (K : Θ → FinDist X) (x : X) (h : 0 < evidence w K x) (c : ℝ),
      (∀ θ, 0 < w.prob θ → (K θ).prob x = c) →
        infoGain w K x h = 0 ∧ predictionGain w K x h = 0) ∧
    (H (mixJoint skewCoin (fun θ : Fin 2 => dirac θ)).fst
        < H (mixJoint skewCoin (fun _ : Fin 2 => uniformDist (Fin 2))).fst ∧
      mutualInfo (mixJoint skewCoin (fun _ : Fin 2 => uniformDist (Fin 2))) = 0 ∧
      mutualInfo (mixJoint skewCoin (fun _ : Fin 2 => uniformDist (Fin 2)))
        < mutualInfo (mixJoint skewCoin (fun θ : Fin 2 => dirac θ))) := by
  refine ⟨fun w K x h c hc => infoGain_predictionGain_zero_of_const_on_support w K x h c hc, ?_⟩
  have hf : (mixJoint skewCoin (fun θ : Fin 2 => dirac θ)).fst = skewCoin := fst_reveal skewCoin
  have hm : mutualInfo (mixJoint skewCoin (fun θ : Fin 2 => dirac θ)) = H skewCoin :=
    mutualInfo_reveal skewCoin
  have h0 := mutualInfo_mixJoint_const skewCoin (uniformDist (Fin 2))
  refine ⟨?_, h0, ?_⟩
  · rw [fst_mixJoint_const, H_uniform_eq_log_card, hf, Fintype.card_fin]
    exact_mod_cast H_skewCoin_lt_log_two
  · rw [h0, hm]
    exact H_skewCoin_pos

theorem kl_reward_expectation {X Θ : Type*} [Fintype X] [Fintype Θ] :
    (∀ d : FinDist (X × Θ), ∑ a, d.fst.prob a * bayesSurprise d a = mutualInfo d) ∧
    (∀ (w : FinDist Θ) (K : Θ → FinDist X),
      ∑ x, evidence w K x * (if h : 0 < evidence w K x then infoGain w K x h else 0)
        = mutualInfo (mixJoint w K)) :=
  ⟨fun d => expected_bayesSurprise_eq_mutualInfo d,
   fun w K => expected_infoGain_eq_mutualInfo w K⟩

theorem ml_kl_boundary {α : Type*} [Fintype α] [DecidableEq α]
    (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ) (ht : 0 < t)
    (hml : ∀ s (hs : 0 < s), q s = empirical x s hs)
    (hseen : ∃ j < t, x j = x t) :
    (stepReward (codeLen q x) t
        = ((t : ℝ) + 1) * klDivD (empirical x (t + 1) t.succ_pos) (empirical x t ht) ∧
      0 ≤ stepReward (codeLen q x) t) ∧
    stepReward darkCode 0
      ≠ ((0 : ℕ) + 1 : ℝ) * klDivD (laplaceLearner darkStream 1) (laplaceLearner darkStream 0) :=
  ⟨stepReward_genuine_ml q x t ht hml hseen, laplace_reward_ne_history_times_kl_new_old⟩

theorem progress_measure_boundary {α : Type*} [Fintype α] [DecidableEq α] :
    (∀ (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ),
      stepReward (codeLen q x) t
        = ∑ a, (symCount x (t + 1) a : ℝ) * (infoContent (q t) a - infoContent (q (t + 1)) a)) ∧
    (∃ (q : ℕ → FinDist (Fin 2)) (x x' : ℕ → Fin 2),
      stepReward (codeLen q x) 0 ≠ stepReward (codeLen q x') 0) ∧
    ¬ Computable Kc ∧
    (∃ K : ℕ → ℕ, Computable K ∧ ∀ x, IsLeast (Set.range (fun t => fuelCost t x)) (K x)) :=
  ⟨fun q x t => stepReward_eq_sum_counts q x t, stepReward_counts_matter, Kc_not_computable,
   min_fuelCost_computable⟩

theorem reward_is_the_improvement :
    (Real.log ((lateLearner 10).prob 0) - Real.log ((lateLearner 9).prob 0)
      < Real.log ((lateLearner 1).prob 0) - Real.log ((lateLearner 0).prob 0)) ∧
    stepReward (codeLen lateLearner (fun _ => (0 : Fin 2))) 0
      < stepReward (codeLen lateLearner (fun _ => (0 : Fin 2))) 9 :=
  per_symbol_gain_and_history_saving_disagree

theorem reward_vanishing_boundary :
    (∀ C : ℕ → ℕ → ℝ, (∀ s s' t, C s t = C s' t) → ∀ n, totalProgress C n = 0) ∧
    (∀ B : ℝ, ∃ n, B < totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData
      alt_seqEvidence_pos) altData) n) :=
  ⟨fun C hC n => constant_predictor_earns_zero C hC n, alt_total_reward_unbounded⟩

theorem in_class_budget_at_matching_type {α Θ : Type*} [Fintype α] [DecidableEq α] [Fintype Θ]
    (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (hev : ∀ t, 0 < seqEvidence w k x t)
    (θ : Θ) (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) (hn : 0 < n)
    (htype : empirical x n hn = k θ) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n ≤ - Real.log (w.prob θ) :=
  bayes_total_reward_le_prior_surprisal_of_empirical_eq w k x hev θ hw hk n hn htype

theorem noise_budget_boundary {α Θ : Type*} [Fintype α] [Fintype Θ]
    (w : FinDist Θ) (k : Θ → FinDist α) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (a0 : α) (n : ℕ) :
    iidExp (k θ) n (fun y => totalOn w k θ hw hk a0 y)
        ≤ - Real.log (w.prob θ) + ((Fintype.card α : ℝ) - 1) ∧
    (∀ B : ℝ, ∃ m, B < totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins
      altData alt_seqEvidence_pos) altData) m) :=
  ⟨expected_total_reward_le_card w k θ hw hk a0 n, alt_total_reward_unbounded⟩

theorem universeHistoryComputable_verdict :
    classifySchmidhuberClaim .universeHistoryComputable = .outOfScope := rfl

theorem shortestProgramNotFindable_verdict :
    classifySchmidhuberClaim .shortestProgramNotFindable = .provenInHouse := rfl

theorem incrementalCompressionSearch_verdict :
    classifySchmidhuberClaim .incrementalCompressionSearch = .outOfScope := rfl

theorem newtonCompressesFallingApples_verdict :
    classifySchmidhuberClaim .newtonCompressesFallingApples = .outOfScope := rfl

theorem relativityYieldsFurtherProgress_verdict :
    classifySchmidhuberClaim .relativityYieldsFurtherProgress = .outOfScope := rfl

theorem lifelongStreamFitsInBrain_verdict :
    classifySchmidhuberClaim .lifelongStreamFitsInBrain = .outOfScope := rfl

theorem storeEverything_verdict :
    classifySchmidhuberClaim .storeEverything = .outOfScope := rfl

theorem predictorsAreCompressors_verdict :
    classifySchmidhuberClaim .predictorsAreCompressors = .provenInHouse := rfl

theorem rewardIsBitsSaved_verdict :
    classifySchmidhuberClaim .rewardIsBitsSaved = .definitionalReading := rfl

theorem oldCompressorOnGrownHistory_verdict :
    classifySchmidhuberClaim .oldCompressorOnGrownHistory = .scopeBoundary := rfl

theorem rewardInsideItsOwnHistory_verdict :
    classifySchmidhuberClaim .rewardInsideItsOwnHistory = .notFormalized := rfl

theorem controllerMaximisesExpectedProgress_verdict :
    classifySchmidhuberClaim .controllerMaximisesExpectedProgress = .notFormalized := rfl

theorem maximizeLearningCurveSteepness_verdict :
    classifySchmidhuberClaim .maximizeLearningCurveSteepness = .scopeBoundary := rfl

theorem universalMethodsAndConstantSlowdowns_verdict :
    classifySchmidhuberClaim .universalMethodsAndConstantSlowdowns = .citedTheorem := rfl

theorem resourceChargedMeasure_verdict :
    classifySchmidhuberClaim .resourceChargedMeasure = .provenInHouse := rfl

theorem pastExplanationHelpsFuture_verdict :
    classifySchmidhuberClaim .pastExplanationHelpsFuture = .scopeBoundary := rfl

theorem curiosityMayKillTheCat_verdict :
    classifySchmidhuberClaim .curiosityMayKillTheCat = .permanentGap := rfl

theorem symbolsAreByproducts_verdict :
    classifySchmidhuberClaim .symbolsAreByproducts = .scopeBoundary := rfl

theorem selfSymbolProfits_verdict :
    classifySchmidhuberClaim .selfSymbolProfits = .notFormalized := rfl

theorem selfSymbolCalledConscious_verdict :
    classifySchmidhuberClaim .selfSymbolCalledConscious = .outOfScope := rfl

theorem beautyProportionalToBits_verdict :
    classifySchmidhuberClaim .beautyProportionalToBits = .correctedInHouse := rfl

theorem prototypeFaceIsBeautiful_verdict :
    classifySchmidhuberClaim .prototypeFaceIsBeautiful = .outOfScope := rfl

theorem mostBeautifulIsShortest_verdict :
    classifySchmidhuberClaim .mostBeautifulIsShortest = .definitionalReading := rfl

theorem interestingnessIsDerivative_verdict :
    classifySchmidhuberClaim .interestingnessIsDerivative = .definitionalReading := rfl

theorem beautifulNotNecessarilyInteresting_verdict :
    classifySchmidhuberClaim .beautifulNotNecessarilyInteresting = .definitionalReading := rfl

theorem interestingWhileProcessNotOver_verdict :
    classifySchmidhuberClaim .interestingWhileProcessNotOver = .scopeBoundary := rfl

theorem darkRoomIsBoring_verdict :
    classifySchmidhuberClaim .darkRoomIsBoring = .scopeBoundary := rfl

theorem whiteNoiseIsBoring_verdict :
    classifySchmidhuberClaim .whiteNoiseIsBoring = .scopeBoundary := rfl

theorem traditionalSurpriseRejected_verdict :
    classifySchmidhuberClaim .traditionalSurpriseRejected = .scopeBoundary := rfl

theorem boredByApparentlyIncompressible_verdict :
    classifySchmidhuberClaim .boredByApparentlyIncompressible = .scopeBoundary := rfl

theorem discoveryIsLargeBreakthrough_verdict :
    classifySchmidhuberClaim .discoveryIsLargeBreakthrough = .outOfScope := rfl

theorem observerIsAParameter_verdict :
    classifySchmidhuberClaim .observerIsAParameter = .scopeBoundary := rfl

theorem musicNeitherFamiliarNorWeird_verdict :
    classifySchmidhuberClaim .musicNeitherFamiliarNorWeird = .outOfScope := rfl

theorem twelveToneRatios_verdict :
    classifySchmidhuberClaim .twelveToneRatios = .outOfScope := rfl

theorem wholeShorterThanParts_verdict :
    classifySchmidhuberClaim .wholeShorterThanParts = .scopeBoundary := rfl

theorem knownJokeNotFunny_verdict :
    classifySchmidhuberClaim .knownJokeNotFunny = .scopeBoundary := rfl

theorem unsupervisedLearningIsCompression_verdict :
    classifySchmidhuberClaim .unsupervisedLearningIsCompression = .scopeBoundary := rfl

theorem improvementNotError_verdict :
    classifySchmidhuberClaim .improvementNotError = .provenInHouse := rfl

theorem noiseLeavesParametersUnchanged_verdict :
    classifySchmidhuberClaim .noiseLeavesParametersUnchanged = .scopeBoundary := rfl

theorem klRewardIsInformationGain_verdict :
    classifySchmidhuberClaim .klRewardIsInformationGain = .definitionalReading := rfl

theorem ittiBaldiExplainsAttention_verdict :
    classifySchmidhuberClaim .ittiBaldiExplainsAttention = .outOfScope := rfl

theorem s4CitationRecords_verdict :
    classifySchmidhuberClaim .s4CitationRecords = .outOfScope := rfl

theorem algorithmicZeroSumGames_verdict :
    classifySchmidhuberClaim .algorithmicZeroSumGames = .outOfScope := rfl

theorem intrinsicSpeedsExternal_verdict :
    classifySchmidhuberClaim .intrinsicSpeedsExternal = .outOfScope := rfl

theorem progressMeasureExamples_verdict :
    classifySchmidhuberClaim .progressMeasureExamples = .scopeBoundary := rfl

theorem figuresNeedFewBits_verdict :
    classifySchmidhuberClaim .figuresNeedFewBits = .outOfScope := rfl

theorem computableProgressMeasure_verdict :
    classifySchmidhuberClaim .computableProgressMeasure = .scopeBoundary := rfl

theorem rewardStrongestAtFastestImprovement_verdict :
    classifySchmidhuberClaim .rewardStrongestAtFastestImprovement = .definitionalReading := rfl

theorem rewardVanishesAtPerfection_verdict :
    classifySchmidhuberClaim .rewardVanishesAtPerfection = .scopeBoundary := rfl

theorem interpretiveAndHistoricalRemarks_verdict :
    classifySchmidhuberClaim .interpretiveAndHistoricalRemarks = .outOfScope := rfl

def allSchmidhuberClaims : List SchmidhuberClaim :=
  [ .universeHistoryComputable
  , .shortestProgramNotFindable
  , .incrementalCompressionSearch
  , .newtonCompressesFallingApples
  , .relativityYieldsFurtherProgress
  , .lifelongStreamFitsInBrain
  , .storeEverything
  , .predictorsAreCompressors
  , .rewardIsBitsSaved
  , .oldCompressorOnGrownHistory
  , .rewardInsideItsOwnHistory
  , .controllerMaximisesExpectedProgress
  , .maximizeLearningCurveSteepness
  , .universalMethodsAndConstantSlowdowns
  , .resourceChargedMeasure
  , .pastExplanationHelpsFuture
  , .curiosityMayKillTheCat
  , .symbolsAreByproducts
  , .selfSymbolProfits
  , .selfSymbolCalledConscious
  , .beautyProportionalToBits
  , .prototypeFaceIsBeautiful
  , .mostBeautifulIsShortest
  , .interestingnessIsDerivative
  , .beautifulNotNecessarilyInteresting
  , .interestingWhileProcessNotOver
  , .darkRoomIsBoring
  , .whiteNoiseIsBoring
  , .traditionalSurpriseRejected
  , .boredByApparentlyIncompressible
  , .discoveryIsLargeBreakthrough
  , .observerIsAParameter
  , .musicNeitherFamiliarNorWeird
  , .twelveToneRatios
  , .wholeShorterThanParts
  , .knownJokeNotFunny
  , .unsupervisedLearningIsCompression
  , .improvementNotError
  , .noiseLeavesParametersUnchanged
  , .klRewardIsInformationGain
  , .ittiBaldiExplainsAttention
  , .s4CitationRecords
  , .algorithmicZeroSumGames
  , .intrinsicSpeedsExternal
  , .progressMeasureExamples
  , .figuresNeedFewBits
  , .computableProgressMeasure
  , .rewardStrongestAtFastestImprovement
  , .rewardVanishesAtPerfection
  , .interpretiveAndHistoricalRemarks ]

theorem schmidhuber_claims_audit :
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .provenInHouse)).length = 4 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .correctedInHouse)).length = 1 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .definitionalReading)).length = 6 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .scopeBoundary)).length = 17 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .citedTheorem)).length = 1 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .empiricallyAnchored)).length = 0 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .selfMeasured)).length = 0 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .permanentGap)).length = 1 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .notFormalized)).length = 3 ∧
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .outOfScope)).length = 17 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

def bridgedClaims : List SchmidhuberClaim :=
  [ .shortestProgramNotFindable
  , .predictorsAreCompressors
  , .rewardIsBitsSaved
  , .oldCompressorOnGrownHistory
  , .maximizeLearningCurveSteepness
  , .resourceChargedMeasure
  , .pastExplanationHelpsFuture
  , .symbolsAreByproducts
  , .beautyProportionalToBits
  , .mostBeautifulIsShortest
  , .interestingnessIsDerivative
  , .beautifulNotNecessarilyInteresting
  , .interestingWhileProcessNotOver
  , .darkRoomIsBoring
  , .whiteNoiseIsBoring
  , .traditionalSurpriseRejected
  , .boredByApparentlyIncompressible
  , .observerIsAParameter
  , .wholeShorterThanParts
  , .knownJokeNotFunny
  , .unsupervisedLearningIsCompression
  , .improvementNotError
  , .noiseLeavesParametersUnchanged
  , .klRewardIsInformationGain
  , .progressMeasureExamples
  , .computableProgressMeasure
  , .rewardStrongestAtFastestImprovement
  , .rewardVanishesAtPerfection ]

def schmidhuberPermanentGapPointers : List String :=
  [ "PhysProof.Metatheory.HonestGaps.is_implies_ought_gap" ]

example : ∀ c : SchmidhuberClaim, ∃ v : SchmidhuberVerdict, classifySchmidhuberClaim c = v :=
  fun c => ⟨classifySchmidhuberClaim c, rfl⟩

example : allSchmidhuberClaims.length = 50 := rfl

example : 4 + 1 + 6 + 16 + 1 + 0 + 0 + 1 + 4 + 17 = 50 := by decide

example :
    allSchmidhuberClaims.filter (fun c =>
      (classifySchmidhuberClaim c == .provenInHouse) ||
      (classifySchmidhuberClaim c == .correctedInHouse) ||
      (classifySchmidhuberClaim c == .definitionalReading) ||
      (classifySchmidhuberClaim c == .scopeBoundary)) = bridgedClaims := by decide

example :
    (allSchmidhuberClaims.filter (fun c => classifySchmidhuberClaim c == .permanentGap)).length =
      schmidhuberPermanentGapPointers.length := by decide

example :
    (allSchmidhuberClaims.filter (fun c =>
      (classifySchmidhuberClaim c == .provenInHouse) ||
      (classifySchmidhuberClaim c == .correctedInHouse))).length = 5 := by decide

example : 10 ^ 10 * 10 ^ 4 * 6 / 2 = 3 * 10 ^ 9 * 10 ^ 5 := by norm_num

example (C : ℕ → ℕ → ℝ) (t : ℕ) : stepReward C t = C t (t + 1) - C (t + 1) (t + 1) := rfl

end PhysProof.Metatheory.SchmidhuberCompiled

namespace PhysProof.Metatheory.SchmidhuberCompiled
assert_no_sorry classifySchmidhuberClaim
assert_no_sorry allSchmidhuberClaims
assert_no_sorry bridgedClaims
assert_no_sorry schmidhuberPermanentGapPointers
assert_no_sorry schmidhuber_claims_audit
assert_no_sorry shortest_program_unfindable
assert_no_sorry in_tree_K_not_computable_of_simulates
assert_no_sorry predictors_are_codes
assert_no_sorry reward_ledger
assert_no_sorry per_symbol_reward_total
assert_no_sorry steepness_boundary
assert_no_sorry resource_charged_cost_computable
assert_no_sorry past_helps_future_boundary
assert_no_sorry sign_of_beauty
assert_no_sorry integer_bit_count_derivative_vanishes
assert_no_sorry no_update_no_reward
assert_no_sorry process_over_boundary
assert_no_sorry dark_room_three_conventions
assert_no_sorry white_noise_boundary
assert_no_sorry surprise_vs_information
assert_no_sorry apparent_boredom_boundary
assert_no_sorry observer_dependence
assert_no_sorry whole_vs_parts
assert_no_sorry known_joke_boundary
assert_no_sorry cluster_code_chain_rule
assert_no_sorry error_vs_improvement
assert_no_sorry kl_reward_expectation
assert_no_sorry ml_kl_boundary
assert_no_sorry progress_measure_boundary
assert_no_sorry reward_is_the_improvement
assert_no_sorry reward_vanishing_boundary
assert_no_sorry in_class_budget_at_matching_type
assert_no_sorry noise_budget_boundary
assert_no_sorry universeHistoryComputable_verdict
assert_no_sorry shortestProgramNotFindable_verdict
assert_no_sorry incrementalCompressionSearch_verdict
assert_no_sorry newtonCompressesFallingApples_verdict
assert_no_sorry relativityYieldsFurtherProgress_verdict
assert_no_sorry lifelongStreamFitsInBrain_verdict
assert_no_sorry storeEverything_verdict
assert_no_sorry predictorsAreCompressors_verdict
assert_no_sorry rewardIsBitsSaved_verdict
assert_no_sorry oldCompressorOnGrownHistory_verdict
assert_no_sorry rewardInsideItsOwnHistory_verdict
assert_no_sorry controllerMaximisesExpectedProgress_verdict
assert_no_sorry maximizeLearningCurveSteepness_verdict
assert_no_sorry universalMethodsAndConstantSlowdowns_verdict
assert_no_sorry resourceChargedMeasure_verdict
assert_no_sorry pastExplanationHelpsFuture_verdict
assert_no_sorry curiosityMayKillTheCat_verdict
assert_no_sorry symbolsAreByproducts_verdict
assert_no_sorry selfSymbolProfits_verdict
assert_no_sorry selfSymbolCalledConscious_verdict
assert_no_sorry beautyProportionalToBits_verdict
assert_no_sorry prototypeFaceIsBeautiful_verdict
assert_no_sorry mostBeautifulIsShortest_verdict
assert_no_sorry interestingnessIsDerivative_verdict
assert_no_sorry beautifulNotNecessarilyInteresting_verdict
assert_no_sorry interestingWhileProcessNotOver_verdict
assert_no_sorry darkRoomIsBoring_verdict
assert_no_sorry whiteNoiseIsBoring_verdict
assert_no_sorry traditionalSurpriseRejected_verdict
assert_no_sorry boredByApparentlyIncompressible_verdict
assert_no_sorry discoveryIsLargeBreakthrough_verdict
assert_no_sorry observerIsAParameter_verdict
assert_no_sorry musicNeitherFamiliarNorWeird_verdict
assert_no_sorry twelveToneRatios_verdict
assert_no_sorry wholeShorterThanParts_verdict
assert_no_sorry knownJokeNotFunny_verdict
assert_no_sorry unsupervisedLearningIsCompression_verdict
assert_no_sorry improvementNotError_verdict
assert_no_sorry noiseLeavesParametersUnchanged_verdict
assert_no_sorry klRewardIsInformationGain_verdict
assert_no_sorry ittiBaldiExplainsAttention_verdict
assert_no_sorry s4CitationRecords_verdict
assert_no_sorry algorithmicZeroSumGames_verdict
assert_no_sorry intrinsicSpeedsExternal_verdict
assert_no_sorry progressMeasureExamples_verdict
assert_no_sorry figuresNeedFewBits_verdict
assert_no_sorry computableProgressMeasure_verdict
assert_no_sorry rewardStrongestAtFastestImprovement_verdict
assert_no_sorry rewardVanishesAtPerfection_verdict
assert_no_sorry interpretiveAndHistoricalRemarks_verdict
assert_pure_kernel classifySchmidhuberClaim
assert_pure_kernel allSchmidhuberClaims
assert_pure_kernel bridgedClaims
assert_pure_kernel schmidhuberPermanentGapPointers
assert_pure_kernel schmidhuber_claims_audit
assert_pure_kernel shortest_program_unfindable
assert_pure_kernel in_tree_K_not_computable_of_simulates
assert_pure_kernel predictors_are_codes
assert_pure_kernel reward_ledger
assert_pure_kernel per_symbol_reward_total
assert_pure_kernel steepness_boundary
assert_pure_kernel resource_charged_cost_computable
assert_pure_kernel past_helps_future_boundary
assert_pure_kernel sign_of_beauty
assert_pure_kernel integer_bit_count_derivative_vanishes
assert_pure_kernel no_update_no_reward
assert_pure_kernel process_over_boundary
assert_pure_kernel dark_room_three_conventions
assert_pure_kernel white_noise_boundary
assert_pure_kernel surprise_vs_information
assert_pure_kernel apparent_boredom_boundary
assert_pure_kernel observer_dependence
assert_pure_kernel whole_vs_parts
assert_pure_kernel known_joke_boundary
assert_pure_kernel cluster_code_chain_rule
assert_pure_kernel error_vs_improvement
assert_pure_kernel kl_reward_expectation
assert_pure_kernel ml_kl_boundary
assert_pure_kernel progress_measure_boundary
assert_pure_kernel reward_is_the_improvement
assert_pure_kernel reward_vanishing_boundary
assert_pure_kernel in_class_budget_at_matching_type
assert_pure_kernel noise_budget_boundary
assert_pure_kernel universeHistoryComputable_verdict
assert_pure_kernel shortestProgramNotFindable_verdict
assert_pure_kernel incrementalCompressionSearch_verdict
assert_pure_kernel newtonCompressesFallingApples_verdict
assert_pure_kernel relativityYieldsFurtherProgress_verdict
assert_pure_kernel lifelongStreamFitsInBrain_verdict
assert_pure_kernel storeEverything_verdict
assert_pure_kernel predictorsAreCompressors_verdict
assert_pure_kernel rewardIsBitsSaved_verdict
assert_pure_kernel oldCompressorOnGrownHistory_verdict
assert_pure_kernel rewardInsideItsOwnHistory_verdict
assert_pure_kernel controllerMaximisesExpectedProgress_verdict
assert_pure_kernel maximizeLearningCurveSteepness_verdict
assert_pure_kernel universalMethodsAndConstantSlowdowns_verdict
assert_pure_kernel resourceChargedMeasure_verdict
assert_pure_kernel pastExplanationHelpsFuture_verdict
assert_pure_kernel curiosityMayKillTheCat_verdict
assert_pure_kernel symbolsAreByproducts_verdict
assert_pure_kernel selfSymbolProfits_verdict
assert_pure_kernel selfSymbolCalledConscious_verdict
assert_pure_kernel beautyProportionalToBits_verdict
assert_pure_kernel prototypeFaceIsBeautiful_verdict
assert_pure_kernel mostBeautifulIsShortest_verdict
assert_pure_kernel interestingnessIsDerivative_verdict
assert_pure_kernel beautifulNotNecessarilyInteresting_verdict
assert_pure_kernel interestingWhileProcessNotOver_verdict
assert_pure_kernel darkRoomIsBoring_verdict
assert_pure_kernel whiteNoiseIsBoring_verdict
assert_pure_kernel traditionalSurpriseRejected_verdict
assert_pure_kernel boredByApparentlyIncompressible_verdict
assert_pure_kernel discoveryIsLargeBreakthrough_verdict
assert_pure_kernel observerIsAParameter_verdict
assert_pure_kernel musicNeitherFamiliarNorWeird_verdict
assert_pure_kernel twelveToneRatios_verdict
assert_pure_kernel wholeShorterThanParts_verdict
assert_pure_kernel knownJokeNotFunny_verdict
assert_pure_kernel unsupervisedLearningIsCompression_verdict
assert_pure_kernel improvementNotError_verdict
assert_pure_kernel noiseLeavesParametersUnchanged_verdict
assert_pure_kernel klRewardIsInformationGain_verdict
assert_pure_kernel ittiBaldiExplainsAttention_verdict
assert_pure_kernel s4CitationRecords_verdict
assert_pure_kernel algorithmicZeroSumGames_verdict
assert_pure_kernel intrinsicSpeedsExternal_verdict
assert_pure_kernel progressMeasureExamples_verdict
assert_pure_kernel figuresNeedFewBits_verdict
assert_pure_kernel computableProgressMeasure_verdict
assert_pure_kernel rewardStrongestAtFastestImprovement_verdict
assert_pure_kernel rewardVanishesAtPerfection_verdict
assert_pure_kernel interpretiveAndHistoricalRemarks_verdict
end PhysProof.Metatheory.SchmidhuberCompiled
