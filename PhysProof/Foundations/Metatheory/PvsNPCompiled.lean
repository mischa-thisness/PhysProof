import PhysProof.Foundations.Complexity.PolyTime
import PhysProof.Foundations.Complexity.PolyTimeClosure
import PhysProof.Foundations.Complexity.BoundedVerificationAsymmetry
import PhysProof.Foundations.Complexity.RandomSAT
import PhysProof.Foundations.Complexity.PhysicalSearchBudget
import PhysProof.Foundations.Interpretability.VerificationAsymmetry
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! P versus NP, Compiled (the polynomial haystack) — P versus NP compiled into a machine-checkable register-sort. Companion paper: The Polynomial Haystack, Compiled. -/

set_option linter.style.longLine false

namespace PhysProof.Metatheory.PvsNPCompiled

open PhysProof.Complexity
open PhysProof.RandomSAT
open Filter Topology

inductive PvsNPClaim
  | pSubsetNP
  | pEqNPIffNPSubsetP
  | pNeNP
  | cookLevin
  | karpThreeSat
  | modelRobustness
  | closureProperties
  | unboundedAsymmetry
  | boundedSearchIsFinite
  | finiteDataDoesNotFixGrowth
  | polynomialBelowExponential
  | clauseFalsifiedOneEighth
  | firstMomentBound
  | firstMomentThreshold
  | rigorousBracket
  | cavityPrediction
  | thresholdConstantExists
  | easyHardEasy
  | firstMomentCellN60
  | searchVerifyRatio
  | bruteForceExceedsUniverse
  | bruteForceExceedsLaptop
  | groverOptimal
  | physicalNPHardness
  deriving DecidableEq, Inhabited, Repr, BEq

inductive PvsNPVerdict
  | provenInHouse
  | citedTheorem
  | empiricallyAnchored
  | selfMeasured
  | openProblem
  | permanentGap
  | outOfScope
  deriving DecidableEq, Inhabited, Repr, BEq

def classifyPvsNPClaim : PvsNPClaim → PvsNPVerdict
  | .pSubsetNP                  => .provenInHouse
  | .pEqNPIffNPSubsetP          => .provenInHouse
  | .pNeNP                      => .openProblem
  | .cookLevin                  => .citedTheorem
  | .karpThreeSat               => .citedTheorem
  | .modelRobustness            => .citedTheorem
  | .closureProperties          => .outOfScope
  | .unboundedAsymmetry         => .provenInHouse
  | .boundedSearchIsFinite      => .provenInHouse
  | .finiteDataDoesNotFixGrowth => .provenInHouse
  | .polynomialBelowExponential => .provenInHouse
  | .clauseFalsifiedOneEighth   => .provenInHouse
  | .firstMomentBound           => .provenInHouse
  | .firstMomentThreshold       => .provenInHouse
  | .rigorousBracket            => .citedTheorem
  | .cavityPrediction           => .outOfScope
  | .thresholdConstantExists    => .openProblem
  | .easyHardEasy               => .empiricallyAnchored
  | .firstMomentCellN60         => .selfMeasured
  | .searchVerifyRatio          => .selfMeasured
  | .bruteForceExceedsUniverse  => .provenInHouse
  | .bruteForceExceedsLaptop    => .provenInHouse
  | .groverOptimal              => .citedTheorem
  | .physicalNPHardness         => .permanentGap

inductive ThresholdSampling
  | distinctVariables
  | repeatedVariables
  deriving DecidableEq

def classifyThresholdSampling : ThresholdSampling → PvsNPVerdict
  | .distinctVariables => .citedTheorem
  | .repeatedVariables => .openProblem

theorem threshold_models_audit :
    classifyThresholdSampling .distinctVariables = .citedTheorem ∧
    classifyThresholdSampling .repeatedVariables = .openProblem := by
  exact ⟨rfl, rfl⟩

assert_pure_kernel threshold_models_audit

theorem p_within_np : ∀ L : DecisionProblem, InP L → InNP L := p_subset_np

theorem p_eq_np_iff_np_within_p :
    (∀ L : DecisionProblem, InNP L → InP L) ↔ (∀ L : DecisionProblem, InP L ↔ InNP L) :=
  p_eq_np_iff

theorem unbounded_needle_and_haystack :
    Computable (fun p : (ℕ × Nat.Partrec.Code) × ℕ => Nat.Partrec.Code.evaln p.1.1 p.1.2 p.2) ∧
    ∀ n, ¬ ComputablePred (fun c : Nat.Partrec.Code => (Nat.Partrec.Code.eval c n).Dom) :=
  PhysProof.Interpretability.verification_asymmetry

theorem polynomial_haystack_is_finite (V : List Bool → Bool) (k : ℕ) (x : List Bool) :
    ((∃ u : List Bool, u.length = k ∧ V (x ++ u) = true) ↔
      ∃ u : List.Vector Bool k, V (x ++ u.1) = true) ∧
    Fintype.card (List.Vector Bool k) = 2 ^ k :=
  bounded_search_is_finite V k x

theorem finite_table_does_not_fix_growth (N : ℕ) :
    ∃ f g : ℕ → ℕ, (∀ n ≤ N, f n = g n) ∧
      (∃ p : Polynomial ℕ, ∀ n, f n ≤ p.eval n) ∧
      ∀ p : Polynomial ℕ, ∃ n, p.eval n < g n :=
  agree_below_not_determine_growth N

theorem every_polynomial_falls_below_two_pow (p : Polynomial ℕ) (M : ℕ) :
    ∃ n, M < n ∧ p.eval n < 2 ^ n :=
  Polynomial.exists_lt_two_pow p M

theorem one_clause_in_eight_is_falsified (n : ℕ) (σ : Fin n → Bool) :
    8 * (Finset.univ.filter (fun c : Clause3 n => satisfies σ c = false)).card =
      Fintype.card (Clause3 n) := by
  rw [falsified_card, card_Clause3]
  ring

theorem first_moment_bound_holds (n m : ℕ) (hn : 0 < n) :
    satProb n m ≤ 2 ^ n * (7 / 8 : ℚ) ^ m :=
  satProb_le n m hn

theorem first_moment_threshold_bracketed :
    (∀ α : ℝ, Real.log 2 / Real.log (8 / 7) < α →
      Tendsto (fun n : ℕ => (2 : ℝ) ^ n * (7 / 8 : ℝ) ^ (α * n)) atTop (𝓝 0)) ∧
    ((519 / 100 : ℝ) < Real.log 2 / Real.log (8 / 7) ∧ Real.log 2 / Real.log (8 / 7) < 52 / 10) :=
  ⟨fun α hα => first_moment_tendsto_zero α hα, first_moment_constant_bracket⟩

theorem brute_force_leaves_the_universe (n : ℕ) (hn : 399 ≤ n) :
    universeOps_lloyd2002 < 2 ^ n :=
  brute_force_exceeds_universe n hn

theorem brute_force_leaves_the_laptop (n : ℕ) (hn : 228 ≤ n) :
    laptopLifetimeOps < 2 ^ n :=
  brute_force_exceeds_laptop_lifetime n hn

theorem pSubsetNP_verdict : classifyPvsNPClaim .pSubsetNP = .provenInHouse := rfl

theorem pEqNPIffNPSubsetP_verdict :
    classifyPvsNPClaim .pEqNPIffNPSubsetP = .provenInHouse := rfl

theorem pNeNP_verdict : classifyPvsNPClaim .pNeNP = .openProblem := rfl

theorem cookLevin_verdict : classifyPvsNPClaim .cookLevin = .citedTheorem := rfl

theorem karpThreeSat_verdict : classifyPvsNPClaim .karpThreeSat = .citedTheorem := rfl

theorem modelRobustness_verdict :
    classifyPvsNPClaim .modelRobustness = .citedTheorem := rfl

theorem closureProperties_verdict :
    classifyPvsNPClaim .closureProperties = .outOfScope := rfl

theorem closureProperties_now :
    (∀ L : DecisionProblem, InP L → InP (fun x => !(L x))) ∧
    (∀ (L : DecisionProblem) (f : List Bool → List Bool), InP L →
      Nonempty (Turing.TM2ComputableInPolyTime id id f) → InP (L ∘ f)) := by
  constructor
  · exact fun _ h => h.complement
  · rintro L f hL ⟨hf⟩
    exact hL.precompose hf

assert_pure_kernel closureProperties_now

theorem unboundedAsymmetry_verdict :
    classifyPvsNPClaim .unboundedAsymmetry = .provenInHouse := rfl

theorem boundedSearchIsFinite_verdict :
    classifyPvsNPClaim .boundedSearchIsFinite = .provenInHouse := rfl

theorem finiteDataDoesNotFixGrowth_verdict :
    classifyPvsNPClaim .finiteDataDoesNotFixGrowth = .provenInHouse := rfl

theorem polynomialBelowExponential_verdict :
    classifyPvsNPClaim .polynomialBelowExponential = .provenInHouse := rfl

theorem clauseFalsifiedOneEighth_verdict :
    classifyPvsNPClaim .clauseFalsifiedOneEighth = .provenInHouse := rfl

theorem firstMomentBound_verdict :
    classifyPvsNPClaim .firstMomentBound = .provenInHouse := rfl

theorem firstMomentThreshold_verdict :
    classifyPvsNPClaim .firstMomentThreshold = .provenInHouse := rfl

theorem rigorousBracket_verdict :
    classifyPvsNPClaim .rigorousBracket = .citedTheorem := rfl

theorem cavityPrediction_verdict :
    classifyPvsNPClaim .cavityPrediction = .outOfScope := rfl

theorem thresholdConstantExists_verdict :
    classifyPvsNPClaim .thresholdConstantExists = .openProblem := rfl

theorem easyHardEasy_verdict :
    classifyPvsNPClaim .easyHardEasy = .empiricallyAnchored := rfl

theorem firstMomentCellN60_verdict :
    classifyPvsNPClaim .firstMomentCellN60 = .selfMeasured := rfl

theorem searchVerifyRatio_verdict :
    classifyPvsNPClaim .searchVerifyRatio = .selfMeasured := rfl

theorem bruteForceExceedsUniverse_verdict :
    classifyPvsNPClaim .bruteForceExceedsUniverse = .provenInHouse := rfl

theorem bruteForceExceedsLaptop_verdict :
    classifyPvsNPClaim .bruteForceExceedsLaptop = .provenInHouse := rfl

theorem groverOptimal_verdict : classifyPvsNPClaim .groverOptimal = .citedTheorem := rfl

theorem physicalNPHardness_verdict :
    classifyPvsNPClaim .physicalNPHardness = .permanentGap := rfl

def allPvsNPClaims : List PvsNPClaim :=
  [ .pSubsetNP
  , .pEqNPIffNPSubsetP
  , .pNeNP
  , .cookLevin
  , .karpThreeSat
  , .modelRobustness
  , .closureProperties
  , .unboundedAsymmetry
  , .boundedSearchIsFinite
  , .finiteDataDoesNotFixGrowth
  , .polynomialBelowExponential
  , .clauseFalsifiedOneEighth
  , .firstMomentBound
  , .firstMomentThreshold
  , .rigorousBracket
  , .cavityPrediction
  , .thresholdConstantExists
  , .easyHardEasy
  , .firstMomentCellN60
  , .searchVerifyRatio
  , .bruteForceExceedsUniverse
  , .bruteForceExceedsLaptop
  , .groverOptimal
  , .physicalNPHardness ]

theorem pvsnp_claims_audit :
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .provenInHouse)).length = 11 ∧
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .citedTheorem)).length = 5 ∧
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .empiricallyAnchored)).length = 1 ∧
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .selfMeasured)).length = 2 ∧
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .openProblem)).length = 2 ∧
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .permanentGap)).length = 1 ∧
    (allPvsNPClaims.filter (fun c => classifyPvsNPClaim c == .outOfScope)).length = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

theorem p_ne_np_open : PNeNP := by
  sorry

theorem three_sat_threshold_constant_open :
    ∃ αc : ℝ, 0 < αc ∧ ∀ ε > 0,
      Tendsto (fun n : ℕ => (satProb n ⌊(αc - ε) * n⌋₊ : ℝ)) atTop (𝓝 1) ∧
      Tendsto (fun n : ℕ => (satProb n ⌊(αc + ε) * n⌋₊ : ℝ)) atTop (𝓝 0) := by
  sorry

structure PhysicalModel where
  solvesPoly : DecisionProblem → Prop
  extendsP : ∀ L, InP L → solvesPoly L

theorem physical_np_hardness_open :
    ∃ (Realizable : PhysicalModel → Prop), (∃ M, Realizable M) ∧
      ∀ M, Realizable M → ∀ L, InNP L → M.solvesPoly L → InP L := by
  sorry

def pvsnpPermanentGaps : List String :=
  [ "p_ne_np_open"
  , "three_sat_threshold_constant_open"
  , "physical_np_hardness_open" ]

example : ∀ c : PvsNPClaim, ∃ v : PvsNPVerdict, classifyPvsNPClaim c = v :=
  fun c => ⟨classifyPvsNPClaim c, rfl⟩

example : allPvsNPClaims.length = 24 := rfl

example :
    (allPvsNPClaims.filter (fun c =>
      (classifyPvsNPClaim c == .openProblem) || (classifyPvsNPClaim c == .permanentGap))).length =
      pvsnpPermanentGaps.length := by decide

example : 11 + 5 + 1 + 2 + 2 + 1 + 2 = 24 := by decide

example :
    (allPvsNPClaims.filter (fun c =>
      (classifyPvsNPClaim c == .provenInHouse) ||
      (classifyPvsNPClaim c == .empiricallyAnchored) ||
      (classifyPvsNPClaim c == .selfMeasured))).length = 14 := by decide

example : PNeNP ↔ ¬ (∀ L : DecisionProblem, InNP L → InP L) := pNeNP_iff

example : PhysicalModel := ⟨InP, fun _ h => h⟩

end PhysProof.Metatheory.PvsNPCompiled

namespace PhysProof.Metatheory.PvsNPCompiled
assert_no_sorry classifyPvsNPClaim
assert_no_sorry pvsnp_claims_audit
assert_no_sorry p_within_np
assert_no_sorry p_eq_np_iff_np_within_p
assert_no_sorry unbounded_needle_and_haystack
assert_no_sorry polynomial_haystack_is_finite
assert_no_sorry finite_table_does_not_fix_growth
assert_no_sorry every_polynomial_falls_below_two_pow
assert_no_sorry one_clause_in_eight_is_falsified
assert_no_sorry first_moment_bound_holds
assert_no_sorry first_moment_threshold_bracketed
assert_no_sorry brute_force_leaves_the_universe
assert_no_sorry brute_force_leaves_the_laptop
assert_pure_kernel classifyPvsNPClaim
assert_pure_kernel pvsnp_claims_audit
assert_pure_kernel p_within_np
assert_pure_kernel p_eq_np_iff_np_within_p
assert_pure_kernel unbounded_needle_and_haystack
assert_pure_kernel polynomial_haystack_is_finite
assert_pure_kernel finite_table_does_not_fix_growth
assert_pure_kernel every_polynomial_falls_below_two_pow
assert_pure_kernel one_clause_in_eight_is_falsified
assert_pure_kernel first_moment_bound_holds
assert_pure_kernel first_moment_threshold_bracketed
assert_pure_kernel brute_force_leaves_the_universe
assert_pure_kernel brute_force_leaves_the_laptop
end PhysProof.Metatheory.PvsNPCompiled
