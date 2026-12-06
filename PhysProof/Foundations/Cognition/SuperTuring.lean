import Mathlib.Data.Nat.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Super-Turing ARNNs (the finite-observation theorem) — Redd & Younger's super-Turing proposal for the mathematical base of a Standard Model of the Mind, compiled. -/

set_option linter.style.longLine false

namespace PhysProof.Cognition

inductive WeightClass
  | integer
  | rational
  | real
  deriving DecidableEq, Repr, Inhabited

inductive ActivationClass
  | deterministic
  | stochastic
  deriving DecidableEq, Repr, Inhabited

inductive ComputingPower
  | regular
  | classP
  | bppLogStar
  | pPoly
  deriving DecidableEq, Repr, Inhabited

def computingPower : WeightClass → ActivationClass → ComputingPower
  | .integer,  .deterministic => .regular
  | .integer,  .stochastic    => .regular
  | .rational, .deterministic => .classP
  | .rational, .stochastic    => .bppLogStar
  | .real,     .deterministic => .pPoly
  | .real,     .stochastic    => .pPoly

def physicallyRealizable : WeightClass → Bool
  | .integer => true
  | .rational => true
  | .real => false

def isSuperTuring : ComputingPower → Bool
  | .regular => false
  | .classP => false
  | .bppLogStar => true
  | .pPoly => true

def allCells : List (WeightClass × ActivationClass) :=
  [ (.integer, .deterministic), (.integer, .stochastic)
  , (.rational, .deterministic), (.rational, .stochastic)
  , (.real, .deterministic), (.real, .stochastic) ]

theorem superTuringRealizable_unique :
    (allCells.filter (fun c => physicallyRealizable c.1 &&
        isSuperTuring (computingPower c.1 c.2))).length = 1 ∧
    (allCells.filter (fun c => physicallyRealizable c.1 &&
        isSuperTuring (computingPower c.1 c.2)))
      = [(WeightClass.rational, ActivationClass.stochastic)] := by
  refine ⟨?_, ?_⟩ <;> decide

theorem rational_deterministic_is_UTM :
    computingPower .rational .deterministic = ComputingPower.classP := rfl

theorem real_superTuring_but_unrealizable :
    isSuperTuring (computingPower .real .deterministic) = true ∧
    physicallyRealizable .real = false := by decide

theorem stochasticity_alone_insufficient :
    computingPower .integer .stochastic = ComputingPower.regular := rfl

def periodicExtension (s : ℕ → ℝ) (N : ℕ) : ℕ → ℝ := fun k => s (k % (N + 1))

theorem periodicExtension_agrees (s : ℕ → ℝ) (N : ℕ) {k : ℕ} (hk : k ≤ N) :
    periodicExtension s N k = s k := by
  unfold periodicExtension
  rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le hk)]

theorem periodicExtension_periodic (s : ℕ → ℝ) (N : ℕ) :
    Function.Periodic (periodicExtension s N) (N + 1) := by
  intro k
  unfold periodicExtension
  rw [Nat.add_mod_right]

theorem no_finite_observation_separates (s : ℕ → ℝ) (N : ℕ) :
    ∃ t : ℕ → ℝ, Function.Periodic t (N + 1) ∧ ∀ k ≤ N, t k = s k :=
  ⟨periodicExtension s N, periodicExtension_periodic s N,
    fun _ hk => periodicExtension_agrees s N hk⟩

def Aperiodic (s : ℕ → ℝ) : Prop := ¬ ∃ p : ℕ, 0 < p ∧ Function.Periodic s p

theorem no_finite_test_certifies_aperiodicity
    (N : ℕ) (test : (Fin (N + 1) → ℝ) → Bool)
    (hsound : ∀ s : ℕ → ℝ, test (fun i => s (i : ℕ)) = true → Aperiodic s) :
    ∀ s : ℕ → ℝ, test (fun i => s (i : ℕ)) = false := by
  intro s
  by_contra hfire
  have htrue : test (fun i : Fin (N + 1) => s (i : ℕ)) = true := by
    simpa using hfire
  have hagree : (fun i : Fin (N + 1) => periodicExtension s N (i : ℕ))
      = (fun i : Fin (N + 1) => s (i : ℕ)) := by
    funext i
    exact periodicExtension_agrees s N (Nat.lt_succ_iff.mp i.isLt)
  have himpostor : test (fun i : Fin (N + 1) => periodicExtension s N (i : ℕ)) = true := by
    rw [hagree]; exact htrue
  exact hsound (periodicExtension s N) himpostor
    ⟨N + 1, Nat.succ_pos N, periodicExtension_periodic s N⟩

theorem consistent_with_is_the_strongest_finite_verdict (s : ℕ → ℝ) (N : ℕ) :
    ∃ t : ℕ → ℝ, (∃ p : ℕ, 0 < p ∧ Function.Periodic t p) ∧ ∀ k ≤ N, t k = s k := by
  obtain ⟨t, hper, hagree⟩ := no_finite_observation_separates s N
  exact ⟨t, ⟨N + 1, Nat.succ_pos N, hper⟩, hagree⟩

example : allCells.length = 6 ∧
    (allCells.filter (fun c => physicallyRealizable c.1 &&
      isSuperTuring (computingPower c.1 c.2))).length = 1 := by decide

example (s : ℕ → ℝ) :
    ∃ t : ℕ → ℝ, Function.Periodic t 10000 ∧ ∀ k ≤ 9999, t k = s k := by
  have h := no_finite_observation_separates s 9999
  simpa using h

example : (22 : ℕ) < 109 ∧ (109 : ℕ) < 10000 := by decide

end PhysProof.Cognition

namespace PhysProof.Cognition
assert_no_sorry computingPower
assert_no_sorry superTuringRealizable_unique
assert_no_sorry no_finite_observation_separates
assert_no_sorry no_finite_test_certifies_aperiodicity
assert_no_sorry consistent_with_is_the_strongest_finite_verdict
assert_pure_kernel computingPower
assert_pure_kernel superTuringRealizable_unique
assert_pure_kernel no_finite_observation_separates
assert_pure_kernel no_finite_test_certifies_aperiodicity
end PhysProof.Cognition
