import PhysProof.Foundations.Pregeometry.CausalOrderFromBitsLimits
import Mathlib.Data.Fintype.BigOperators

/-! Random Causal Order Processes — Finite-alphabet classical stochastic processes (not quantum; no physical mechanism): 2 events are causal mixtures; 3 separate dynamical causal, deterministic-mixture, and general random rules. -/

noncomputable section

open scoped BigOperators

namespace PhysProof.Pregeometry.RandomCausalOrderProcesses

open PhysProof.Pregeometry.CausalOrderFromBits

def detProcess {E : Type*} {X A : E → Type*}
    (ω : ∀ j, (∀ i, A i) → X j) (x : ∀ i, X i) (a : ∀ i, A i) : ℝ :=
  letI := Classical.decEq (∀ i, X i)
  if x = fun j => ω j a then 1 else 0

def IsLocalChannel {E : Type*} {X A : E → Type*} [∀ i, Fintype (A i)]
    (L : ∀ i, X i → A i → ℝ) : Prop :=
  (∀ i x a, 0 ≤ L i x a) ∧ ∀ i x, ∑ a : A i, L i x a = 1

def IsStochasticProcess {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (P : (∀ i, X i) → (∀ i, A i) → ℝ) : Prop :=
  (∀ x a, 0 ≤ P x a) ∧
  ∀ L : ∀ i, X i → A i → ℝ, IsLocalChannel L →
    ∑ x : ∀ i, X i, ∑ a : ∀ i, A i, P x a * ∏ i : E, L i (x i) (a i) = 1

def IsOneWay01 {X A : Fin 2 → Type*} [∀ i, Fintype (X i)]
    (P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ) : Prop :=
  ∃ (p₀ : X 0 → ℝ) (K : X 0 → A 0 → X 1 → ℝ),
    (∀ x₀, 0 ≤ p₀ x₀) ∧ (∑ x₀ : X 0, p₀ x₀ = 1) ∧
    (∀ x₀ a₀ x₁, 0 ≤ K x₀ a₀ x₁) ∧ (∀ x₀ a₀, ∑ x₁ : X 1, K x₀ a₀ x₁ = 1) ∧
    ∀ x a, P x a = p₀ (x 0) * K (x 0) (a 0) (x 1)

def IsOneWay10 {X A : Fin 2 → Type*} [∀ i, Fintype (X i)]
    (P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ) : Prop :=
  ∃ (p₁ : X 1 → ℝ) (K : X 1 → A 1 → X 0 → ℝ),
    (∀ x₁, 0 ≤ p₁ x₁) ∧ (∑ x₁ : X 1, p₁ x₁ = 1) ∧
    (∀ x₁ a₁ x₀, 0 ≤ K x₁ a₁ x₀) ∧ (∀ x₁ a₁, ∑ x₀ : X 0, K x₁ a₁ x₀ = 1) ∧
    ∀ x a, P x a = p₁ (x 1) * K (x 1) (a 1) (x 0)

def IsCausallySeparableTwo {X A : Fin 2 → Type*} [∀ i, Fintype (X i)]
    (P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ) : Prop :=
  ∃ (q : ℝ) (P₀₁ P₁₀ : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ),
    0 ≤ q ∧ q ≤ 1 ∧ IsOneWay01 P₀₁ ∧ IsOneWay10 P₁₀ ∧
    ∀ x a, P x a = q * P₀₁ x a + (1 - q) * P₁₀ x a

def IsDeterministicMixture {E : Type*} {X A : E → Type*}
    (P : (∀ i, X i) → (∀ i, A i) → ℝ) : Prop :=
  ∃ (m : ℕ) (w : Fin m → ℝ) (ω : Fin m → ∀ j, (∀ i, A i) → X j),
    (∀ k, 0 ≤ w k) ∧ (∑ k : Fin m, w k = 1) ∧
    (∀ k, Consistent (ω k)) ∧
    ∀ x a, P x a = ∑ k : Fin m, w k * detProcess (ω k) x a

def otherParties (k : Fin 3) : Fin 2 → Fin 3
  | 0 => k + 1
  | 1 => k + 2

def IsFirstPartyCausalThree {X A : Fin 3 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (k : Fin 3) (P : (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ) : Prop :=
  ∃ (p : X k → ℝ)
    (Q : X k → A k →
      (∀ j : Fin 2, X (otherParties k j)) → (∀ j : Fin 2, A (otherParties k j)) → ℝ),
    (∀ xk, 0 ≤ p xk) ∧ (∑ xk : X k, p xk = 1) ∧
    (∀ xk ak, IsStochasticProcess (Q xk ak)) ∧
    ∀ x a, P x a =
      p (x k) * Q (x k) (a k) (fun j => x (otherParties k j)) (fun j => a (otherParties k j))

def IsCausallySeparableThree {X A : Fin 3 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (P : (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ) : Prop :=
  ∃ (w : Fin 3 → ℝ) (Q : Fin 3 → (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ),
    (∀ k, 0 ≤ w k) ∧ (∑ k : Fin 3, w k = 1) ∧
    (∀ k, IsFirstPartyCausalThree k (Q k)) ∧
    ∀ x a, P x a = ∑ k : Fin 3, w k * Q k x a

def detCopy01 (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  match j with
  | 0 => false
  | 1 => a 0

def detCopy10 (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  match j with
  | 0 => a 1
  | 1 => false

def twoPartyMixedProcess (x a : Fin 2 → Bool) : ℝ :=
  (1 / 2 : ℝ) * detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) detCopy01 x a +
    (1 / 2 : ℝ) * detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) detCopy10 x a

def twoPartyLoop (j : Fin 2) (a : Fin 2 → Bool) : Bool :=
  match j with
  | 0 => a 1
  | 1 => a 0

def twoPartyLoopProcess (x a : Fin 2 → Bool) : ℝ :=
  detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) twoPartyLoop x a

def dynamicalSwitchThree (j : Fin 3) (a : Fin 3 → Bool) : Bool :=
  match j with
  | 0 => false
  | 1 => if a 0 then false else a 2
  | 2 => if a 0 then a 1 else false

def dynamicalSwitchThreeProcess (x a : Fin 3 → Bool) : ℝ :=
  detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) dynamicalSwitchThree x a

def mobiusThreeBranch (a : Fin 3 → Bool) (r : Bool) : Fin 3 → Bool
  | 0 => if a 2 then a 1 else r
  | 1 => if a 0 && !a 2 then false else r
  | 2 => if !a 0 && a 1 then true else if a 0 && a 1 && !a 2 then !r else r

def mobiusThreeProcess (x a : Fin 3 → Bool) : ℝ :=
  letI := Classical.decEq (Fin 3 → Bool)
  (if x = mobiusThreeBranch a false then (1 / 2 : ℝ) else 0) +
    (if x = mobiusThreeBranch a true then (1 / 2 : ℝ) else 0)

theorem two_party_stochastic_process_classification
    {X A : Fin 2 → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ) :
    (IsStochasticProcess P ↔
      ((∀ x a, 0 ≤ P x a) ∧ ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1)) ∧
    (IsStochasticProcess P ↔ IsCausallySeparableTwo P) ∧
    (IsStochasticProcess P ↔ IsDeterministicMixture P) ∧
    (IsOneWay01 P ↔ IsStochasticProcess P ∧ ∀ x a b, a 0 = b 0 → P x a = P x b) ∧
    (IsOneWay10 P ↔ IsStochasticProcess P ∧ ∀ x a b, a 1 = b 1 → P x a = P x b) := by
  sorry

theorem three_party_stochastic_process_strict_hierarchy :
    (∀ {X A : Fin 3 → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
      (P : (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ),
      IsCausallySeparableThree P → IsDeterministicMixture P) ∧
    (∀ {X A : Fin 3 → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
      (P : (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ),
      IsDeterministicMixture P → IsStochasticProcess P) ∧
    (IsDeterministicMixture
        (detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule) ∧
      ¬ IsCausallySeparableThree
        (detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule)) ∧
    (IsStochasticProcess mobiusThreeProcess ∧
      ¬ IsDeterministicMixture mobiusThreeProcess ∧
      ¬ IsCausallySeparableThree mobiusThreeProcess) := by
  sorry

theorem stochastic_causal_order_controls :
    (IsStochasticProcess twoPartyMixedProcess ∧
      IsCausallySeparableTwo twoPartyMixedProcess ∧
      ¬ IsOneWay01 twoPartyMixedProcess ∧
      ¬ IsOneWay10 twoPartyMixedProcess) ∧
    ¬ IsStochasticProcess twoPartyLoopProcess ∧
    (IsCausallySeparableThree dynamicalSwitchThreeProcess ∧
      Influences (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) dynamicalSwitchThree 1 2 ∧
      Influences (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) dynamicalSwitchThree 2 1) ∧
    (IsStochasticProcess
        (detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule) ∧
      ¬ IsCausallySeparableThree
        (detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule)) ∧
    (IsStochasticProcess mobiusThreeProcess ∧
      ¬ IsDeterministicMixture mobiusThreeProcess) := by
  sorry

end PhysProof.Pregeometry.RandomCausalOrderProcesses
