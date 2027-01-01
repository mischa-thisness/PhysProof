import PhysProof.Foundations.Pregeometry.CausalOrderFromBitsLimits
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Util.AssertNoSorry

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

private lemma sum_pi_prod_at {α : Type*} {β : α → Type*} [Fintype α] [DecidableEq α]
    [∀ u, Fintype (β u)] (M : ∀ u, β u → ℝ) (hM : ∀ u, ∑ v : β u, M u v = 1)
    (u₀ : α) (φ : β u₀ → ℝ) :
    ∑ g : (∀ u, β u), φ (g u₀) * ∏ u : α, M u (g u) = ∑ v : β u₀, M u₀ v * φ v := by
  let F : ∀ u, β u → ℝ := fun u v => if h : u = u₀ then M u v * φ (h ▸ v) else M u v
  have hterm : ∀ g : (∀ u, β u), φ (g u₀) * ∏ u : α, M u (g u) = ∏ u : α, F u (g u) := by
    intro g
    rw [← Finset.mul_prod_erase Finset.univ (fun u => M u (g u)) (Finset.mem_univ u₀),
      ← Finset.mul_prod_erase Finset.univ (fun u => F u (g u)) (Finset.mem_univ u₀)]
    have hprod :
        ∏ u ∈ Finset.univ.erase u₀, F u (g u) = ∏ u ∈ Finset.univ.erase u₀, M u (g u) := by
      refine Finset.prod_congr rfl fun u hu => ?_
      have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
      simp [F, hne]
    rw [hprod]
    simp only [F, dite_true]
    ring
  simp_rw [hterm]
  rw [← Fintype.prod_sum F,
    ← Finset.mul_prod_erase Finset.univ (fun u => ∑ v : β u, F u v) (Finset.mem_univ u₀)]
  have hrest : ∏ u ∈ Finset.univ.erase u₀, ∑ v : β u, F u v = 1 := by
    refine Finset.prod_eq_one fun u hu => ?_
    have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1
    simpa [F, hne] using hM u
  rw [hrest, mul_one]
  simp [F]

private lemma sum_pi_ite_prod {α : Type*} {β : α → Type*} [Fintype α] [DecidableEq α]
    [∀ u, Fintype (β u)] (M : ∀ u, β u → ℝ) (hM : ∀ u, ∑ v : β u, M u v = 1)
    (u₀ : α) (v₀ : β u₀) [DecidableEq (β u₀)] :
    ∑ g : (∀ u, β u), (if g u₀ = v₀ then (1 : ℝ) else 0) * ∏ u : α, M u (g u) = M u₀ v₀ := by
  rw [sum_pi_prod_at M hM u₀ (fun v => if v = v₀ then (1 : ℝ) else 0)]
  simp

private lemma localChannel_prod_expand {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (X i)] [∀ i, DecidableEq (A i)]
    (L : ∀ i, X i → A i → ℝ) (hL : IsLocalChannel L)
    (x : ∀ i, X i) (a : ∀ i, A i) :
    ∏ i : E, L i (x i) (a i) =
      ∑ f : (∀ i, X i → A i),
        (if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
          ∏ i : E, ∏ x' : X i, L i x' (f i x') := by
  have hfactor : ∀ i : E,
      L i (x i) (a i) =
        ∑ fi : X i → A i, (if fi (x i) = a i then (1 : ℝ) else 0) * ∏ x' : X i, L i x' (fi x') :=
    fun i => (sum_pi_ite_prod (L i) (hL.2 i) (x i) (a i)).symm
  calc
    ∏ i : E, L i (x i) (a i)
        = ∏ i : E, ∑ fi : X i → A i,
            (if fi (x i) = a i then (1 : ℝ) else 0) * ∏ x' : X i, L i x' (fi x') := by
          refine Finset.prod_congr rfl fun i _ => hfactor i
    _ = ∑ f : (∀ i, X i → A i),
          ∏ i : E, ((if f i (x i) = a i then (1 : ℝ) else 0) *
            ∏ x' : X i, L i x' (f i x')) := by
          rw [Fintype.prod_sum]
    _ = ∑ f : (∀ i, X i → A i),
          (if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
            ∏ i : E, ∏ x' : X i, L i x' (f i x') := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.prod_mul_distrib]
          congr 1
          by_cases h : (fun i => f i (x i)) = a
          · simp only [h, ↓reduceIte]
            refine Finset.prod_eq_one fun i _ => ?_
            simp only [congrFun h i, ↓reduceIte]
          · simp only [h, ↓reduceIte]
            have hne : ∃ i : E, f i (x i) ≠ a i := by
              by_contra hall
              push Not at hall
              exact h (funext hall)
            obtain ⟨i, hi⟩ := hne
            exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])

private lemma localChannel_sum_eq_det {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (X i)]
    (P : (∀ i, X i) → (∀ i, A i) → ℝ)
    (L : ∀ i, X i → A i → ℝ) (hL : IsLocalChannel L) :
    ∑ x : ∀ i, X i, ∑ a : ∀ i, A i, P x a * ∏ i : E, L i (x i) (a i) =
      ∑ f : (∀ i, X i → A i),
        (∏ i : E, ∏ x' : X i, L i x' (f i x')) *
          ∑ x : ∀ i, X i, P x (fun i => f i (x i)) := by
  classical
  calc
    ∑ x : ∀ i, X i, ∑ a : ∀ i, A i, P x a * ∏ i : E, L i (x i) (a i)
        = ∑ x : ∀ i, X i, ∑ a : ∀ i, A i,
            ∑ f : (∀ i, X i → A i),
              P x a * ((if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
                ∏ i : E, ∏ x' : X i, L i x' (f i x')) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun a _ => ?_
          rw [localChannel_prod_expand L hL x a, Finset.mul_sum]
    _ = ∑ x : ∀ i, X i, ∑ f : (∀ i, X i → A i),
          ∑ a : ∀ i, A i,
            P x a * ((if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
              ∏ i : E, ∏ x' : X i, L i x' (f i x')) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ f : (∀ i, X i → A i), ∑ x : ∀ i, X i,
          ∑ a : ∀ i, A i,
            P x a * ((if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
              ∏ i : E, ∏ x' : X i, L i x' (f i x')) := Finset.sum_comm
    _ = ∑ f : (∀ i, X i → A i),
          (∏ i : E, ∏ x' : X i, L i x' (f i x')) *
            ∑ x : ∀ i, X i, P x (fun i => f i (x i)) := by
          refine Finset.sum_congr rfl fun f _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          have hcollapse :
              (∑ a : ∀ i, A i,
                P x a * ((if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
                  ∏ i : E, ∏ x' : X i, L i x' (f i x'))) =
                P x (fun i => f i (x i)) * ∏ i : E, ∏ x' : X i, L i x' (f i x') := by
            have hrewrite : ∀ a : ∀ i, A i,
                P x a * ((if (fun i => f i (x i)) = a then (1 : ℝ) else 0) *
                  ∏ i : E, ∏ x' : X i, L i x' (f i x')) =
                if (fun i => f i (x i)) = a then
                  P x a * ∏ i : E, ∏ x' : X i, L i x' (f i x')
                else 0 := by
              intro a
              split_ifs <;> ring
            simp_rw [hrewrite]
            simp
          rw [hcollapse, mul_comm]

private lemma isStochasticProcess_iff_det {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    (P : (∀ i, X i) → (∀ i, A i) → ℝ) :
    IsStochasticProcess P ↔
      ((∀ x a, 0 ≤ P x a) ∧ ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1) := by
  classical
  constructor
  · rintro ⟨hnn, hL⟩
    refine ⟨hnn, fun f => ?_⟩
    let L : ∀ i, X i → A i → ℝ := fun i x a => if a = f i x then 1 else 0
    have hLch : IsLocalChannel L := by
      refine ⟨fun i x a => by simp only [L]; split_ifs <;> norm_num, fun i x => ?_⟩
      simp [L]
    have hval := hL L hLch
    have hprod : ∀ (x : ∀ i, X i) (a : ∀ i, A i),
        ∏ i : E, L i (x i) (a i) = if a = (fun i => f i (x i)) then 1 else 0 := by
      intro x a
      by_cases h : a = fun i => f i (x i)
      · simp only [h, ↓reduceIte]
        refine Finset.prod_eq_one fun i _ => ?_
        simp [L]
      · simp only [h, ↓reduceIte]
        have hne : ∃ i : E, a i ≠ f i (x i) := by
          by_contra hall
          push Not at hall
          exact h (funext hall)
        obtain ⟨i, hi⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [L, hi])
    simp_rw [hprod] at hval
    have hinner : ∀ x : ∀ i, X i,
        (∑ a : ∀ i, A i, P x a * (if a = (fun i => f i (x i)) then (1 : ℝ) else 0)) =
          P x (fun i => f i (x i)) := by
      intro x
      have hrew : ∀ a : ∀ i, A i,
          P x a * (if a = (fun i => f i (x i)) then (1 : ℝ) else 0) =
            if a = (fun i => f i (x i)) then P x a else 0 := by
        intro a; split_ifs <;> ring
      simp_rw [hrew]
      simp
    simp_rw [hinner] at hval
    exact hval
  · rintro ⟨hnn, hdet⟩
    refine ⟨hnn, fun L hL => ?_⟩
    rw [localChannel_sum_eq_det P L hL]
    simp_rw [hdet, mul_one]
    have htot :
        ∏ i : E, ∏ x' : X i, ∑ a' : A i, L i x' a' =
          ∑ f : (∀ i, X i → A i), ∏ i : E, ∏ x' : X i, L i x' (f i x') := by
      calc
        ∏ i : E, ∏ x' : X i, ∑ a' : A i, L i x' a'
            = ∏ i : E, ∑ fi : X i → A i, ∏ x' : X i, L i x' (fi x') := by
              refine Finset.prod_congr rfl fun i _ => Fintype.prod_sum (L i)
        _ = ∑ f : (∀ i, X i → A i), ∏ i : E, ∏ x' : X i, L i x' (f i x') :=
              Fintype.prod_sum (fun i (fi : X i → A i) => ∏ x' : X i, L i x' (fi x'))
    rw [← htot]
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun x' _ => hL.2 i x'

private lemma ite_one_zero_eq_iff {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}
    (h : P ↔ Q) :
    (@ite ℝ P dP 1 0) = @ite ℝ Q dQ 1 0 := by
  by_cases hP : P
  · simp [hP, h.mp hP]
  · simp [hP, mt h.mpr hP]

private lemma ite_one_zero_and_mul {P Q R : Prop}
    {dP : Decidable P} {dQ : Decidable Q} {dR : Decidable R}
    (h : P ↔ Q ∧ R) :
    (@ite ℝ P dP 1 0) = (@ite ℝ Q dQ 1 0) * (@ite ℝ R dR 1 0) := by
  by_cases hQ : Q <;> by_cases hR : R
  · simp [h.mpr ⟨hQ, hR⟩, hQ, hR]
  · have hP : ¬ P := fun hp => hR (h.mp hp).2
    simp [hP, hQ, hR]
  · have hP : ¬ P := fun hp => hQ (h.mp hp).1
    simp [hP, hQ, hR]
  · have hP : ¬ P := fun hp => hQ (h.mp hp).1
    simp [hP, hQ, hR]

private lemma detProcess_nonneg {E : Type*} {X A : E → Type*}
    (ω : ∀ j, (∀ i, A i) → X j) (x : ∀ i, X i) (a : ∀ i, A i) :
    0 ≤ detProcess ω x a := by
  unfold detProcess
  split_ifs <;> norm_num

private lemma detProcess_consistent_sum {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)]
    {ω : ∀ j, (∀ i, A i) → X j} (hω : Consistent ω)
    (f : ∀ i, X i → A i) :
    ∑ x : ∀ i, X i, detProcess ω x (fun i => f i (x i)) = 1 := by
  classical
  obtain ⟨a₀, ha₀, huniq⟩ := hω f
  let x₀ : ∀ i, X i := fun j => ω j a₀
  have hiff : ∀ x : ∀ i, X i, (x = fun j => ω j (fun i => f i (x i))) ↔ x = x₀ := by
    intro x
    constructor
    · intro hx
      have ha : ∀ i, f i (x i) = f i (ω i (fun l => f l (x l))) := fun i =>
        congrArg (f i) (congrFun hx i)
      have heq : (fun i => f i (x i)) = a₀ := huniq _ ha
      rw [hx, heq]
    · rintro rfl
      have heq : (fun i => f i (x₀ i)) = a₀ := funext fun i => (ha₀ i).symm
      rw [heq]
  have hrew : ∀ x : ∀ i, X i,
      detProcess ω x (fun i => f i (x i)) = if x = x₀ then (1 : ℝ) else 0 := by
    intro x
    unfold detProcess
    exact ite_one_zero_eq_iff (hiff x)
  simp_rw [hrew]
  simp

private lemma detProcess_isStochasticProcess {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    {ω : ∀ j, (∀ i, A i) → X j} (hω : Consistent ω) :
    IsStochasticProcess (detProcess ω) :=
  (isStochasticProcess_iff_det (detProcess ω)).mpr
    ⟨fun x a => detProcess_nonneg ω x a, fun f => detProcess_consistent_sum hω f⟩

private lemma isDeterministicMixture_isStochasticProcess {E : Type*} {X A : E → Type*}
    [Fintype E] [DecidableEq E] [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    {P : (∀ i, X i) → (∀ i, A i) → ℝ} (hP : IsDeterministicMixture P) :
    IsStochasticProcess P := by
  obtain ⟨m, w, ω, hw, hsum, hcon, hrep⟩ := hP
  rw [isStochasticProcess_iff_det]
  refine ⟨fun x a => ?_, fun f => ?_⟩
  · rw [hrep x a]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (detProcess_nonneg (ω k) x a)
  · simp_rw [hrep]
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin m, ∑ x : ∀ i, X i, w k * detProcess (ω k) x (fun i => f i (x i))
          = ∑ k : Fin m, w k * ∑ x : ∀ i, X i, detProcess (ω k) x (fun i => f i (x i)) := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = ∑ k : Fin m, w k * 1 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [detProcess_consistent_sum (hcon k) f]
      _ = 1 := by simp [hsum]

private lemma isDeterministicMixture_finset_convex {E : Type*} {X A : E → Type*} {n : ℕ}
    (w : Fin n → ℝ) (Q : Fin n → (∀ i, X i) → (∀ i, A i) → ℝ)
    (hw : ∀ k, 0 ≤ w k) (hsum : ∑ k : Fin n, w k = 1)
    (hQ : ∀ k, IsDeterministicMixture (Q k)) :
    IsDeterministicMixture (fun x a => ∑ k : Fin n, w k * Q k x a) := by
  choose m u ω hu husum hcon hrep using hQ
  let I := Σ k : Fin n, Fin (m k)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun t => w (e t).1 * u (e t).1 (e t).2,
    fun t => ω (e t).1 (e t).2, ?_, ?_, ?_, ?_⟩
  · intro t
    exact mul_nonneg (hw (e t).1) (hu (e t).1 (e t).2)
  · rw [Fintype.sum_equiv e _ (fun s : I => w s.1 * u s.1 s.2) (fun _ => rfl),
      Fintype.sum_sigma]
    calc
      ∑ k : Fin n, ∑ j : Fin (m k), w k * u k j
          = ∑ k : Fin n, w k * ∑ j : Fin (m k), u k j := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = ∑ k : Fin n, w k * 1 := by
            refine Finset.sum_congr rfl fun k _ => by rw [husum k]
      _ = 1 := by simp [hsum]
  · intro t
    exact hcon (e t).1 (e t).2
  · intro x a
    rw [Fintype.sum_equiv e _
      (fun s : I => (w s.1 * u s.1 s.2) * detProcess (ω s.1 s.2) x a) (fun _ => rfl),
      Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hrep k x a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring

private lemma sum_pi_fin2 {X : Fin 2 → Type*} [∀ i, Fintype (X i)]
    (F : (∀ i : Fin 2, X i) → ℝ) :
    ∑ x : ∀ i : Fin 2, X i, F x =
      ∑ x₀ : X 0, ∑ x₁ : X 1, F (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) := by
  let e : (∀ i : Fin 2, X i) ≃ X 0 × X 1 :=
    { toFun := fun x => (x 0, x 1)
      invFun := fun p => Fin.cons p.1 (Fin.cons p.2 finZeroElim)
      left_inv := fun x => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => Prod.ext rfl rfl }
  rw [Fintype.sum_equiv e F (fun p => F (Fin.cons p.1 (Fin.cons p.2 finZeroElim)))
    (fun x => by congr 1; exact (e.left_inv x).symm)]
  exact Fintype.sum_prod_type _

private lemma fin2_eta {X : Fin 2 → Type*} (x : ∀ i : Fin 2, X i) :
    Fin.cons (α := X) (x 0) (Fin.cons (α := fun j : Fin 1 => X j.succ) (x 1) finZeroElim) = x := by
  funext i
  fin_cases i <;> rfl

private lemma two_party_stochastic_nonempty_X {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hP : IsStochasticProcess P) : Nonempty (X 0) ∧ Nonempty (X 1) := by
  have hdet := ((isStochasticProcess_iff_det P).mp hP).2
  have h1 := hdet (fun i _ => Classical.arbitrary (A i))
  have hne : Nonempty (∀ i : Fin 2, X i) := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at h1
  obtain ⟨x⟩ := hne
  exact ⟨⟨x 0⟩, ⟨x 1⟩⟩

private lemma two_party_marginal_zero_indep {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hdet : ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1)
    (x₀ : X 0) (a₀ a₀' : A 0) (f₁ : X 1 → A 1) :
    ∑ x₁ : X 1, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
        (Fin.cons a₀' (Fin.cons (f₁ x₁) finZeroElim)) =
      ∑ x₁ : X 1, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
        (Fin.cons a₀ (Fin.cons (f₁ x₁) finZeroElim)) := by
  classical
  let f₀ : X 0 → A 0 := fun _ => a₀
  let f₀' : X 0 → A 0 := Function.update f₀ x₀ a₀'
  let f : ∀ i : Fin 2, X i → A i :=
    Fin.cons (α := fun i => X i → A i) f₀ (Fin.cons (α := fun j : Fin 1 => X j.succ → A j.succ) f₁ finZeroElim)
  let f' : ∀ i : Fin 2, X i → A i :=
    Fin.cons (α := fun i => X i → A i) f₀' (Fin.cons (α := fun j : Fin 1 => X j.succ → A j.succ) f₁ finZeroElim)
  have hdiff :
      ∑ y₀ : X 0, (∑ x₁ : X 1, P (Fin.cons y₀ (Fin.cons x₁ finZeroElim))
          (Fin.cons (f₀' y₀) (Fin.cons (f₁ x₁) finZeroElim)) -
        ∑ x₁ : X 1, P (Fin.cons y₀ (Fin.cons x₁ finZeroElim))
          (Fin.cons (f₀ y₀) (Fin.cons (f₁ x₁) finZeroElim))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ y₀ : X 0, ∑ x₁ : X 1,
        P (Fin.cons y₀ (Fin.cons x₁ finZeroElim))
          (Fin.cons (f₀' y₀) (Fin.cons (f₁ x₁) finZeroElim)) = 1 := by
      have h := hdet f'
      rw [sum_pi_fin2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
      congr 1
      funext j; fin_cases j <;> rfl
    have h2 : ∑ y₀ : X 0, ∑ x₁ : X 1,
        P (Fin.cons y₀ (Fin.cons x₁ finZeroElim))
          (Fin.cons (f₀ y₀) (Fin.cons (f₁ x₁) finZeroElim)) = 1 := by
      have h := hdet f
      rw [sum_pi_fin2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun y₀ _ => Finset.sum_congr rfl fun x₁ _ => ?_
      congr 1
      funext j; fin_cases j <;> rfl
    rw [h1, h2, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)] at hdiff
  have hrest :
      ∑ y₀ ∈ Finset.univ.erase x₀,
        (∑ x₁ : X 1, P (Fin.cons y₀ (Fin.cons x₁ finZeroElim))
            (Fin.cons (f₀' y₀) (Fin.cons (f₁ x₁) finZeroElim)) -
          ∑ x₁ : X 1, P (Fin.cons y₀ (Fin.cons x₁ finZeroElim))
            (Fin.cons (f₀ y₀) (Fin.cons (f₁ x₁) finZeroElim))) = 0 := by
    refine Finset.sum_eq_zero fun y₀ hy₀ => ?_
    have hne : y₀ ≠ x₀ := (Finset.mem_erase.mp hy₀).1
    simp [f₀', Function.update_of_ne hne]
  rw [hrest, add_zero] at hdiff
  simp only [f₀', f₀, Function.update_self] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma two_party_marginal_one_indep {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hdet : ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1)
    (x₁ : X 1) (a₁ a₁' : A 1) (f₀ : X 0 → A 0) :
    ∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
        (Fin.cons (f₀ x₀) (Fin.cons a₁' finZeroElim)) =
      ∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
        (Fin.cons (f₀ x₀) (Fin.cons a₁ finZeroElim)) := by
  classical
  let f₁ : X 1 → A 1 := fun _ => a₁
  let f₁' : X 1 → A 1 := Function.update f₁ x₁ a₁'
  let f : ∀ i : Fin 2, X i → A i :=
    Fin.cons (α := fun i => X i → A i) f₀ (Fin.cons (α := fun j : Fin 1 => X j.succ → A j.succ) f₁ finZeroElim)
  let f' : ∀ i : Fin 2, X i → A i :=
    Fin.cons (α := fun i => X i → A i) f₀ (Fin.cons (α := fun j : Fin 1 => X j.succ → A j.succ) f₁' finZeroElim)
  have hdiff :
      ∑ y₁ : X 1, (∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons y₁ finZeroElim))
          (Fin.cons (f₀ x₀) (Fin.cons (f₁' y₁) finZeroElim)) -
        ∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons y₁ finZeroElim))
          (Fin.cons (f₀ x₀) (Fin.cons (f₁ y₁) finZeroElim))) = 0 := by
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ y₁ : X 1, ∑ x₀ : X 0,
        P (Fin.cons x₀ (Fin.cons y₁ finZeroElim))
          (Fin.cons (f₀ x₀) (Fin.cons (f₁' y₁) finZeroElim)) = 1 := by
      rw [Finset.sum_comm]
      have h := hdet f'
      rw [sum_pi_fin2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₁ _ => ?_
      congr 1
      funext j; fin_cases j <;> rfl
    have h2 : ∑ y₁ : X 1, ∑ x₀ : X 0,
        P (Fin.cons x₀ (Fin.cons y₁ finZeroElim))
          (Fin.cons (f₀ x₀) (Fin.cons (f₁ y₁) finZeroElim)) = 1 := by
      rw [Finset.sum_comm]
      have h := hdet f
      rw [sum_pi_fin2] at h
      rw [← h]
      refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun y₁ _ => ?_
      congr 1
      funext j; fin_cases j <;> rfl
    rw [h1, h2, sub_self]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)] at hdiff
  have hrest :
      ∑ y₁ ∈ Finset.univ.erase x₁,
        (∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons y₁ finZeroElim))
            (Fin.cons (f₀ x₀) (Fin.cons (f₁' y₁) finZeroElim)) -
          ∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons y₁ finZeroElim))
            (Fin.cons (f₀ x₀) (Fin.cons (f₁ y₁) finZeroElim))) = 0 := by
    refine Finset.sum_eq_zero fun y₁ hy₁ => ?_
    have hne : y₁ ≠ x₁ := (Finset.mem_erase.mp hy₁).1
    simp [f₁', Function.update_of_ne hne]
  rw [hrest, add_zero] at hdiff
  simp only [f₁', f₁, Function.update_self] at hdiff
  exact sub_eq_zero.mp hdiff

private lemma two_party_four_term_identity {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hdet : ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1)
    (x₀ : X 0) (x₁ : X 1) (a₀ a₀' : A 0) (a₁ a₁' : A 1) :
    P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀' (Fin.cons a₁' finZeroElim)) +
        P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀ (Fin.cons a₁ finZeroElim)) =
      P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀' (Fin.cons a₁ finZeroElim)) +
        P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀ (Fin.cons a₁' finZeroElim)) := by
  classical
  let f₁ : X 1 → A 1 := fun _ => a₁
  let f₁' : X 1 → A 1 := Function.update f₁ x₁ a₁'
  have h1 := two_party_marginal_zero_indep hdet x₀ a₀ a₀' f₁'
  have h2 := two_party_marginal_zero_indep hdet x₀ a₀ a₀' f₁
  have hdiff :
      ∑ y₁ : X 1,
        ((P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀' (Fin.cons (f₁' y₁) finZeroElim)) -
            P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀ (Fin.cons (f₁' y₁) finZeroElim))) -
          (P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀' (Fin.cons (f₁ y₁) finZeroElim)) -
            P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀ (Fin.cons (f₁ y₁) finZeroElim)))) = 0 := by
    simp only [Finset.sum_sub_distrib]
    linarith
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁)] at hdiff
  have hrest :
      ∑ y₁ ∈ Finset.univ.erase x₁,
        ((P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀' (Fin.cons (f₁' y₁) finZeroElim)) -
            P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀ (Fin.cons (f₁' y₁) finZeroElim))) -
          (P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀' (Fin.cons (f₁ y₁) finZeroElim)) -
            P (Fin.cons x₀ (Fin.cons y₁ finZeroElim)) (Fin.cons a₀ (Fin.cons (f₁ y₁) finZeroElim)))) = 0 := by
    refine Finset.sum_eq_zero fun y₁ hy₁ => ?_
    have hne : y₁ ≠ x₁ := (Finset.mem_erase.mp hy₁).1
    simp [f₁', Function.update_of_ne hne]
  rw [hrest, add_zero] at hdiff
  simp only [f₁', f₁, Function.update_self] at hdiff
  linarith

private lemma isOneWay01_isDeterministicMixture {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Finite (A i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hP : IsOneWay01 P) : IsDeterministicMixture P := by
  classical
  have : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite (A i)
  obtain ⟨p₀, K, hp₀, hp₀sum, hK, hKsum, hrep⟩ := hP
  let I := X 0 × (A 0 → X 1)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let W : I → ℝ := fun s => p₀ s.1 * ∏ a₀ : A 0, K s.1 a₀ (s.2 a₀)
  let Ω : I → ∀ j : Fin 2, (∀ i : Fin 2, A i) → X j :=
    fun s j a => Fin.cons (α := X) s.1 (Fin.cons (α := fun k : Fin 1 => X k.succ) (s.2 (a 0)) finZeroElim) j
  refine ⟨Fintype.card I, fun t => W (e t), fun t => Ω (e t), ?_, ?_, ?_, ?_⟩
  · intro t
    exact mul_nonneg (hp₀ (e t).1) (Finset.prod_nonneg fun a₀ _ => hK (e t).1 a₀ ((e t).2 a₀))
  · rw [Fintype.sum_equiv e (fun t => W (e t)) W (fun _ => rfl), Fintype.sum_prod_type]
    calc
      ∑ x₀ : X 0, ∑ g : A 0 → X 1, p₀ x₀ * ∏ a₀ : A 0, K x₀ a₀ (g a₀)
          = ∑ x₀ : X 0, p₀ x₀ * ∑ g : A 0 → X 1, ∏ a₀ : A 0, K x₀ a₀ (g a₀) := by
            refine Finset.sum_congr rfl fun x₀ _ => (Finset.mul_sum ..).symm
      _ = ∑ x₀ : X 0, p₀ x₀ * ∏ a₀ : A 0, ∑ x₁ : X 1, K x₀ a₀ x₁ := by
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            rw [← Fintype.prod_sum]
      _ = 1 := by
            simp_rw [hKsum, Finset.prod_const_one, mul_one]
            exact hp₀sum
  · intro t f
    let s := e t
    let a₀ : A 0 := f 0 s.1
    let a₁ : A 1 := f 1 (s.2 a₀)
    let aStar : ∀ i : Fin 2, A i :=
      Fin.cons (α := A) a₀ (Fin.cons (α := fun k : Fin 1 => A k.succ) a₁ finZeroElim)
    refine ⟨aStar, fun i => ?_, fun b hb => ?_⟩
    · fin_cases i
      · rfl
      · rfl
    · have hb0 : b 0 = a₀ := hb 0
      have hb1 : b 1 = a₁ := by
        have h1 := hb 1
        simpa [Ω, s, hb0, a₁] using h1
      funext i
      fin_cases i
      · exact hb0
      · exact hb1
  · intro x a
    rw [hrep x a,
      Fintype.sum_equiv e (fun t => W (e t) * detProcess (Ω (e t)) x a)
        (fun s => W s * detProcess (Ω s) x a) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hdetEq : ∀ (x₀ : X 0) (g : A 0 → X 1),
        detProcess (Ω (x₀, g)) x a =
          (if x₀ = x 0 then (1 : ℝ) else 0) * (if g (a 0) = x 1 then 1 else 0) := by
      intro x₀ g
      unfold detProcess
      have hiff : (x = fun j => Ω (x₀, g) j a) ↔ x₀ = x 0 ∧ g (a 0) = x 1 := by
        constructor
        · intro h
          exact ⟨(congrFun h 0).symm, (congrFun h 1).symm⟩
        · rintro ⟨h0, h1⟩
          funext j
          fin_cases j
          · exact h0.symm
          · exact h1.symm
      exact ite_one_zero_and_mul hiff
    simp_rw [hdetEq]
    have hinner : ∀ x₀ : X 0,
        (∑ g : A 0 → X 1,
          W (x₀, g) * ((if x₀ = x 0 then (1 : ℝ) else 0) * (if g (a 0) = x 1 then 1 else 0))) =
          if x₀ = x 0 then p₀ x₀ * K x₀ (a 0) (x 1) else 0 := by
      intro x₀
      by_cases h0 : x₀ = x 0
      · simp only [W, h0, ↓reduceIte, one_mul]
        have hrew : ∀ g : A 0 → X 1,
            p₀ (x 0) * (∏ a₀ : A 0, K (x 0) a₀ (g a₀)) * (if g (a 0) = x 1 then (1 : ℝ) else 0) =
              p₀ (x 0) * ((if g (a 0) = x 1 then (1 : ℝ) else 0) * ∏ a₀ : A 0, K (x 0) a₀ (g a₀)) := by
          intro g; ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [sum_pi_ite_prod (K (x 0)) (hKsum (x 0)) (a 0) (x 1)]
      · simp [h0]
    simp_rw [hinner]
    simp

private lemma isOneWay10_isDeterministicMixture {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Finite (A i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hP : IsOneWay10 P) : IsDeterministicMixture P := by
  classical
  have : ∀ i, Fintype (A i) := fun i => Fintype.ofFinite (A i)
  obtain ⟨p₁, K, hp₁, hp₁sum, hK, hKsum, hrep⟩ := hP
  let I := X 1 × (A 1 → X 0)
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let W : I → ℝ := fun s => p₁ s.1 * ∏ a₁ : A 1, K s.1 a₁ (s.2 a₁)
  let Ω : I → ∀ j : Fin 2, (∀ i : Fin 2, A i) → X j :=
    fun s j a => Fin.cons (α := X) (s.2 (a 1)) (Fin.cons (α := fun k : Fin 1 => X k.succ) s.1 finZeroElim) j
  refine ⟨Fintype.card I, fun t => W (e t), fun t => Ω (e t), ?_, ?_, ?_, ?_⟩
  · intro t
    exact mul_nonneg (hp₁ (e t).1) (Finset.prod_nonneg fun a₁ _ => hK (e t).1 a₁ ((e t).2 a₁))
  · rw [Fintype.sum_equiv e (fun t => W (e t)) W (fun _ => rfl), Fintype.sum_prod_type]
    calc
      ∑ x₁ : X 1, ∑ g : A 1 → X 0, p₁ x₁ * ∏ a₁ : A 1, K x₁ a₁ (g a₁)
          = ∑ x₁ : X 1, p₁ x₁ * ∑ g : A 1 → X 0, ∏ a₁ : A 1, K x₁ a₁ (g a₁) := by
            refine Finset.sum_congr rfl fun x₁ _ => (Finset.mul_sum ..).symm
      _ = ∑ x₁ : X 1, p₁ x₁ * ∏ a₁ : A 1, ∑ x₀ : X 0, K x₁ a₁ x₀ := by
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            rw [← Fintype.prod_sum]
      _ = 1 := by
            simp_rw [hKsum, Finset.prod_const_one, mul_one]
            exact hp₁sum
  · intro t f
    let s := e t
    let a₁ : A 1 := f 1 s.1
    let a₀ : A 0 := f 0 (s.2 a₁)
    let aStar : ∀ i : Fin 2, A i :=
      Fin.cons (α := A) a₀ (Fin.cons (α := fun k : Fin 1 => A k.succ) a₁ finZeroElim)
    refine ⟨aStar, fun i => ?_, fun b hb => ?_⟩
    · fin_cases i
      · rfl
      · rfl
    · have hb1 : b 1 = a₁ := hb 1
      have hb0 : b 0 = a₀ := by
        have h0 := hb 0
        simpa [Ω, s, hb1, a₀] using h0
      funext i
      fin_cases i
      · exact hb0
      · exact hb1
  · intro x a
    rw [hrep x a,
      Fintype.sum_equiv e (fun t => W (e t) * detProcess (Ω (e t)) x a)
        (fun s => W s * detProcess (Ω s) x a) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hdetEq : ∀ (x₁ : X 1) (g : A 1 → X 0),
        detProcess (Ω (x₁, g)) x a =
          (if x₁ = x 1 then (1 : ℝ) else 0) * (if g (a 1) = x 0 then 1 else 0) := by
      intro x₁ g
      unfold detProcess
      have hiff : (x = fun j => Ω (x₁, g) j a) ↔ x₁ = x 1 ∧ g (a 1) = x 0 := by
        constructor
        · intro h
          exact ⟨(congrFun h 1).symm, (congrFun h 0).symm⟩
        · rintro ⟨h1, h0⟩
          funext j
          fin_cases j
          · exact h0.symm
          · exact h1.symm
      exact ite_one_zero_and_mul hiff
    simp_rw [hdetEq]
    have hinner : ∀ x₁ : X 1,
        (∑ g : A 1 → X 0,
          W (x₁, g) * ((if x₁ = x 1 then (1 : ℝ) else 0) * (if g (a 1) = x 0 then 1 else 0))) =
          if x₁ = x 1 then p₁ x₁ * K x₁ (a 1) (x 0) else 0 := by
      intro x₁
      by_cases h1 : x₁ = x 1
      · simp only [W, h1, ↓reduceIte, one_mul]
        have hrew : ∀ g : A 1 → X 0,
            p₁ (x 1) * (∏ a₁ : A 1, K (x 1) a₁ (g a₁)) * (if g (a 1) = x 0 then (1 : ℝ) else 0) =
              p₁ (x 1) * ((if g (a 1) = x 0 then (1 : ℝ) else 0) * ∏ a₁ : A 1, K (x 1) a₁ (g a₁)) := by
          intro g; ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [sum_pi_ite_prod (K (x 1)) (hKsum (x 1)) (a 1) (x 0)]
      · simp [h1]
    simp_rw [hinner]
    simp

private lemma isCausallySeparableTwo_isDeterministicMixture {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Finite (A i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hP : IsCausallySeparableTwo P) : IsDeterministicMixture P := by
  obtain ⟨q, P₀₁, P₁₀, hq0, hq1, h01, h10, hrep⟩ := hP
  have hmix := isDeterministicMixture_finset_convex (n := 2)
    (fun k : Fin 2 => match k with | 0 => q | 1 => 1 - q)
    (fun k : Fin 2 => match k with | 0 => P₀₁ | 1 => P₁₀)
    (fun k => by fin_cases k <;> linarith)
    (by simp [Fin.sum_univ_two])
    (fun k => by
      fin_cases k
      · exact isOneWay01_isDeterministicMixture h01
      · exact isOneWay10_isDeterministicMixture h10)
  obtain ⟨m, w, ω, hw, hsum, hcon, hQ⟩ := hmix
  refine ⟨m, w, ω, hw, hsum, hcon, fun x a => ?_⟩
  have h := hQ x a
  simp only [Fin.sum_univ_two] at h
  rw [hrep x a, h]

private lemma two_party_stochastic_isCausallySeparableTwo {X A : Fin 2 → Type*}
    [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ}
    (hP : IsStochasticProcess P) : IsCausallySeparableTwo P := by
  classical
  obtain ⟨hX0, hX1⟩ := two_party_stochastic_nonempty_X hP
  have x₀s : X 0 := Classical.choice hX0
  have x₁s : X 1 := Classical.choice hX1
  have a₀s : A 0 := Classical.arbitrary (A 0)
  have a₁s : A 1 := Classical.arbitrary (A 1)
  obtain ⟨hnn, hdet⟩ := (isStochasticProcess_iff_det P).mp hP
  have hexMin : ∀ (x₀ : X 0) (x₁ : X 1),
      ∃ a₁m : A 1, ∀ a₁ : A 1,
        P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁m finZeroElim)) ≤
          P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁ finZeroElim)) := by
    intro x₀ x₁
    obtain ⟨a₁m, _, hmin⟩ := Finset.exists_min_image Finset.univ
      (fun a₁ : A 1 =>
        P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁ finZeroElim)))
      Finset.univ_nonempty
    exact ⟨a₁m, fun a₁ => hmin a₁ (Finset.mem_univ a₁)⟩
  choose a₁m ha₁m using hexMin
  let Aterm : X 0 → X 1 → A 0 → ℝ := fun x₀ x₁ a₀ =>
    P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀ (Fin.cons (a₁m x₀ x₁) finZeroElim))
  let Bterm : X 0 → X 1 → A 1 → ℝ := fun x₀ x₁ a₁ =>
    P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁ finZeroElim)) -
      P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons (a₁m x₀ x₁) finZeroElim))
  have hAnn : ∀ x₀ x₁ a₀, 0 ≤ Aterm x₀ x₁ a₀ := fun x₀ x₁ a₀ => hnn _ _
  have hBnn : ∀ x₀ x₁ a₁, 0 ≤ Bterm x₀ x₁ a₁ := fun x₀ x₁ a₁ => sub_nonneg.mpr (ha₁m x₀ x₁ a₁)
  have hAB : ∀ x₀ x₁ a₀ a₁,
      Aterm x₀ x₁ a₀ + Bterm x₀ x₁ a₁ =
        P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀ (Fin.cons a₁ finZeroElim)) := by
    intro x₀ x₁ a₀ a₁
    have h4 := two_party_four_term_identity hdet x₀ x₁ a₀s a₀ (a₁m x₀ x₁) a₁
    dsimp only [Aterm, Bterm]
    linarith
  let m₀ : X 0 → ℝ := fun x₀ => ∑ x₁ : X 1, Aterm x₀ x₁ a₀s
  let m₁ : X 1 → ℝ := fun x₁ => ∑ x₀ : X 0, Bterm x₀ x₁ a₁s
  have hm₀_eq : ∀ x₀ a₀, ∑ x₁ : X 1, Aterm x₀ x₁ a₀ = m₀ x₀ := by
    intro x₀ a₀
    have hpt : ∀ x₁ : X 1,
        Aterm x₀ x₁ a₀ - Aterm x₀ x₁ a₀s =
          P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀ (Fin.cons a₁s finZeroElim)) -
            P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁s finZeroElim)) := by
      intro x₁
      have h4 := two_party_four_term_identity hdet x₀ x₁ a₀s a₀ (a₁m x₀ x₁) a₁s
      dsimp only [Aterm]
      linarith
    have hsub : ∑ x₁ : X 1, Aterm x₀ x₁ a₀ - ∑ x₁ : X 1, Aterm x₀ x₁ a₀s = 0 := by
      rw [← Finset.sum_sub_distrib]
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib,
        two_party_marginal_zero_indep hdet x₀ a₀s a₀ (fun _ => a₁s), sub_self]
    exact sub_eq_zero.mp hsub
  have hm₁_eq : ∀ x₁ a₁, ∑ x₀ : X 0, Bterm x₀ x₁ a₁ = m₁ x₁ := by
    intro x₁ a₁
    have hsub : ∑ x₀ : X 0, Bterm x₀ x₁ a₁ - ∑ x₀ : X 0, Bterm x₀ x₁ a₁s = 0 := by
      dsimp only [Bterm]
      simp only [Finset.sum_sub_distrib]
      have h1 := two_party_marginal_one_indep hdet x₁ a₁s a₁ (fun _ => a₀s)
      linarith
    exact sub_eq_zero.mp hsub
  have hm₀_nn : ∀ x₀, 0 ≤ m₀ x₀ := fun x₀ => Finset.sum_nonneg fun x₁ _ => hAnn x₀ x₁ a₀s
  have hm₁_nn : ∀ x₁, 0 ≤ m₁ x₁ := fun x₁ => Finset.sum_nonneg fun x₀ _ => hBnn x₀ x₁ a₁s
  let q : ℝ := ∑ x₀ : X 0, m₀ x₀
  have hq_nn : 0 ≤ q := Finset.sum_nonneg fun x₀ _ => hm₀_nn x₀
  have hq_tot : q + ∑ x₁ : X 1, m₁ x₁ = 1 := by
    calc
      q + ∑ x₁ : X 1, m₁ x₁
          = (∑ x₀ : X 0, ∑ x₁ : X 1, Aterm x₀ x₁ a₀s) +
              (∑ x₀ : X 0, ∑ x₁ : X 1, Bterm x₀ x₁ a₁s) := by
            congr 1
            exact Finset.sum_comm
      _ = ∑ x₀ : X 0, ∑ x₁ : X 1, (Aterm x₀ x₁ a₀s + Bterm x₀ x₁ a₁s) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x₀ _ => (Finset.sum_add_distrib).symm
      _ = ∑ x₀ : X 0, ∑ x₁ : X 1,
            P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁s finZeroElim)) := by
            refine Finset.sum_congr rfl fun x₀ _ => Finset.sum_congr rfl fun x₁ _ =>
              hAB x₀ x₁ a₀s a₁s
      _ = 1 := by
            have h := hdet
              (fun i _ => Fin.cons (α := A) a₀s
                (Fin.cons (α := fun k : Fin 1 => A k.succ) a₁s finZeroElim) i)
            rw [sum_pi_fin2] at h
            exact h
  have hm₁_sum : ∑ x₁ : X 1, m₁ x₁ = 1 - q := by linarith
  have hq_le1 : q ≤ 1 := by
    have hnn1 : 0 ≤ ∑ x₁ : X 1, m₁ x₁ := Finset.sum_nonneg fun x₁ _ => hm₁_nn x₁
    linarith
  have hex01 : ∃ P₀₁ : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ,
      IsOneWay01 P₀₁ ∧ ∀ x a, q * P₀₁ x a = Aterm (x 0) (x 1) (a 0) := by
    by_cases hq0 : q = 0
    · let p₀ : X 0 → ℝ := fun x₀ => if x₀ = x₀s then 1 else 0
      let K : X 0 → A 0 → X 1 → ℝ := fun _ _ x₁ => if x₁ = x₁s then 1 else 0
      refine ⟨fun x a => p₀ (x 0) * K (x 0) (a 0) (x 1),
        ⟨p₀, K, fun x₀ => by simp only [p₀]; split_ifs <;> norm_num, by simp [p₀],
          fun _ _ x₁ => by simp only [K]; split_ifs <;> norm_num, fun _ _ => by simp [K],
          fun _ _ => rfl⟩,
        fun x a => ?_⟩
      rw [hq0, zero_mul]
      have hm0 : m₀ (x 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x₀ _ => hm₀_nn x₀)).mp hq0 (x 0) (Finset.mem_univ _)
      have hA0 : Aterm (x 0) (x 1) (a 0) = 0 := by
        have hsum0 : ∑ x₁ : X 1, Aterm (x 0) x₁ (a 0) = 0 := by rw [hm₀_eq, hm0]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun x₁ _ => hAnn (x 0) x₁ (a 0))).mp
          hsum0 (x 1) (Finset.mem_univ _)
      exact hA0.symm
    · let p₀ : X 0 → ℝ := fun x₀ => m₀ x₀ / q
      let K : X 0 → A 0 → X 1 → ℝ := fun x₀ a₀ x₁ =>
        if m₀ x₀ = 0 then (if x₁ = x₁s then 1 else 0) else Aterm x₀ x₁ a₀ / m₀ x₀
      refine ⟨fun x a => p₀ (x 0) * K (x 0) (a 0) (x 1),
        ⟨p₀, K, fun x₀ => div_nonneg (hm₀_nn x₀) hq_nn, ?_, ?_, ?_, fun _ _ => rfl⟩,
        fun x a => ?_⟩
      · simp only [p₀, ← Finset.sum_div]
        exact div_self hq0
      · intro x₀ a₀ x₁
        simp only [K]
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hAnn x₀ x₁ a₀) (hm₀_nn x₀)
      · intro x₀ a₀
        simp only [K]
        split_ifs with hm
        · simp
        · rw [← Finset.sum_div, hm₀_eq, div_self hm]
      · simp only [p₀, K]
        by_cases hm : m₀ (x 0) = 0
        · simp only [hm, ↓reduceIte, zero_div, mul_zero, zero_mul]
          have hsum0 : ∑ x₁ : X 1, Aterm (x 0) x₁ (a 0) = 0 := by rw [hm₀_eq, hm]
          exact ((Finset.sum_eq_zero_iff_of_nonneg (fun x₁ _ => hAnn (x 0) x₁ (a 0))).mp
            hsum0 (x 1) (Finset.mem_univ _)).symm
        · simp only [hm, ↓reduceIte]
          field_simp [hq0, hm]
  have hex10 : ∃ P₁₀ : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ,
      IsOneWay10 P₁₀ ∧ ∀ x a, (1 - q) * P₁₀ x a = Bterm (x 0) (x 1) (a 1) := by
    by_cases hq1 : 1 - q = 0
    · let p₁ : X 1 → ℝ := fun x₁ => if x₁ = x₁s then 1 else 0
      let K : X 1 → A 1 → X 0 → ℝ := fun _ _ x₀ => if x₀ = x₀s then 1 else 0
      refine ⟨fun x a => p₁ (x 1) * K (x 1) (a 1) (x 0),
        ⟨p₁, K, fun x₁ => by simp only [p₁]; split_ifs <;> norm_num, by simp [p₁],
          fun _ _ x₀ => by simp only [K]; split_ifs <;> norm_num, fun _ _ => by simp [K],
          fun _ _ => rfl⟩,
        fun x a => ?_⟩
      rw [hq1, zero_mul]
      have hm1sum0 : ∑ x₁ : X 1, m₁ x₁ = 0 := by rw [hm₁_sum, hq1]
      have hm1 : m₁ (x 1) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun x₁ _ => hm₁_nn x₁)).mp
          hm1sum0 (x 1) (Finset.mem_univ _)
      have hB0 : Bterm (x 0) (x 1) (a 1) = 0 := by
        have hsum0 : ∑ x₀ : X 0, Bterm x₀ (x 1) (a 1) = 0 := by rw [hm₁_eq, hm1]
        exact (Finset.sum_eq_zero_iff_of_nonneg (fun x₀ _ => hBnn x₀ (x 1) (a 1))).mp
          hsum0 (x 0) (Finset.mem_univ _)
      exact hB0.symm
    · let p₁ : X 1 → ℝ := fun x₁ => m₁ x₁ / (1 - q)
      let K : X 1 → A 1 → X 0 → ℝ := fun x₁ a₁ x₀ =>
        if m₁ x₁ = 0 then (if x₀ = x₀s then 1 else 0) else Bterm x₀ x₁ a₁ / m₁ x₁
      refine ⟨fun x a => p₁ (x 1) * K (x 1) (a 1) (x 0),
        ⟨p₁, K, fun x₁ => div_nonneg (hm₁_nn x₁) (by linarith), ?_, ?_, ?_, fun _ _ => rfl⟩,
        fun x a => ?_⟩
      · simp only [p₁, ← Finset.sum_div, hm₁_sum]
        exact div_self hq1
      · intro x₁ a₁ x₀
        simp only [K]
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hBnn x₀ x₁ a₁) (hm₁_nn x₁)
      · intro x₁ a₁
        simp only [K]
        split_ifs with hm
        · simp
        · rw [← Finset.sum_div, hm₁_eq, div_self hm]
      · simp only [p₁, K]
        by_cases hm : m₁ (x 1) = 0
        · simp only [hm, ↓reduceIte, zero_div, mul_zero, zero_mul]
          have hsum0 : ∑ x₀ : X 0, Bterm x₀ (x 1) (a 1) = 0 := by rw [hm₁_eq, hm]
          exact ((Finset.sum_eq_zero_iff_of_nonneg (fun x₀ _ => hBnn x₀ (x 1) (a 1))).mp
            hsum0 (x 0) (Finset.mem_univ _)).symm
        · simp only [hm, ↓reduceIte]
          field_simp [hq1, hm]
  obtain ⟨P₀₁, h01, hqP01⟩ := hex01
  obtain ⟨P₁₀, h10, hqP10⟩ := hex10
  refine ⟨q, P₀₁, P₁₀, hq_nn, hq_le1, h01, h10, fun x a => ?_⟩
  rw [hqP01 x a, hqP10 x a, hAB (x 0) (x 1) (a 0) (a 1), fin2_eta x, fin2_eta a]

theorem two_party_stochastic_process_classification
    {X A : Fin 2 → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (P : (∀ i : Fin 2, X i) → (∀ i : Fin 2, A i) → ℝ) :
    (IsStochasticProcess P ↔
      ((∀ x a, 0 ≤ P x a) ∧ ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1)) ∧
    (IsStochasticProcess P ↔ IsCausallySeparableTwo P) ∧
    (IsStochasticProcess P ↔ IsDeterministicMixture P) ∧
    (IsOneWay01 P ↔ IsStochasticProcess P ∧ ∀ x a b, a 0 = b 0 → P x a = P x b) ∧
    (IsOneWay10 P ↔ IsStochasticProcess P ∧ ∀ x a b, a 1 = b 1 → P x a = P x b) := by
  classical
  have h1 : IsStochasticProcess P ↔
      ((∀ x a, 0 ≤ P x a) ∧ ∀ f : ∀ i, X i → A i, ∑ x : ∀ i, X i, P x (fun i => f i (x i)) = 1) :=
    isStochasticProcess_iff_det P
  have h2 : IsStochasticProcess P ↔ IsCausallySeparableTwo P :=
    ⟨two_party_stochastic_isCausallySeparableTwo,
      fun h => isDeterministicMixture_isStochasticProcess
        (isCausallySeparableTwo_isDeterministicMixture h)⟩
  have h3 : IsStochasticProcess P ↔ IsDeterministicMixture P :=
    ⟨fun h => isCausallySeparableTwo_isDeterministicMixture (h2.mp h),
      isDeterministicMixture_isStochasticProcess⟩
  have h4 : IsOneWay01 P ↔ IsStochasticProcess P ∧ ∀ x a b, a 0 = b 0 → P x a = P x b := by
    constructor
    · intro h01
      refine ⟨isDeterministicMixture_isStochasticProcess (isOneWay01_isDeterministicMixture h01),
        fun x a b hab => ?_⟩
      obtain ⟨p₀, K, _, _, _, _, hrep⟩ := h01
      rw [hrep x a, hrep x b, hab]
    · rintro ⟨hP, hind⟩
      obtain ⟨hX0, hX1⟩ := two_party_stochastic_nonempty_X hP
      have x₁s : X 1 := Classical.choice hX1
      have a₀s : A 0 := Classical.arbitrary (A 0)
      have a₁s : A 1 := Classical.arbitrary (A 1)
      obtain ⟨hnn, hdet⟩ := h1.mp hP
      let p₀ : X 0 → ℝ := fun x₀ =>
        ∑ x₁ : X 1, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁s finZeroElim))
      let K : X 0 → A 0 → X 1 → ℝ := fun x₀ a₀ x₁ =>
        if p₀ x₀ = 0 then (if x₁ = x₁s then 1 else 0)
        else P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀ (Fin.cons a₁s finZeroElim)) / p₀ x₀
      have hp₀_nn : ∀ x₀, 0 ≤ p₀ x₀ := fun x₀ => Finset.sum_nonneg fun x₁ _ => hnn _ _
      have hp₀_eq : ∀ x₀ a₀,
          ∑ x₁ : X 1, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
            (Fin.cons a₀ (Fin.cons a₁s finZeroElim)) = p₀ x₀ :=
        fun x₀ a₀ => two_party_marginal_zero_indep hdet x₀ a₀s a₀ (fun _ => a₁s)
      refine ⟨p₀, K, hp₀_nn, ?_, ?_, ?_, ?_⟩
      · have h := hdet
          (fun i _ => Fin.cons (α := A) a₀s
            (Fin.cons (α := fun k : Fin 1 => A k.succ) a₁s finZeroElim) i)
        rw [sum_pi_fin2] at h
        exact h
      · intro x₀ a₀ x₁
        simp only [K]
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hnn _ _) (hp₀_nn x₀)
      · intro x₀ a₀
        simp only [K]
        split_ifs with hp
        · simp
        · rw [← Finset.sum_div, hp₀_eq, div_self hp]
      · intro x a
        have hPa : P x a = P (Fin.cons (x 0) (Fin.cons (x 1) finZeroElim))
            (Fin.cons (a 0) (Fin.cons a₁s finZeroElim)) := by
          rw [fin2_eta x]
          exact hind x a (Fin.cons (a 0) (Fin.cons a₁s finZeroElim)) rfl
        rw [hPa]
        simp only [K]
        by_cases hp : p₀ (x 0) = 0
        · simp only [hp, ↓reduceIte, zero_mul]
          have hsum0 : ∑ x₁ : X 1,
              P (Fin.cons (x 0) (Fin.cons x₁ finZeroElim))
                (Fin.cons (a 0) (Fin.cons a₁s finZeroElim)) = 0 := by
            rw [hp₀_eq, hp]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun x₁ _ => hnn _ _)).mp
            hsum0 (x 1) (Finset.mem_univ _)
        · simp only [hp, ↓reduceIte]
          field_simp [hp]
  have h5 : IsOneWay10 P ↔ IsStochasticProcess P ∧ ∀ x a b, a 1 = b 1 → P x a = P x b := by
    constructor
    · intro h10
      refine ⟨isDeterministicMixture_isStochasticProcess (isOneWay10_isDeterministicMixture h10),
        fun x a b hab => ?_⟩
      obtain ⟨p₁, K, _, _, _, _, hrep⟩ := h10
      rw [hrep x a, hrep x b, hab]
    · rintro ⟨hP, hind⟩
      obtain ⟨hX0, hX1⟩ := two_party_stochastic_nonempty_X hP
      have x₀s : X 0 := Classical.choice hX0
      have a₀s : A 0 := Classical.arbitrary (A 0)
      have a₁s : A 1 := Classical.arbitrary (A 1)
      obtain ⟨hnn, hdet⟩ := h1.mp hP
      let p₁ : X 1 → ℝ := fun x₁ =>
        ∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁s finZeroElim))
      let K : X 1 → A 1 → X 0 → ℝ := fun x₁ a₁ x₀ =>
        if p₁ x₁ = 0 then (if x₀ = x₀s then 1 else 0)
        else P (Fin.cons x₀ (Fin.cons x₁ finZeroElim)) (Fin.cons a₀s (Fin.cons a₁ finZeroElim)) / p₁ x₁
      have hp₁_nn : ∀ x₁, 0 ≤ p₁ x₁ := fun x₁ => Finset.sum_nonneg fun x₀ _ => hnn _ _
      have hp₁_eq : ∀ x₁ a₁,
          ∑ x₀ : X 0, P (Fin.cons x₀ (Fin.cons x₁ finZeroElim))
            (Fin.cons a₀s (Fin.cons a₁ finZeroElim)) = p₁ x₁ :=
        fun x₁ a₁ => two_party_marginal_one_indep hdet x₁ a₁s a₁ (fun _ => a₀s)
      refine ⟨p₁, K, hp₁_nn, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_comm]
        have h := hdet
          (fun i _ => Fin.cons (α := A) a₀s
            (Fin.cons (α := fun k : Fin 1 => A k.succ) a₁s finZeroElim) i)
        rw [sum_pi_fin2] at h
        exact h
      · intro x₁ a₁ x₀
        simp only [K]
        split_ifs
        · norm_num
        · norm_num
        · exact div_nonneg (hnn _ _) (hp₁_nn x₁)
      · intro x₁ a₁
        simp only [K]
        split_ifs with hp
        · simp
        · rw [← Finset.sum_div, hp₁_eq, div_self hp]
      · intro x a
        have hPa : P x a = P (Fin.cons (x 0) (Fin.cons (x 1) finZeroElim))
            (Fin.cons a₀s (Fin.cons (a 1) finZeroElim)) := by
          rw [fin2_eta x]
          exact hind x a (Fin.cons a₀s (Fin.cons (a 1) finZeroElim)) rfl
        rw [hPa]
        simp only [K]
        by_cases hp : p₁ (x 1) = 0
        · simp only [hp, ↓reduceIte, zero_mul]
          have hsum0 : ∑ x₀ : X 0,
              P (Fin.cons x₀ (Fin.cons (x 1) finZeroElim))
                (Fin.cons a₀s (Fin.cons (a 1) finZeroElim)) = 0 := by
            rw [hp₁_eq, hp]
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun x₀ _ => hnn _ _)).mp
            hsum0 (x 0) (Finset.mem_univ _)
        · simp only [hp, ↓reduceIte]
          field_simp [hp]
  exact ⟨h1, h2, h3, h4, h5⟩

private lemma pi_fin3_eq_iff {Y : Fin 3 → Type*} (k : Fin 3) (y₁ y₂ : ∀ i : Fin 3, Y i) :
    y₁ = y₂ ↔ y₁ k = y₂ k ∧
      (fun j : Fin 2 => y₁ (otherParties k j)) = (fun j : Fin 2 => y₂ (otherParties k j)) := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨hk, hrest⟩
    funext i
    have hcases : i = k ∨ i = otherParties k 0 ∨ i = otherParties k 1 := by
      fin_cases k <;> fin_cases i <;> decide
    rcases hcases with rfl | rfl | rfl
    · exact hk
    · exact congrFun hrest 0
    · exact congrFun hrest 1

private lemma isFirstPartyCausalThree_isDeterministicMixture
    {X A : Fin 3 → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (k : Fin 3) {P : (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ}
    (hP : IsFirstPartyCausalThree k P) : IsDeterministicMixture P := by
  classical
  obtain ⟨p, Q, hp, hpsum, hQ, hrep⟩ := hP
  have hQmix : ∀ (xk : X k) (ak : A k), IsDeterministicMixture (Q xk ak) := fun xk ak =>
    (two_party_stochastic_process_classification (Q xk ak)).2.2.1.mp (hQ xk ak)
  choose m u η hu husum hcon hQrep using hQmix
  have hk0 : otherParties k 0 ≠ k := by fin_cases k <;> decide
  have hk1 : otherParties k 1 ≠ k := by fin_cases k <;> decide
  have h01 : otherParties k 1 ≠ otherParties k 0 := by fin_cases k <;> decide
  let joinX : X k → (∀ j : Fin 2, X (otherParties k j)) → ∀ i : Fin 3, X i :=
    fun yk yr i =>
      if h0 : i = k then h0 ▸ yk
      else if h1 : i = otherParties k 0 then h1 ▸ yr 0
      else
        have h2 : i = otherParties k 1 := by
          fin_cases k <;> fin_cases i <;> simp [otherParties] at h0 h1 ⊢
        h2 ▸ yr 1
  let joinA : A k → (∀ j : Fin 2, A (otherParties k j)) → ∀ i : Fin 3, A i :=
    fun yk yr i =>
      if h0 : i = k then h0 ▸ yk
      else if h1 : i = otherParties k 0 then h1 ▸ yr 0
      else
        have h2 : i = otherParties k 1 := by
          fin_cases k <;> fin_cases i <;> simp [otherParties] at h0 h1 ⊢
        h2 ▸ yr 1
  have hjoinX_k : ∀ (yk : X k) (yr : ∀ j : Fin 2, X (otherParties k j)),
      joinX yk yr k = yk := fun yk yr => by simp only [joinX, ↓reduceDIte]
  have hjoinX_other : ∀ (yk : X k) (yr : ∀ j : Fin 2, X (otherParties k j)) (j : Fin 2),
      joinX yk yr (otherParties k j) = yr j := by
    intro yk yr j
    fin_cases j
    · change joinX yk yr (otherParties k 0) = yr 0
      simp only [joinX, hk0, ↓reduceDIte]
    · change joinX yk yr (otherParties k 1) = yr 1
      simp only [joinX, hk1, h01, ↓reduceDIte]
  have hjoinA_k : ∀ (yk : A k) (yr : ∀ j : Fin 2, A (otherParties k j)),
      joinA yk yr k = yk := fun yk yr => by simp only [joinA, ↓reduceDIte]
  have hjoinA_other : ∀ (yk : A k) (yr : ∀ j : Fin 2, A (otherParties k j)) (j : Fin 2),
      joinA yk yr (otherParties k j) = yr j := by
    intro yk yr j
    fin_cases j
    · change joinA yk yr (otherParties k 0) = yr 0
      simp only [joinA, hk0, ↓reduceDIte]
    · change joinA yk yr (otherParties k 1) = yr 1
      simp only [joinA, hk1, h01, ↓reduceDIte]
  let I := Σ xk : X k, (∀ ak : A k, Fin (m xk ak))
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let W : I → ℝ := fun s => p s.1 * ∏ ak : A k, u s.1 ak (s.2 ak)
  let Ω : I → ∀ i : Fin 3, (∀ l : Fin 3, A l) → X i := fun s i a =>
    joinX s.1 (fun j => η s.1 (a k) (s.2 (a k)) j (fun l => a (otherParties k l))) i
  refine ⟨Fintype.card I, fun t => W (e t), fun t => Ω (e t), ?_, ?_, ?_, ?_⟩
  · intro t
    exact mul_nonneg (hp (e t).1) (Finset.prod_nonneg fun ak _ => hu (e t).1 ak ((e t).2 ak))
  · rw [Fintype.sum_equiv e (fun t => W (e t)) W (fun _ => rfl), Fintype.sum_sigma]
    calc
      ∑ xk : X k, ∑ g : (∀ ak : A k, Fin (m xk ak)), p xk * ∏ ak : A k, u xk ak (g ak)
          = ∑ xk : X k, p xk * ∑ g : (∀ ak : A k, Fin (m xk ak)), ∏ ak : A k, u xk ak (g ak) := by
            refine Finset.sum_congr rfl fun xk _ => (Finset.mul_sum ..).symm
      _ = ∑ xk : X k, p xk * ∏ ak : A k, ∑ r : Fin (m xk ak), u xk ak r := by
            refine Finset.sum_congr rfl fun xk _ => ?_
            rw [← Fintype.prod_sum]
      _ = 1 := by
            simp_rw [husum, Finset.prod_const_one, mul_one]
            exact hpsum
  · intro t f
    let s := e t
    let ak₀ : A k := f k s.1
    let f' : ∀ j : Fin 2, X (otherParties k j) → A (otherParties k j) :=
      fun j y => f (otherParties k j) y
    obtain ⟨b₀, hb₀, hb₀uniq⟩ := hcon s.1 ak₀ (s.2 ak₀) f'
    let aStar : ∀ i : Fin 3, A i := joinA ak₀ b₀
    have haStar_k : aStar k = ak₀ := hjoinA_k ak₀ b₀
    have haStar_other : (fun j : Fin 2 => aStar (otherParties k j)) = b₀ :=
      funext fun j => hjoinA_other ak₀ b₀ j
    have hηeq : ∀ {ak₁ ak₂ : A k}, ak₁ = ak₂ →
        η s.1 ak₁ (s.2 ak₁) = η s.1 ak₂ (s.2 ak₂) := by
      rintro _ _ rfl
      rfl
    refine ⟨aStar, fun i => ?_, fun b hb => ?_⟩
    · have hcases : i = k ∨ i = otherParties k 0 ∨ i = otherParties k 1 := by
        fin_cases k <;> fin_cases i <;> decide
      rcases hcases with rfl | rfl | rfl
      · simp only [Ω, haStar_k, hjoinX_k, ak₀, s]
      · have h0 := hb₀ 0
        rw [show aStar (otherParties k 0) = b₀ 0 from hjoinA_other ak₀ b₀ 0]
        simp only [Ω, hjoinX_other, haStar_other]
        rw [hηeq haStar_k]
        exact h0
      · have h1 := hb₀ 1
        rw [show aStar (otherParties k 1) = b₀ 1 from hjoinA_other ak₀ b₀ 1]
        simp only [Ω, hjoinX_other, haStar_other]
        rw [hηeq haStar_k]
        exact h1
    · have hbk : b k = ak₀ := by
        have h := hb k
        simpa only [Ω, hjoinX_k, ak₀, s] using h
      have hbrest : (fun j : Fin 2 => b (otherParties k j)) = b₀ := by
        refine hb₀uniq (fun j => b (otherParties k j)) fun j => ?_
        have h := hb (otherParties k j)
        simp only [Ω, hjoinX_other, f', s] at h ⊢
        rw [hηeq hbk] at h
        exact h
      exact (pi_fin3_eq_iff k b aStar).mpr ⟨hbk.trans haStar_k.symm, hbrest.trans haStar_other.symm⟩
  · intro x a
    rw [hrep x a,
      Fintype.sum_equiv e (fun t => W (e t) * detProcess (Ω (e t)) x a)
        (fun s => W s * detProcess (Ω s) x a) (fun _ => rfl),
      Fintype.sum_sigma]
    have hdetEq : ∀ (xk : X k) (g : ∀ ak : A k, Fin (m xk ak)),
        detProcess (Ω ⟨xk, g⟩) x a =
          (if xk = x k then (1 : ℝ) else 0) *
            detProcess (η xk (a k) (g (a k)))
              (fun j => x (otherParties k j)) (fun j => a (otherParties k j)) := by
      intro xk g
      unfold detProcess
      have hiff :
          (x = fun i => Ω ⟨xk, g⟩ i a) ↔
            xk = x k ∧
              (fun j => x (otherParties k j)) =
                fun j => η xk (a k) (g (a k)) j (fun l => a (otherParties k l)) := by
        rw [pi_fin3_eq_iff k]
        simp only [Ω, hjoinX_k, hjoinX_other]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2⟩⟩
      exact ite_one_zero_and_mul hiff
    simp_rw [hdetEq]
    have hinner : ∀ xk : X k,
        (∑ g : (∀ ak : A k, Fin (m xk ak)),
          W ⟨xk, g⟩ * ((if xk = x k then (1 : ℝ) else 0) *
            detProcess (η xk (a k) (g (a k)))
              (fun j => x (otherParties k j)) (fun j => a (otherParties k j)))) =
          if xk = x k then
            p xk * Q xk (a k) (fun j => x (otherParties k j)) (fun j => a (otherParties k j))
          else 0 := by
      intro xk
      by_cases hx : xk = x k
      · subst hx
        simp only [W, ↓reduceIte, one_mul]
        have hrew : ∀ g : (∀ ak : A k, Fin (m (x k) ak)),
            p (x k) * (∏ ak : A k, u (x k) ak (g ak)) *
              detProcess (η (x k) (a k) (g (a k)))
                (fun j => x (otherParties k j)) (fun j => a (otherParties k j)) =
              p (x k) * (detProcess (η (x k) (a k) (g (a k)))
                (fun j => x (otherParties k j)) (fun j => a (otherParties k j)) *
                  ∏ ak : A k, u (x k) ak (g ak)) := by
          intro g; ring
        simp_rw [hrew, ← Finset.mul_sum]
        rw [sum_pi_prod_at (u (x k)) (husum (x k)) (a k)
          (fun r => detProcess (η (x k) (a k) r)
            (fun j => x (otherParties k j)) (fun j => a (otherParties k j)))]
        rw [← hQrep (x k) (a k)]
      · simp [hx]
    simp_rw [hinner]
    simp

private lemma isCausallySeparableThree_isDeterministicMixture
    {X A : Fin 3 → Type} [∀ i, Fintype (X i)] [∀ i, Fintype (A i)]
    {P : (∀ i : Fin 3, X i) → (∀ i : Fin 3, A i) → ℝ}
    (hP : IsCausallySeparableThree P) : IsDeterministicMixture P := by
  obtain ⟨w, Q, hw, hwsum, hQ, hrep⟩ := hP
  have hX : ∀ k : Fin 3, Nonempty (X k) := by
    intro k
    obtain ⟨p, _, _, hpsum, _, _⟩ := hQ k
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    simp at hpsum
  by_cases hA : ∀ i : Fin 3, Nonempty (A i)
  · have hmix := isDeterministicMixture_finset_convex w Q hw hwsum fun k =>
      isFirstPartyCausalThree_isDeterministicMixture k (hQ k)
    obtain ⟨m, u, ω, hu, husum, hcon, hQrep⟩ := hmix
    exact ⟨m, u, ω, hu, husum, hcon, fun x a => (hrep x a).trans (hQrep x a)⟩
  · push Not at hA
    obtain ⟨i₀, hi₀⟩ := hA
    obtain ⟨x₀⟩ := hX i₀
    refine ⟨1, fun _ => 1, fun _ _ a => False.elim (hi₀.false (a i₀)),
      fun _ => by norm_num, by simp, ?_, ?_⟩
    · intro _ f
      exact False.elim (hi₀.false (f i₀ x₀))
    · intro _ a
      exact False.elim (hi₀.false (a i₀))

private lemma circleRule_not_isCausallySeparableThree :
    ¬ IsCausallySeparableThree
      (detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) circleRule) := by
  rintro ⟨w, Q, hw, hwsum, hQ, hrep⟩
  have hw0 : ∀ k : Fin 3, w k = 0 := by
    intro k
    obtain ⟨p, R, hp, hpsum, hR, hQrep⟩ := hQ k
    have hk0 : otherParties k 0 ≠ k := by fin_cases k <;> decide
    have hk1 : otherParties k 1 ≠ k := by fin_cases k <;> decide
    have h01 : otherParties k 1 ≠ otherParties k 0 := by fin_cases k <;> decide
    let join3 : Bool → (Fin 2 → Bool) → (Fin 3 → Bool) := fun xk y i =>
      if i = k then xk
      else if i = otherParties k 0 then y 0
      else y 1
    have hjk : ∀ xk y, join3 xk y k = xk := fun xk y => by simp [join3]
    have hjo : ∀ xk y, (fun j : Fin 2 => join3 xk y (otherParties k j)) = y := by
      intro xk y
      funext j
      fin_cases j
      · simp [join3, hk0]
      · simp [join3, hk1, h01]
    have hbound : ∀ (xk : Bool) (a : Fin 3 → Bool),
        circleRule k a ≠ xk → w k * p xk = 0 := by
      intro xk a hne
      have hsumQ : ∑ y : Fin 2 → Bool, Q k (join3 xk y) a = p xk := by
        have hrew : ∀ y : Fin 2 → Bool,
            Q k (join3 xk y) a = p xk * R xk (a k) y (fun j => a (otherParties k j)) := by
          intro y
          rw [hQrep, hjk, hjo]
        simp_rw [hrew, ← Finset.mul_sum]
        have hR1 := ((isStochasticProcess_iff_det (R xk (a k))).mp (hR xk (a k))).2
          (fun j _ => a (otherParties k j))
        rw [hR1, mul_one]
      have hle : w k * p xk ≤ ∑ y : Fin 2 → Bool, detProcess circleRule (join3 xk y) a := by
        rw [← hsumQ, Finset.mul_sum]
        refine Finset.sum_le_sum fun y _ => ?_
        rw [hrep]
        refine Finset.single_le_sum (f := fun j : Fin 3 => w j * Q j (join3 xk y) a)
          (fun j _ => ?_) (Finset.mem_univ k)
        obtain ⟨pj, Rj, hpj, _, hRj, hQjrep⟩ := hQ j
        rw [hQjrep]
        exact mul_nonneg (hw j) (mul_nonneg (hpj _) ((hRj _ _).1 _ _))
      have hzero : ∑ y : Fin 2 → Bool, detProcess circleRule (join3 xk y) a = 0 := by
        refine Finset.sum_eq_zero fun y _ => ?_
        unfold detProcess
        have hneq : join3 xk y ≠ fun j => circleRule j a := by
          intro heq
          have hkEq := congrFun heq k
          rw [hjk] at hkEq
          exact hne hkEq.symm
        simp [hneq]
      have hnn : 0 ≤ w k * p xk := mul_nonneg (hw k) (hp xk)
      linarith
    have hpt : w k * p true = 0 := hbound true (fun _ => false) (by fin_cases k <;> decide)
    have hpf : w k * p false = 0 :=
      hbound false (fun i => decide (i = k + 2)) (by fin_cases k <;> decide)
    have hpf_add : p false + p true = 1 := by
      simpa [Fintype.sum_bool, add_comm] using hpsum
    calc
      w k = w k * 1 := (mul_one _).symm
      _ = w k * (p false + p true) := by rw [hpf_add]
      _ = w k * p false + w k * p true := mul_add _ _ _
      _ = 0 := by rw [hpf, hpt, add_zero]
  have h0 : ∑ k : Fin 3, w k = 0 := Finset.sum_eq_zero fun k _ => hw0 k
  linarith

private lemma mobiusThree_bool_count (f00 f01 f10 f11 f20 f21 : Bool) :
    let step : Bool → Bool → Bool → Bool → ℕ := fun b0 b1 b2 r =>
      let a0 := if b0 then f01 else f00
      let a1 := if b1 then f11 else f10
      let a2 := if b2 then f21 else f20
      let x0 := if a2 then a1 else r
      let x1 := if a0 && !a2 then false else r
      let x2 := if !a0 && a1 then true else if a0 && a1 && !a2 then !r else r
      if b0 == x0 && b1 == x1 && b2 == x2 then 1 else 0
    (step false false false false + step false false false true) +
    (step false false true false + step false false true true) +
    (step false true false false + step false true false true) +
    (step false true true false + step false true true true) +
    (step true false false false + step true false false true) +
    (step true false true false + step true false true true) +
    (step true true false false + step true true false true) +
    (step true true true false + step true true true true) = 2 := by
  revert f00 f01 f10 f11 f20 f21
  decide

private lemma sum_pi_fin3_bool (F : (Fin 3 → Bool) → ℝ) :
    ∑ x : Fin 3 → Bool, F x =
      F ![false, false, false] + F ![false, false, true] +
      F ![false, true, false] + F ![false, true, true] +
      F ![true, false, false] + F ![true, false, true] +
      F ![true, true, false] + F ![true, true, true] := by
  let e : (Fin 3 → Bool) ≃ Bool × Bool × Bool :=
    { toFun := fun x => (x 0, x 1, x 2)
      invFun := fun p => ![p.1, p.2.1, p.2.2]
      left_inv := fun x => by
        funext i
        fin_cases i <;> rfl
      right_inv := fun p => by
        rcases p with ⟨b0, b1, b2⟩
        rfl }
  rw [Fintype.sum_equiv e F (fun p => F ![p.1, p.2.1, p.2.2])
    (fun x => by congr 1; exact (e.left_inv x).symm)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  ring

private lemma mobiusThreeProcess_isStochastic :
    IsStochasticProcess mobiusThreeProcess := by
  rw [isStochasticProcess_iff_det]
  refine ⟨fun x a => ?_, fun f => ?_⟩
  · unfold mobiusThreeProcess
    split_ifs <;> norm_num
  · rw [sum_pi_fin3_bool]
    let f00 := f 0 false
    let f01 := f 0 true
    let f10 := f 1 false
    let f11 := f 1 true
    let f20 := f 2 false
    let f21 := f 2 true
    let step : Bool → Bool → Bool → Bool → ℕ := fun b0 b1 b2 r =>
      let a0 := if b0 then f01 else f00
      let a1 := if b1 then f11 else f10
      let a2 := if b2 then f21 else f20
      let x0 := if a2 then a1 else r
      let x1 := if a0 && !a2 then false else r
      let x2 := if !a0 && a1 then true else if a0 && a1 && !a2 then !r else r
      if b0 == x0 && b1 == x1 && b2 == x2 then 1 else 0
    have hpt : ∀ b0 b1 b2 : Bool,
        mobiusThreeProcess ![b0, b1, b2] (fun i => f i (![b0, b1, b2] i)) =
          ((step b0 b1 b2 false + step b0 b1 b2 true : ℕ) : ℝ) * (1 / 2 : ℝ) := by
      intro b0 b1 b2
      have hterm : ∀ r : Bool,
          (letI := Classical.decEq (Fin 3 → Bool)
           if (![b0, b1, b2] : Fin 3 → Bool) =
              mobiusThreeBranch (fun i => f i (![b0, b1, b2] i)) r
           then (1 / 2 : ℝ) else 0) = ((step b0 b1 b2 r : ℕ) : ℝ) * (1 / 2 : ℝ) := by
        intro r
        have hiff :
            ((![b0, b1, b2] : Fin 3 → Bool) =
              mobiusThreeBranch (fun i => f i (![b0, b1, b2] i)) r) ↔
              (b0 == (if (if b2 then f21 else f20) then (if b1 then f11 else f10) else r) &&
               b1 == (if (if b0 then f01 else f00) && !(if b2 then f21 else f20) then false else r) &&
               b2 == (if !(if b0 then f01 else f00) && (if b1 then f11 else f10) then true
                 else if (if b0 then f01 else f00) && (if b1 then f11 else f10) &&
                   !(if b2 then f21 else f20) then !r else r)) = true := by
          have ha0 : f 0 b0 = if b0 then f01 else f00 := by cases b0 <;> rfl
          have ha1 : f 1 b1 = if b1 then f11 else f10 := by cases b1 <;> rfl
          have ha2 : f 2 b2 = if b2 then f21 else f20 := by cases b2 <;> rfl
          constructor
          · intro heq
            have h0 : b0 = if (if b2 then f21 else f20) then (if b1 then f11 else f10) else r := by
              have h := congrFun heq 0
              simpa only [mobiusThreeBranch, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha0, ha1, ha2] using h
            have h1 : b1 = if (if b0 then f01 else f00) && !(if b2 then f21 else f20)
                then false else r := by
              have h := congrFun heq 1
              simpa only [mobiusThreeBranch, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha0, ha1, ha2] using h
            have h2 : b2 = if !(if b0 then f01 else f00) && (if b1 then f11 else f10) then true
                else if (if b0 then f01 else f00) && (if b1 then f11 else f10) &&
                  !(if b2 then f21 else f20) then !r else r := by
              have h := congrFun heq 2
              simpa only [mobiusThreeBranch, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha0, ha1, ha2] using h
            exact Bool.and_eq_true_iff.mpr
              ⟨Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr h0, beq_iff_eq.mpr h1⟩,
                beq_iff_eq.mpr h2⟩
          · intro hbool
            rcases Bool.and_eq_true_iff.mp hbool with ⟨h01, h2⟩
            rcases Bool.and_eq_true_iff.mp h01 with ⟨h0, h1⟩
            rw [beq_iff_eq] at h0 h1 h2
            funext i
            fin_cases i
            · change b0 = mobiusThreeBranch (fun j => f j (![b0, b1, b2] j)) r 0
              simpa only [mobiusThreeBranch, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha0, ha1, ha2] using h0
            · change b1 = mobiusThreeBranch (fun j => f j (![b0, b1, b2] j)) r 1
              simpa only [mobiusThreeBranch, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha0, ha1, ha2] using h1
            · change b2 = mobiusThreeBranch (fun j => f j (![b0, b1, b2] j)) r 2
              simpa only [mobiusThreeBranch, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ha0, ha1, ha2] using h2
        dsimp only [step]
        have hhalf : ∀ {P Q : Prop} {dP : Decidable P} {dQ : Decidable Q}, (P ↔ Q) →
            (@ite ℝ P dP (1 / 2 : ℝ) 0) = ((@ite ℕ Q dQ 1 0 : ℕ) : ℝ) * (1 / 2 : ℝ) := by
          intro P Q dP dQ hpq
          by_cases hp : P
          · have hq := hpq.mp hp
            simp [hp, hq]
          · have hq := mt hpq.mpr hp
            simp [hp, hq]
        exact hhalf hiff
      unfold mobiusThreeProcess
      rw [hterm false, hterm true]
      push_cast
      ring
    simp_rw [hpt]
    have hcnt := mobiusThree_bool_count f00 f01 f10 f11 f20 f21
    have hcntR :
        (((step false false false false + step false false false true) +
          (step false false true false + step false false true true) +
          (step false true false false + step false true false true) +
          (step false true true false + step false true true true) +
          (step true false false false + step true false false true) +
          (step true false true false + step true false true true) +
          (step true true false false + step true true false true) +
          (step true true true false + step true true true true) : ℕ) : ℝ) = (2 : ℝ) := by
      exact_mod_cast hcnt
    push_cast at hcntR ⊢
    linarith

private lemma mobiusThreeProcess_not_isDeterministicMixture :
    ¬ IsDeterministicMixture mobiusThreeProcess := by
  rintro ⟨m, w, ω, hw, hwsum, hcon, hrep⟩
  have hexPos : ∃ k : Fin m, 0 < w k := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : Fin m, w k = 0 :=
      Finset.sum_eq_zero fun k _ => le_antisymm (hall k) (hw k)
    linarith
  obtain ⟨k, hwk⟩ := hexPos
  let η := ω k
  have hamo : AtMostOneOutcome η := (hcon k).atMostOneOutcome
  have hsupp : ∀ a : Fin 3 → Bool,
      ∃ r : Bool, (fun j => η j a) = mobiusThreeBranch a r := by
    intro a
    let x : Fin 3 → Bool := fun j => η j a
    have hpos : 0 < mobiusThreeProcess x a := by
      rw [hrep x a]
      have hdet1 : detProcess η x a = 1 := by
        unfold detProcess
        simp [x]
      have hle : w k * detProcess η x a ≤ ∑ j : Fin m, w j * detProcess (ω j) x a :=
        Finset.single_le_sum (fun j _ => mul_nonneg (hw j) (detProcess_nonneg (ω j) x a))
          (Finset.mem_univ k)
      rw [hdet1, mul_one] at hle
      linarith
    by_contra hnone
    push Not at hnone
    have hf := hnone false
    have ht := hnone true
    have hzero : mobiusThreeProcess x a = 0 := by
      unfold mobiusThreeProcess
      simp [x, hf, ht]
    linarith
  let a₁ : Fin 3 → Bool := ![false, false, false]
  let a₂ : Fin 3 → Bool := ![false, false, true]
  let a₃ : Fin 3 → Bool := ![false, true, false]
  let a₄ : Fin 3 → Bool := ![true, true, false]
  let a₅ : Fin 3 → Bool := ![true, true, true]
  obtain ⟨r₁, hr₁⟩ := hsupp a₁
  obtain ⟨r₂, hr₂⟩ := hsupp a₂
  obtain ⟨r₃, hr₃⟩ := hsupp a₃
  obtain ⟨r₄, hr₄⟩ := hsupp a₄
  obtain ⟨r₅, hr₅⟩ := hsupp a₅
  have h12 : r₁ = r₂ := by
    obtain ⟨i, hi, hω⟩ := (atMostOneOutcome_iff η).mp hamo a₁ a₂ (by decide)
    fin_cases i
    · exact absurd rfl hi
    · exact absurd rfl hi
    · have h1 := congrFun hr₁ 2
      have h2 := congrFun hr₂ 2
      simpa [mobiusThreeBranch, a₁, a₂] using h1.symm.trans (hω.trans h2)
  have h13 : r₁ = r₃ := by
    obtain ⟨i, hi, hω⟩ := (atMostOneOutcome_iff η).mp hamo a₁ a₃ (by decide)
    fin_cases i
    · exact absurd rfl hi
    · have h1 := congrFun hr₁ 1
      have h3 := congrFun hr₃ 1
      simpa [mobiusThreeBranch, a₁, a₃] using h1.symm.trans (hω.trans h3)
    · exact absurd rfl hi
  have h34 : r₃ = r₄ := by
    obtain ⟨i, hi, hω⟩ := (atMostOneOutcome_iff η).mp hamo a₃ a₄ (by decide)
    fin_cases i
    · have h3 := congrFun hr₃ 0
      have h4 := congrFun hr₄ 0
      simpa [mobiusThreeBranch, a₃, a₄] using h3.symm.trans (hω.trans h4)
    · exact absurd rfl hi
    · exact absurd rfl hi
  have h45 : (!r₄) = r₅ := by
    obtain ⟨i, hi, hω⟩ := (atMostOneOutcome_iff η).mp hamo a₄ a₅ (by decide)
    fin_cases i
    · exact absurd rfl hi
    · exact absurd rfl hi
    · have h4 : η 2 a₄ = !r₄ := by simpa [mobiusThreeBranch, a₄] using congrFun hr₄ 2
      have h5 : η 2 a₅ = r₅ := by simpa [mobiusThreeBranch, a₅] using congrFun hr₅ 2
      exact h4.symm.trans (hω.trans h5)
  have h25 : r₂ = r₅ := by
    obtain ⟨i, hi, hω⟩ := (atMostOneOutcome_iff η).mp hamo a₂ a₅ (by decide)
    fin_cases i
    · have h2 := congrFun hr₂ 0
      have h5 := congrFun hr₅ 0
      have hcontra := h2.symm.trans (hω.trans h5)
      simp [mobiusThreeBranch, a₂, a₅] at hcontra
    · have h2 := congrFun hr₂ 1
      have h5 := congrFun hr₅ 1
      simpa [mobiusThreeBranch, a₂, a₅] using h2.symm.trans (hω.trans h5)
    · exact absurd rfl hi
  have heq : (!r₄) = r₄ := h45.trans (h25.symm.trans (h12.symm.trans (h13.trans h34)))
  cases r₄ <;> simp at heq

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
  refine ⟨fun P hP => isCausallySeparableThree_isDeterministicMixture hP,
    fun P hP => isDeterministicMixture_isStochasticProcess hP,
    ⟨⟨1, fun _ => 1, fun _ => circleRule, fun _ => by norm_num, by simp,
      fun _ => circleRule_consistent, fun x a => by simp⟩,
      circleRule_not_isCausallySeparableThree⟩,
    ⟨mobiusThreeProcess_isStochastic, mobiusThreeProcess_not_isDeterministicMixture,
      fun h => mobiusThreeProcess_not_isDeterministicMixture
        (isCausallySeparableThree_isDeterministicMixture h)⟩⟩

private lemma detCopy01_isOneWay01 :
    IsOneWay01 (detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) detCopy01) := by
  refine ⟨fun x₀ => if x₀ = false then 1 else 0,
    fun _ a₀ x₁ => if x₁ = a₀ then 1 else 0,
    fun x₀ => by dsimp only; split_ifs <;> norm_num,
    by simp,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    fun _ a₀ => by cases a₀ <;> simp,
    fun x a => ?_⟩
  unfold detProcess
  have hiff : (x = fun j => detCopy01 j a) ↔ x 0 = false ∧ x 1 = a 0 := by
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨h0, h1⟩
      funext j
      fin_cases j
      · exact h0
      · exact h1
  exact ite_one_zero_and_mul hiff

private lemma detCopy10_isOneWay10 :
    IsOneWay10 (detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) detCopy10) := by
  refine ⟨fun x₁ => if x₁ = false then 1 else 0,
    fun _ a₁ x₀ => if x₀ = a₁ then 1 else 0,
    fun x₁ => by dsimp only; split_ifs <;> norm_num,
    by simp,
    fun _ _ _ => by dsimp only; split_ifs <;> norm_num,
    fun _ a₁ => by cases a₁ <;> simp,
    fun x a => ?_⟩
  unfold detProcess
  have hiff : (x = fun j => detCopy10 j a) ↔ x 1 = false ∧ x 0 = a 1 := by
    constructor
    · intro h
      exact ⟨congrFun h 1, congrFun h 0⟩
    · rintro ⟨h1, h0⟩
      funext j
      fin_cases j
      · exact h0
      · exact h1
  exact ite_one_zero_and_mul hiff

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
  have hsep2 : IsCausallySeparableTwo twoPartyMixedProcess :=
    ⟨1 / 2, detProcess detCopy01, detProcess detCopy10, by norm_num, by norm_num,
      detCopy01_isOneWay01, detCopy10_isOneWay10, fun x a => by
        unfold twoPartyMixedProcess
        ring⟩
  have hst2 : IsStochasticProcess twoPartyMixedProcess :=
    (two_party_stochastic_process_classification twoPartyMixedProcess).2.1.mpr hsep2
  have hnot01 : ¬ IsOneWay01 twoPartyMixedProcess := by
    intro h01
    have hind := ((two_party_stochastic_process_classification twoPartyMixedProcess).2.2.2.1.mp h01).2
    have heq := hind ![true, false] ![false, true] ![false, false] rfl
    have h1 : twoPartyMixedProcess ![true, false] ![false, true] = 1 / 2 := by
      unfold twoPartyMixedProcess detProcess
      have hc1 : (![true, false] : Fin 2 → Bool) ≠ fun j => detCopy01 j ![false, true] := by
        intro h; have := congrFun h 0; simp [detCopy01] at this
      have hc2 : (![true, false] : Fin 2 → Bool) = fun j => detCopy10 j ![false, true] := by
        funext j; fin_cases j <;> rfl
      simp only [hc1, ↓reduceIte]
      simp only [hc2, ↓reduceIte]
      norm_num
    have h2 : twoPartyMixedProcess ![true, false] ![false, false] = 0 := by
      unfold twoPartyMixedProcess detProcess
      have hc1 : (![true, false] : Fin 2 → Bool) ≠ fun j => detCopy01 j ![false, false] := by
        intro h; have := congrFun h 0; simp [detCopy01] at this
      have hc2 : (![true, false] : Fin 2 → Bool) ≠ fun j => detCopy10 j ![false, false] := by
        intro h; have := congrFun h 0; simp [detCopy10] at this
      simp only [hc1, hc2, ↓reduceIte]
      norm_num
    linarith
  have hnot10 : ¬ IsOneWay10 twoPartyMixedProcess := by
    intro h10
    have hind := ((two_party_stochastic_process_classification twoPartyMixedProcess).2.2.2.2.mp h10).2
    have heq := hind ![false, true] ![true, false] ![false, false] rfl
    have h1 : twoPartyMixedProcess ![false, true] ![true, false] = 1 / 2 := by
      unfold twoPartyMixedProcess detProcess
      have hc1 : (![false, true] : Fin 2 → Bool) = fun j => detCopy01 j ![true, false] := by
        funext j; fin_cases j <;> rfl
      have hc2 : (![false, true] : Fin 2 → Bool) ≠ fun j => detCopy10 j ![true, false] := by
        intro h; have := congrFun h 1; simp [detCopy10] at this
      simp only [hc2, ↓reduceIte]
      simp only [hc1, ↓reduceIte]
      norm_num
    have h2 : twoPartyMixedProcess ![false, true] ![false, false] = 0 := by
      unfold twoPartyMixedProcess detProcess
      have hc1 : (![false, true] : Fin 2 → Bool) ≠ fun j => detCopy01 j ![false, false] := by
        intro h; have := congrFun h 1; simp [detCopy01] at this
      have hc2 : (![false, true] : Fin 2 → Bool) ≠ fun j => detCopy10 j ![false, false] := by
        intro h; have := congrFun h 1; simp [detCopy10] at this
      simp only [hc1, hc2, ↓reduceIte]
      norm_num
    linarith
  have hnotloop : ¬ IsStochasticProcess twoPartyLoopProcess := by
    intro hst
    have hdet := ((isStochasticProcess_iff_det twoPartyLoopProcess).mp hst).2
    let f : Fin 2 → Bool → Bool := fun i b => match i with | 0 => b | 1 => !b
    have h1 := hdet f
    have h0 : ∑ x : Fin 2 → Bool, twoPartyLoopProcess x (fun i => f i (x i)) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      unfold twoPartyLoopProcess detProcess
      have hne : x ≠ fun j => twoPartyLoop j (fun i => f i (x i)) := by
        intro heq
        have hx0 := congrFun heq 0
        have hx1 := congrFun heq 1
        simp only [twoPartyLoop, f] at hx0 hx1
        rw [hx1] at hx0
        cases h : x 0 <;> simp [h] at hx0
      simp only [hne, ↓reduceIte]
    linarith
  have hconst_first : ∀ k : Fin 3,
      IsFirstPartyCausalThree k
        (detProcess (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) (fun _ _ => false)) := by
    intro k
    have hcon2 : Consistent (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) (fun _ _ => false) := by
      intro f
      refine ⟨fun i => f i false, fun i => rfl, fun b hb => funext fun i => hb i⟩
    refine ⟨fun xk => if xk = false then 1 else 0,
      fun _ _ y b => detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool)
        (fun _ _ => false) y b,
      fun xk => by dsimp only; split_ifs <;> norm_num,
      by simp,
      fun _ _ => detProcess_isStochasticProcess hcon2,
      fun x a => ?_⟩
    unfold detProcess
    have hiff : (x = fun _ => false) ↔
        x k = false ∧ (fun j : Fin 2 => x (otherParties k j)) = fun _ => false :=
      pi_fin3_eq_iff k x (fun _ => false)
    exact ite_one_zero_and_mul hiff
  have hdyn_sep : IsCausallySeparableThree dynamicalSwitchThreeProcess := by
    have hst01 : IsStochasticProcess
        (detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) detCopy01) :=
      isDeterministicMixture_isStochasticProcess (isOneWay01_isDeterministicMixture detCopy01_isOneWay01)
    have hst10 : IsStochasticProcess
        (detProcess (X := fun _ : Fin 2 => Bool) (A := fun _ => Bool) detCopy10) :=
      isDeterministicMixture_isStochasticProcess (isOneWay10_isDeterministicMixture detCopy10_isOneWay10)
    have hdyn0 : IsFirstPartyCausalThree 0 dynamicalSwitchThreeProcess := by
      refine ⟨fun x₀ => if x₀ = false then 1 else 0,
        fun _ a₀ y b => if a₀ then detProcess detCopy01 y b else detProcess detCopy10 y b,
        fun x₀ => by dsimp only; split_ifs <;> norm_num,
        by simp,
        fun _ a₀ => by cases a₀ <;> simpa using ‹_›,
        fun x a => ?_⟩
      unfold dynamicalSwitchThreeProcess detProcess
      have hiff : (x = fun j => dynamicalSwitchThree j a) ↔
          x 0 = false ∧
            (fun j : Fin 2 => x (otherParties 0 j)) =
              fun j : Fin 2 =>
                if a 0 then detCopy01 j (fun l => a (otherParties 0 l))
                else detCopy10 j (fun l => a (otherParties 0 l)) := by
        rw [pi_fin3_eq_iff 0]
        constructor
        · rintro ⟨h0, hr⟩
          refine ⟨h0, funext fun j => ?_⟩
          have hj := congrFun hr j
          fin_cases j <;> cases ha : a 0 <;>
            simpa [otherParties, dynamicalSwitchThree, detCopy01, detCopy10, ha] using hj
        · rintro ⟨h0, hr⟩
          refine ⟨h0, funext fun j => ?_⟩
          have hj := congrFun hr j
          fin_cases j <;> cases ha : a 0 <;>
            simpa [otherParties, dynamicalSwitchThree, detCopy01, detCopy10, ha] using hj
      cases ha : a 0
      · simp only [Bool.false_eq_true, ↓reduceIte]
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at hiff
        exact ite_one_zero_and_mul hiff
      · simp only [↓reduceIte]
        simp only [ha, ↓reduceIte] at hiff
        exact ite_one_zero_and_mul hiff
    refine ⟨![1, 0, 0],
      fun k => match k with
        | 0 => dynamicalSwitchThreeProcess
        | 1 => detProcess (fun _ _ => false)
        | 2 => detProcess (fun _ _ => false),
      fun k => by fin_cases k <;> norm_num,
      by simp [Fin.sum_univ_three],
      fun k => by
        fin_cases k
        · exact hdyn0
        · exact hconst_first 1
        · exact hconst_first 2,
      fun x a => by simp [Fin.sum_univ_three]⟩
  have hinf12 :
      Influences (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) dynamicalSwitchThree 1 2 :=
    ⟨![true, false, false], true, by decide⟩
  have hinf21 :
      Influences (X := fun _ : Fin 3 => Bool) (A := fun _ => Bool) dynamicalSwitchThree 2 1 :=
    ⟨![false, false, false], true, by decide⟩
  have hcirc := three_party_stochastic_process_strict_hierarchy.2.2.1
  have hmob := three_party_stochastic_process_strict_hierarchy.2.2.2
  exact ⟨⟨hst2, hsep2, hnot01, hnot10⟩, hnotloop, ⟨hdyn_sep, hinf12, hinf21⟩,
    ⟨isDeterministicMixture_isStochasticProcess hcirc.1, hcirc.2⟩, ⟨hmob.1, hmob.2.1⟩⟩

end PhysProof.Pregeometry.RandomCausalOrderProcesses

assert_no_sorry
  PhysProof.Pregeometry.RandomCausalOrderProcesses.two_party_stochastic_process_classification
assert_no_sorry
  PhysProof.Pregeometry.RandomCausalOrderProcesses.three_party_stochastic_process_strict_hierarchy
assert_no_sorry
  PhysProof.Pregeometry.RandomCausalOrderProcesses.stochastic_causal_order_controls

assert_pure_kernel
  PhysProof.Pregeometry.RandomCausalOrderProcesses.two_party_stochastic_process_classification
assert_pure_kernel
  PhysProof.Pregeometry.RandomCausalOrderProcesses.three_party_stochastic_process_strict_hierarchy
assert_pure_kernel
  PhysProof.Pregeometry.RandomCausalOrderProcesses.stochastic_causal_order_controls

assert_statement_coupled
  PhysProof.Pregeometry.RandomCausalOrderProcesses.two_party_stochastic_process_classification
  [PhysProof.Pregeometry.RandomCausalOrderProcesses.IsStochasticProcess,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsCausallySeparableTwo,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsDeterministicMixture,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsOneWay01,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsOneWay10]
assert_statement_coupled
  PhysProof.Pregeometry.RandomCausalOrderProcesses.three_party_stochastic_process_strict_hierarchy
  [PhysProof.Pregeometry.RandomCausalOrderProcesses.IsCausallySeparableThree,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsDeterministicMixture,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsStochasticProcess,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.detProcess,
   PhysProof.Pregeometry.CausalOrderFromBits.circleRule,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.mobiusThreeProcess]
assert_statement_coupled
  PhysProof.Pregeometry.RandomCausalOrderProcesses.stochastic_causal_order_controls
  [PhysProof.Pregeometry.RandomCausalOrderProcesses.IsStochasticProcess,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsCausallySeparableTwo,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsOneWay01,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsOneWay10,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.twoPartyMixedProcess,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.twoPartyLoopProcess,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsCausallySeparableThree,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.dynamicalSwitchThreeProcess,
   PhysProof.Pregeometry.CausalOrderFromBits.Influences,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.dynamicalSwitchThree,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.detProcess,
   PhysProof.Pregeometry.CausalOrderFromBits.circleRule,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.mobiusThreeProcess,
   PhysProof.Pregeometry.RandomCausalOrderProcesses.IsDeterministicMixture]
