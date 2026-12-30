import PhysProof.Foundations.Pregeometry.TwoLayerSuppression
import PhysProof.Foundations.Metatheory.StatementCoupling
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Two-Layer Oscillating Sum — Exact sum `∑ C(n,k)((1+z)^(n-k)-1)^k` and `≤ 3^n` bound vs `≥ 2^⌊n²/4⌋` count for `cos θ ≤ -1/2` (2D/4D BD). Labelled height-≤2 orders only (`÷n!` is not unlabelled); sum need not vanish. -/

noncomputable section
open Finset Filter Topology
open scoped BigOperators

namespace PhysProof.Pregeometry.TwoLayerOscillatingSum

open PhysProof.Pregeometry

open Classical in
def twoLayerOrders (n : ℕ) : Finset (PartialOrder (Fin n)) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  (Set.toFinite {P : PartialOrder (Fin n) | ¬ ThreeLayer.HasThreeChain P}).toFinset

open Classical in
def strictRelCount {n : ℕ} (P : PartialOrder (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => P.lt p.1 p.2).card

def phaseWeight (θ : ℝ) : ℂ :=
  Complex.exp (-(Complex.I * (θ : ℂ)))

def twoLayerWeightSum (n : ℕ) (z : ℂ) : ℂ :=
  ∑ P ∈ twoLayerOrders n, z ^ strictRelCount P

def twoLayerClosedForm (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) * ((1 + z) ^ (n - k) - 1) ^ k

def twoLayerCountClosedForm (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.choose n k * (2 ^ (n - k) - 1) ^ k

def twoLayerOscillatingAvg (n : ℕ) (z : ℂ) : ℝ :=
  ‖twoLayerWeightSum n z‖ / (ThreeLayer.twoLayerCount n : ℝ)

open Classical in
def finCausalSet {n : ℕ} (P : PartialOrder (Fin n)) : CausalSet (Fin n) :=
  { toPartialOrder := P
    toLocallyFiniteOrder :=
      @LocallyFiniteOrder.ofIcc (Fin n) P inferInstance
        (fun x y => Finset.univ.filter fun z => P.le x z ∧ P.le z y)
        (fun x y z => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    countable := Finite.to_countable }

def bdActionOfOrder {n : ℕ} (P : PartialOrder (Fin n)) (d maxK : ℕ) : ℝ :=
  @benincasaDowkerAction (Fin n) (finCausalSet P) inferInstance inferInstance
    (fun x y => Classical.propDecidable (P.le x y)) d maxK

def twoLayerOscillatingBDSum (n d maxK : ℕ) (γ : ℝ) : ℂ :=
  ∑ P ∈ twoLayerOrders n,
    Complex.exp (Complex.I * (γ : ℂ) * (bdActionOfOrder P d maxK : ℂ))

def twoLayerOscillatingBDAvg (n d maxK : ℕ) (γ : ℝ) : ℝ :=
  ‖twoLayerOscillatingBDSum n d maxK γ‖ / (ThreeLayer.twoLayerCount n : ℝ)

def IsOrderIso {n : ℕ} (P Q : PartialOrder (Fin n)) : Prop :=
  ∃ σ : Equiv.Perm (Fin n), ∀ x y : Fin n, P.lt x y ↔ Q.lt (σ x) (σ y)

def twoLayerSetoid (n : ℕ) :
    Setoid {P : PartialOrder (Fin n) // ¬ ThreeLayer.HasThreeChain P} where
  r P Q := IsOrderIso P.1 Q.1
  iseqv :=
    { refl := fun _ => ⟨Equiv.refl _, fun _ _ => Iff.rfl⟩
      symm := fun ⟨σ, hσ⟩ => ⟨σ.symm, fun x y => by
        have h := (hσ (σ.symm x) (σ.symm y)).symm
        rw [σ.apply_symm_apply, σ.apply_symm_apply] at h
        exact h⟩
      trans := fun ⟨σ, hσ⟩ ⟨τ, hτ⟩ => ⟨σ.trans τ, fun x y =>
        (hσ x y).trans (hτ (σ x) (σ y))⟩ }

abbrev TwoLayerIsoClass (n : ℕ) : Type :=
  Quotient (twoLayerSetoid n)

private theorem strictRelCount_eq_of_isOrderIso {n : ℕ} {P Q : PartialOrder (Fin n)}
    (h : IsOrderIso P Q) : strictRelCount P = strictRelCount Q := by
  classical
  obtain ⟨σ, hσ⟩ := h
  unfold strictRelCount
  refine Finset.card_bij (fun p _ => (σ p.1, σ p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (hσ p.1 p.2).mp hp
  · intro p₁ _ p₂ _ heq
    exact Prod.ext (σ.injective (congrArg Prod.fst heq))
      (σ.injective (congrArg Prod.snd heq))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(σ.symm q.1, σ.symm q.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hq' : Q.lt (σ (σ.symm q.1)) (σ (σ.symm q.2)) := by
        rw [σ.apply_symm_apply, σ.apply_symm_apply]
        exact hq
      exact (hσ (σ.symm q.1) (σ.symm q.2)).mpr hq'
    · exact Prod.ext (σ.apply_symm_apply q.1) (σ.apply_symm_apply q.2)

def isoClassStrictRelCount {n : ℕ} : TwoLayerIsoClass n → ℕ :=
  Quotient.lift (fun P => strictRelCount P.1) (fun _ _ h => strictRelCount_eq_of_isOrderIso h)

def twoLayerIsoClassFintype (n : ℕ) : Fintype (TwoLayerIsoClass n) :=
  haveI : Finite (PartialOrder (Fin n)) := ThreeLayer.finite_partialOrder
  @Fintype.ofFinite (TwoLayerIsoClass n)
    (Finite.of_surjective (Quotient.mk (twoLayerSetoid n)) (fun c => Quotient.exists_rep c))

def unlabelledTwoLayerWeightSum (n : ℕ) (z : ℂ) : ℂ :=
  letI : Fintype (TwoLayerIsoClass n) := twoLayerIsoClassFintype n
  ∑ c : TwoLayerIsoClass n, z ^ isoClassStrictRelCount c

def vPoset3 : PartialOrder (Fin 3) :=
  ThreeLayer.layeredOrder (∅ : Finset (Fin 3)) ({0} : Finset (Fin 3)) ({1, 2} : Finset (Fin 3))
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _) (by decide)
    (fun _ _ => False) (fun _ _ => True)

theorem mem_twoLayerOrders {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ twoLayerOrders n ↔ ¬ ThreeLayer.HasThreeChain P := by
  sorry

theorem mem_twoLayerOrders_iff_isTwoLayer {n : ℕ} {P : PartialOrder (Fin n)} :
    P ∈ twoLayerOrders n ↔ @TwoLayerSuppression.IsTwoLayer (Fin n) P := by
  sorry

theorem card_twoLayerOrders (n : ℕ) :
    (twoLayerOrders n).card = ThreeLayer.twoLayerCount n := by
  sorry

theorem twoLayerWeightSum_eq_closedForm (n : ℕ) (z : ℂ) :
    twoLayerWeightSum n z = twoLayerClosedForm n z := by
  sorry

theorem twoLayerWeightSum_phase_eq_closedForm (n : ℕ) (θ : ℝ) :
    twoLayerWeightSum n (phaseWeight θ) = twoLayerClosedForm n (phaseWeight θ) := by
  sorry

theorem twoLayerCount_eq_closedForm (n : ℕ) :
    ThreeLayer.twoLayerCount n = twoLayerCountClosedForm n := by
  sorry

theorem norm_one_add_phaseWeight_sq (θ : ℝ) :
    ‖1 + phaseWeight θ‖ ^ 2 = 2 + 2 * Real.cos θ := by
  sorry

theorem norm_one_add_phaseWeight_le_one_iff (θ : ℝ) :
    ‖1 + phaseWeight θ‖ ≤ 1 ↔ Real.cos θ ≤ -(1 / 2 : ℝ) := by
  sorry

theorem cos_le_neg_half_of_mem_Icc {θ : ℝ}
    (hlo : 2 * Real.pi / 3 ≤ θ) (hhi : θ ≤ 4 * Real.pi / 3) :
    Real.cos θ ≤ -(1 / 2 : ℝ) := by
  sorry

theorem norm_twoLayerWeightSum_le_three_pow_of_norm_le_one (n : ℕ) {z : ℂ}
    (hz : ‖1 + z‖ ≤ 1) :
    ‖twoLayerWeightSum n z‖ ≤ (3 : ℝ) ^ n := by
  sorry

theorem norm_twoLayerWeightSum_le_three_pow (n : ℕ) {θ : ℝ}
    (hθ : Real.cos θ ≤ -(1 / 2 : ℝ)) :
    ‖twoLayerWeightSum n (phaseWeight θ)‖ ≤ (3 : ℝ) ^ n := by
  sorry

theorem two_pow_quarter_sq_le_twoLayerCount (n : ℕ) :
    2 ^ (n ^ 2 / 4) ≤ ThreeLayer.twoLayerCount n := by
  sorry

theorem norm_twoLayerWeightSum_div_count_le (n : ℕ) {θ : ℝ}
    (hθ : Real.cos θ ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) ∧
    ‖twoLayerWeightSum n (phaseWeight θ)‖ / (ThreeLayer.twoLayerCount n : ℝ) ≤
      (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) := by
  sorry

theorem three_pow_div_two_pow_quarter_sq_le {n : ℕ} (hn : 16 ≤ n) :
    (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) ≤ ((1 : ℝ) / 2) ^ (n ^ 2 / 8) := by
  sorry

theorem norm_twoLayerWeightSum_div_count_tendsto_zero {θ : ℝ}
    (hθ : Real.cos θ ≤ -(1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => twoLayerOscillatingAvg n (phaseWeight θ)) atTop (𝓝 0) := by
  sorry

theorem twoLayerWeightSum_neg_one {n : ℕ} (hn : 1 ≤ n) :
    twoLayerWeightSum n (-1 : ℂ) = (-1 : ℂ) ^ (n + 1) := by
  sorry

theorem norm_twoLayerWeightSum_pi (n : ℕ) :
    ‖twoLayerWeightSum n (phaseWeight Real.pi)‖ = 1 := by
  sorry

theorem twoLayerWeightSum_pi_ne_zero (n : ℕ) :
    twoLayerWeightSum n (phaseWeight Real.pi) ≠ 0 := by
  sorry

theorem intervalCount_zero_finCausalSet {n : ℕ} {P : PartialOrder (Fin n)}
    (hP : ¬ ThreeLayer.HasThreeChain P) :
    @TwoLayerSuppression.intervalCount (Fin n) (finCausalSet P) inferInstance inferInstance
      (fun x y => Classical.propDecidable (P.le x y)) 0 = strictRelCount P := by
  sorry

theorem bdActionOfOrder_twoLayer_2d {n : ℕ} {P : PartialOrder (Fin n)}
    (hP : ¬ ThreeLayer.HasThreeChain P) (maxK : ℕ) :
    bdActionOfOrder P 2 maxK = (n : ℝ) - 2 * (strictRelCount P : ℝ) := by
  sorry

theorem bdActionOfOrder_twoLayer_4d {n : ℕ} {P : PartialOrder (Fin n)}
    (hP : ¬ ThreeLayer.HasThreeChain P) (maxK : ℕ) :
    bdActionOfOrder P 4 maxK =
      TwoLayerSuppression.bdCoeff4 * ((n : ℝ) - (strictRelCount P : ℝ)) := by
  sorry

theorem twoLayerOscillatingBDSum_2d (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 2 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        twoLayerWeightSum n (phaseWeight (2 * γ)) := by
  sorry

theorem twoLayerOscillatingBDSum_2d_closed_form (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 2 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (n : ℂ)) *
        twoLayerClosedForm n (phaseWeight (2 * γ)) := by
  sorry

theorem norm_twoLayerOscillatingBDSum_2d (n maxK : ℕ) (γ : ℝ) :
    ‖twoLayerOscillatingBDSum n 2 maxK γ‖ =
      ‖twoLayerWeightSum n (phaseWeight (2 * γ))‖ := by
  sorry

theorem norm_twoLayerOscillatingBDSum_2d_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (2 * γ) ≤ -(1 / 2 : ℝ)) :
    ‖twoLayerOscillatingBDSum n 2 maxK γ‖ ≤ (3 : ℝ) ^ n := by
  sorry

theorem norm_twoLayerOscillatingBDSum_2d_div_count_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (2 * γ) ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) ∧
    ‖twoLayerOscillatingBDSum n 2 maxK γ‖ / (ThreeLayer.twoLayerCount n : ℝ) ≤
      (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) := by
  sorry

theorem norm_twoLayerOscillatingBDSum_2d_div_count_tendsto_zero (maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (2 * γ) ≤ -(1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => twoLayerOscillatingBDAvg n 2 maxK γ) atTop (𝓝 0) := by
  sorry

theorem twoLayerOscillatingBDSum_4d (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 4 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ)) *
        twoLayerWeightSum n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4)) := by
  sorry

theorem twoLayerOscillatingBDSum_4d_closed_form (n maxK : ℕ) (γ : ℝ) :
    twoLayerOscillatingBDSum n 4 maxK γ =
      Complex.exp (Complex.I * (γ : ℂ) * (TwoLayerSuppression.bdCoeff4 : ℂ) * (n : ℂ)) *
        twoLayerClosedForm n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4)) := by
  sorry

theorem norm_twoLayerOscillatingBDSum_4d (n maxK : ℕ) (γ : ℝ) :
    ‖twoLayerOscillatingBDSum n 4 maxK γ‖ =
      ‖twoLayerWeightSum n (phaseWeight (γ * TwoLayerSuppression.bdCoeff4))‖ := by
  sorry

theorem norm_twoLayerOscillatingBDSum_4d_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (γ * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    ‖twoLayerOscillatingBDSum n 4 maxK γ‖ ≤ (3 : ℝ) ^ n := by
  sorry

theorem norm_twoLayerOscillatingBDSum_4d_div_count_le (n maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (γ * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    (0 : ℝ) < (ThreeLayer.twoLayerCount n : ℝ) ∧
    ‖twoLayerOscillatingBDSum n 4 maxK γ‖ / (ThreeLayer.twoLayerCount n : ℝ) ≤
      (3 : ℝ) ^ n / (2 : ℝ) ^ (n ^ 2 / 4) := by
  sorry

theorem norm_twoLayerOscillatingBDSum_4d_div_count_tendsto_zero (maxK : ℕ) {γ : ℝ}
    (hγ : Real.cos (γ * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => twoLayerOscillatingBDAvg n 4 maxK γ) atTop (𝓝 0) := by
  sorry

theorem unlabelledTwoLayerWeightSum_two (z : ℂ) :
    unlabelledTwoLayerWeightSum 2 z = 1 + z := by
  sorry

theorem labelled_div_factorial_ne_unlabelled_two (z : ℂ) :
    twoLayerWeightSum 2 z / (Nat.factorial 2 : ℂ) ≠ unlabelledTwoLayerWeightSum 2 z := by
  sorry

theorem unlabelledTwoLayerWeightSum_three (z : ℂ) :
    unlabelledTwoLayerWeightSum 3 z = 1 + z + 2 * z ^ 2 := by
  sorry

theorem labelled_div_factorial_ne_unlabelled_three_phase (θ : ℝ) :
    twoLayerWeightSum 3 (phaseWeight θ) / (Nat.factorial 3 : ℂ) ≠
      unlabelledTwoLayerWeightSum 3 (phaseWeight θ) := by
  sorry

theorem twoLayerWeightSum_zero (z : ℂ) :
    twoLayerWeightSum 0 z = 1 := by
  sorry

theorem twoLayerWeightSum_one (z : ℂ) :
    twoLayerWeightSum 1 z = 1 := by
  sorry

theorem twoLayerWeightSum_two (z : ℂ) :
    twoLayerWeightSum 2 z = 1 + 2 * z := by
  sorry

theorem twoLayerWeightSum_three (z : ℂ) :
    twoLayerWeightSum 3 z = 1 + 6 * z + 6 * z ^ 2 := by
  sorry

theorem twoLayerWeightSum_four (z : ℂ) :
    twoLayerWeightSum 4 z = 1 + 12 * z + 36 * z ^ 2 + 32 * z ^ 3 + 6 * z ^ 4 := by
  sorry

theorem twoLayerCount_small :
    ThreeLayer.twoLayerCount 0 = 1 ∧
    ThreeLayer.twoLayerCount 1 = 1 ∧
    ThreeLayer.twoLayerCount 2 = 3 ∧
    ThreeLayer.twoLayerCount 3 = 13 ∧
    ThreeLayer.twoLayerCount 4 = 87 := by
  sorry

theorem witness_vPoset3_bdAction :
    ¬ ThreeLayer.HasThreeChain vPoset3 ∧
    strictRelCount vPoset3 = 2 ∧
    bdActionOfOrder vPoset3 2 2 = -1 ∧
    bdActionOfOrder vPoset3 4 3 = TwoLayerSuppression.bdCoeff4 := by
  sorry

theorem witness_theta_two_pi_div_three_n3 :
    Real.cos (2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) ∧
    twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3)) = (-5 : ℂ) ∧
    twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3)) ≠ 0 ∧
    ‖twoLayerWeightSum 3 (phaseWeight (2 * Real.pi / 3))‖ ≤ (3 : ℝ) ^ 3 := by
  sorry

theorem witness_theta_two_pi_div_three_n4 :
    Real.cos (2 * Real.pi / 3) ≤ -(1 / 2 : ℝ) ∧
    ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ^ 2 = 279 ∧
    (16 : ℝ) < ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ∧
    ‖twoLayerWeightSum 4 (phaseWeight (2 * Real.pi / 3))‖ ≤ (3 : ℝ) ^ 4 := by
  sorry

theorem witness_theta_three_pi_div_four_n3 :
    2 * Real.pi / 3 ≤ 3 * Real.pi / 4 ∧
    3 * Real.pi / 4 ≤ 4 * Real.pi / 3 ∧
    Real.cos (3 * Real.pi / 4) < -(1 / 2 : ℝ) ∧
    ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ^ 2 = 73 - 42 * Real.sqrt 2 ∧
    (3 : ℝ) < ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ∧
    ‖twoLayerWeightSum 3 (phaseWeight (3 * Real.pi / 4))‖ ≤ (3 : ℝ) ^ 3 := by
  sorry

theorem witness_bd_2d_coupling :
    Real.cos (2 * (Real.pi / 3)) ≤ -(1 / 2 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 3 2 2 (Real.pi / 3)‖ = 5 ∧
    ‖twoLayerOscillatingBDSum 3 2 2 (Real.pi / 3)‖ ≤ (3 : ℝ) ^ 3 ∧
    (0 : ℝ) < (ThreeLayer.twoLayerCount 8 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 8 2 2 (Real.pi / 3)‖ / (ThreeLayer.twoLayerCount 8 : ℝ) < 1 / 9 := by
  sorry

theorem witness_bd_4d_coupling :
    Real.cos ((Real.pi * Real.sqrt 6 / 6) * TwoLayerSuppression.bdCoeff4) ≤ -(1 / 2 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 3 4 3 (Real.pi * Real.sqrt 6 / 6)‖ = 5 ∧
    ‖twoLayerOscillatingBDSum 3 4 3 (Real.pi * Real.sqrt 6 / 6)‖ ≤ (3 : ℝ) ^ 3 ∧
    (0 : ℝ) < (ThreeLayer.twoLayerCount 8 : ℝ) ∧
    ‖twoLayerOscillatingBDSum 8 4 3 (Real.pi * Real.sqrt 6 / 6)‖ /
      (ThreeLayer.twoLayerCount 8 : ℝ) < 1 / 9 := by
  sorry

theorem negative_control_theta_zero_exceeds_three_pow :
    -(1 / 2 : ℝ) < Real.cos 0 ∧
    (3 : ℝ) ^ 4 < ‖twoLayerWeightSum 4 (phaseWeight 0)‖ := by
  sorry

assert_pure_kernel twoLayerOrders
assert_pure_kernel strictRelCount
assert_pure_kernel phaseWeight
assert_pure_kernel twoLayerWeightSum
assert_pure_kernel twoLayerClosedForm
assert_pure_kernel twoLayerCountClosedForm
assert_pure_kernel twoLayerOscillatingAvg
assert_pure_kernel finCausalSet
assert_pure_kernel bdActionOfOrder
assert_pure_kernel twoLayerOscillatingBDSum
assert_pure_kernel twoLayerOscillatingBDAvg
assert_pure_kernel IsOrderIso
assert_pure_kernel twoLayerSetoid
assert_pure_kernel isoClassStrictRelCount
assert_pure_kernel twoLayerIsoClassFintype
assert_pure_kernel unlabelledTwoLayerWeightSum
assert_pure_kernel vPoset3

end PhysProof.Pregeometry.TwoLayerOscillatingSum
