import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Compression Progress (accounting lemmas) — BOOKKEEPING. Summed over a life, compression-progress reward (same history, old compressor minus new compressor) equals the online. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.CompressionProgress

open Finset

section Identities

variable {R : Type*} [AddCommGroup R]

def stepReward (C : ℕ → ℕ → R) (t : ℕ) : R := C t (t + 1) - C (t + 1) (t + 1)

def marginalCost (C : ℕ → ℕ → R) (t : ℕ) : R := C t (t + 1) - C t t

def totalProgress (C : ℕ → ℕ → R) (n : ℕ) : R := ∑ t ∈ range n, stepReward C t

theorem totalProgress_eq_marginalCost_add_endpoints (C : ℕ → ℕ → R) (n : ℕ) :
    totalProgress C n = ∑ t ∈ range n, marginalCost C t + C 0 0 - C n n := by
  have h := Finset.sum_range_sub (fun t => C t t) n
  have h2 : totalProgress C n
      = ∑ t ∈ range n, marginalCost C t - ∑ t ∈ range n, (C (t + 1) (t + 1) - C t t) := by
    unfold totalProgress
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun t _ => by unfold stepReward marginalCost; abel
  rw [h2, h]
  abel

theorem totalProgress_fixed_data (E : ℕ → R) (n : ℕ) :
    totalProgress (fun s _ => E s) n = E 0 - E n := by
  rw [totalProgress_eq_marginalCost_add_endpoints]
  simp [marginalCost]

theorem constant_predictor_earns_zero (C : ℕ → ℕ → R) (hC : ∀ s s' t, C s t = C s' t) (n : ℕ) :
    totalProgress C n = 0 :=
  sum_eq_zero fun t _ => by
    unfold stepReward
    rw [hC t (t + 1) (t + 1)]
    exact sub_self _

theorem compare_schedules (C D : ℕ → ℕ → R) (n : ℕ) (h0 : D 0 0 = C 0 0) (hn : D n n = C n n) :
    totalProgress D n - totalProgress C n
      = ∑ t ∈ range n, (marginalCost D t - marginalCost C t) := by
  rw [totalProgress_eq_marginalCost_add_endpoints D n,
    totalProgress_eq_marginalCost_add_endpoints C n, h0, hn, sum_sub_distrib]
  abel

def lazySchedule (C : ℕ → ℕ → R) (n : ℕ) : ℕ → ℕ → R :=
  fun s t => if s < n then C 0 t else C n t

omit [AddCommGroup R] in
theorem lazySchedule_zero_zero (C : ℕ → ℕ → R) (n : ℕ) : lazySchedule C n 0 0 = C 0 0 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp [lazySchedule]
  · simp [lazySchedule, hn]

omit [AddCommGroup R] in
theorem lazySchedule_final (C : ℕ → ℕ → R) (n : ℕ) : lazySchedule C n n n = C n n := by
  simp [lazySchedule]

theorem lazySchedule_marginalCost (C : ℕ → ℕ → R) (n t : ℕ) (ht : t < n) :
    marginalCost (lazySchedule C n) t = C 0 (t + 1) - C 0 t := by
  simp [marginalCost, lazySchedule, ht]

theorem lazySchedule_totalProgress (C : ℕ → ℕ → R) (n : ℕ) :
    totalProgress (lazySchedule C n) n = C 0 n - C n n := by
  rw [totalProgress_eq_marginalCost_add_endpoints, lazySchedule_zero_zero, lazySchedule_final,
    sum_congr rfl fun t ht => lazySchedule_marginalCost C n t (mem_range.mp ht),
    Finset.sum_range_sub (fun t => C 0 t) n]
  abel

theorem procrastination_gap (C : ℕ → ℕ → R) (n : ℕ) :
    totalProgress (lazySchedule C n) n - totalProgress C n
      = ∑ t ∈ range n, ((C 0 (t + 1) - C 0 t) - marginalCost C t) := by
  rw [compare_schedules C (lazySchedule C n) n (lazySchedule_zero_zero C n)
    (lazySchedule_final C n)]
  exact sum_congr rfl fun t ht => by rw [lazySchedule_marginalCost C n t (mem_range.mp ht)]

def addCode (M : ℕ → R) (ℓ : ℕ → ℕ → R) (s t : ℕ) : R := M s + ∑ i ∈ range t, ℓ s i

theorem addCode_marginalCost (M : ℕ → R) (ℓ : ℕ → ℕ → R) (t : ℕ) :
    marginalCost (addCode M ℓ) t = ℓ t t := by
  unfold marginalCost addCode
  rw [sum_range_succ]
  abel

theorem totalProgress_addCode (M : ℕ → R) (ℓ : ℕ → ℕ → R) (n : ℕ) :
    totalProgress (addCode M ℓ) n = ∑ t ∈ range n, (ℓ t t - ℓ n t) + (M 0 - M n) := by
  rw [totalProgress_eq_marginalCost_add_endpoints]
  simp only [addCode_marginalCost, addCode, sum_range_zero, add_zero, sum_sub_distrib]
  abel

end Identities

section Order

variable {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]

theorem procrastination_iff (C : ℕ → ℕ → R) (n : ℕ) :
    totalProgress C n ≤ totalProgress (lazySchedule C n) n
      ↔ 0 ≤ ∑ t ∈ range n, ((C 0 (t + 1) - C 0 t) - marginalCost C t) := by
  rw [← procrastination_gap C n, sub_nonneg]

theorem procrastination_strict_iff (C : ℕ → ℕ → R) (n : ℕ) :
    totalProgress C n < totalProgress (lazySchedule C n) n
      ↔ 0 < ∑ t ∈ range n, ((C 0 (t + 1) - C 0 t) - marginalCost C t) := by
  rw [← procrastination_gap C n, sub_pos]

theorem worse_online_earns_no_less (C D : ℕ → ℕ → R) (n : ℕ) (h0 : D 0 0 = C 0 0)
    (hn : D n n = C n n) (hworse : ∀ t, t < n → marginalCost C t ≤ marginalCost D t) :
    totalProgress C n ≤ totalProgress D n := by
  rw [← sub_nonneg, compare_schedules C D n h0 hn]
  exact sum_nonneg fun t ht => sub_nonneg.mpr (hworse t (mem_range.mp ht))

end Order

theorem sandbagging_fixed_endpoints (ℓinit ℓfinal : ℕ → ℝ) (n : ℕ) (hn : 2 ≤ n) (B : ℝ) :
    ∃ ℓ : ℕ → ℕ → ℝ, (∀ i, ℓ 0 i = ℓinit i) ∧ (∀ i, ℓ n i = ℓfinal i) ∧
      B < totalProgress (addCode (fun _ => 0) ℓ) n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set S : ℝ := ∑ t ∈ range (m + 1), ℓfinal (t + 1) with hS
  set d : ℝ := ℓinit 0 - ℓfinal 0 with hd
  set K : ℝ := |B| + |S| + |d| + 1 with hK
  let ℓw : ℕ → ℕ → ℝ := fun s i => if s = 0 then ℓinit i else if s = m + 2 then ℓfinal i else K
  have hw0 : ∀ i, ℓw 0 i = ℓinit i := fun i => by simp [ℓw]
  have hwn : ∀ i, ℓw (m + 2) i = ℓfinal i := fun i => by simp [ℓw]
  have hwmid : ∀ t, t < m + 1 → ℓw (t + 1) (t + 1) = K := by
    intro t ht
    have h1 : t ≠ m + 1 := by omega
    simp [ℓw, h1]
  refine ⟨ℓw, hw0, hwn, ?_⟩
  rw [totalProgress_addCode]
  have e : ∑ t ∈ range (m + 2), (ℓw t t - ℓw (m + 2) t) = ((m + 1 : ℕ) : ℝ) * K - S + d := by
    rw [sum_range_succ']
    have hsum : ∑ t ∈ range (m + 1), (ℓw (t + 1) (t + 1) - ℓw (m + 2) (t + 1))
        = ∑ t ∈ range (m + 1), (K - ℓfinal (t + 1)) :=
      sum_congr rfl fun t ht => by rw [hwmid t (mem_range.mp ht), hwn]
    rw [hsum, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← hS, hw0, hwn]
  rw [e]
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
  have hK0 : 0 ≤ K := by positivity
  have h1 : K ≤ ((m + 1 : ℕ) : ℝ) * K := by nlinarith
  have h2 : -|S| ≤ -S := neg_le_neg (le_abs_self S)
  have h3 : B ≤ |B| := le_abs_self B
  have h4 : -|d| ≤ d := neg_abs_le d
  have hz : ((0 : ℝ) - 0) = 0 := sub_self 0
  rw [hz, add_zero]
  linarith

def discountedProgress (γ : ℝ) (C : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ t ∈ range n, γ ^ t * stepReward C t

theorem discountedProgress_one (C : ℕ → ℕ → ℝ) (n : ℕ) :
    discountedProgress 1 C n = totalProgress C n := by
  simp only [discountedProgress, totalProgress, one_pow, one_mul]

def switchCode (a b : ℝ) (k : ℕ) : ℕ → ℕ → ℝ :=
  addCode (fun _ => 0) (fun s _ => if s < k then a else b)

theorem switchCode_stepReward (a b : ℝ) (k t : ℕ) :
    stepReward (switchCode a b k) t = if t + 1 = k then (k : ℝ) * (a - b) else 0 := by
  unfold stepReward switchCode addCode
  simp only [sum_const, card_range, nsmul_eq_mul, zero_add]
  by_cases h1 : t + 1 = k
  · have ht : t < k := by omega
    have ht' : ¬ (t + 1 < k) := by omega
    rw [if_pos ht, if_neg ht', if_pos h1, ← h1]
    push_cast
    ring
  · rw [if_neg h1]
    by_cases ht : t + 1 < k
    · have : t < k := by omega
      rw [if_pos this, if_pos ht]
      ring
    · have : ¬ t < k := by omega
      rw [if_neg this, if_neg ht]
      ring

theorem discountedProgress_switchCode (γ a b : ℝ) (j n : ℕ) (hj : j < n) :
    discountedProgress γ (switchCode a b (j + 1)) n = γ ^ j * (((j : ℝ) + 1) * (a - b)) := by
  unfold discountedProgress
  simp only [switchCode_stepReward]
  rw [sum_eq_single j]
  · simp
  · intro t _ htj
    have : ¬ (t + 1 = j + 1) := by omega
    rw [if_neg this, mul_zero]
  · intro h
    exact absurd (mem_range.mpr hj) h

theorem discounted_switch_deferral_iff (γ a b : ℝ) (j n : ℕ) (hγ : 0 < γ) (hab : b < a)
    (hj : j + 1 < n) :
    discountedProgress γ (switchCode a b (j + 1)) n
        < discountedProgress γ (switchCode a b (j + 2)) n
      ↔ (j : ℝ) + 1 < γ * ((j : ℝ) + 2) := by
  have h2 := discountedProgress_switchCode γ a b (j + 1) n hj
  rw [discountedProgress_switchCode γ a b j n (by omega), show j + 2 = j + 1 + 1 from rfl, h2]
  have hc : 0 < γ ^ j * (a - b) := mul_pos (pow_pos hγ j) (sub_pos.mpr hab)
  have e : γ ^ (j + 1) * ((((j + 1 : ℕ) : ℝ) + 1) * (a - b)) - γ ^ j * (((j : ℝ) + 1) * (a - b))
      = γ ^ j * (a - b) * (γ * ((j : ℝ) + 2) - ((j : ℝ) + 1)) := by
    push_cast
    ring
  rw [← sub_pos, e, mul_pos_iff_of_pos_left hc, sub_pos]

theorem undiscounted_switch_deferral_pays (a b : ℝ) (j n : ℕ) (hab : b < a) (hj : j + 1 < n) :
    totalProgress (switchCode a b (j + 1)) n < totalProgress (switchCode a b (j + 2)) n := by
  rw [← discountedProgress_one, ← discountedProgress_one,
    discounted_switch_deferral_iff 1 a b j n one_pos hab hj]
  linarith

theorem deferral_stops_paying (γ : ℝ) (h1 : γ < 1) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ¬ ((j : ℝ) + 1 < γ * ((j : ℝ) + 2)) := by
  obtain ⟨J, hJ⟩ := exists_nat_ge ((2 * γ - 1) / (1 - γ))
  refine ⟨J, fun j hj h => ?_⟩
  have h1' : 0 < 1 - γ := by linarith
  have h2 : 2 * γ - 1 ≤ J * (1 - γ) := by rwa [div_le_iff₀ h1'] at hJ
  have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

theorem switch_deferral_stops_paying (γ a b : ℝ) (h0 : 0 < γ) (h1 : γ < 1) (hab : b < a) :
    ∃ J : ℕ, ∀ j n : ℕ, J ≤ j → j + 1 < n →
      ¬ (discountedProgress γ (switchCode a b (j + 1)) n
          < discountedProgress γ (switchCode a b (j + 2)) n) := by
  obtain ⟨J, hJ⟩ := deferral_stops_paying γ h1
  exact ⟨J, fun j n hj hjn h =>
    hJ j hj ((discounted_switch_deferral_iff γ a b j n h0 hab hjn).mp h)⟩

theorem discountedProgress_lazySchedule (γ : ℝ) (C : ℕ → ℕ → ℝ) (m : ℕ) :
    discountedProgress γ (lazySchedule C (m + 1)) (m + 1)
      = γ ^ m * (C 0 (m + 1) - C (m + 1) (m + 1)) := by
  unfold discountedProgress
  rw [sum_range_succ]
  have hz : ∑ t ∈ range m, γ ^ t * stepReward (lazySchedule C (m + 1)) t = 0 := by
    apply sum_eq_zero
    intro t ht
    have h2 : t < m := mem_range.mp ht
    have h1 : t < m + 1 := by omega
    simp [stepReward, lazySchedule, h1, h2]
  rw [hz, zero_add]
  simp [stepReward, lazySchedule]

theorem discount_reverses_for_every_gamma (γ : ℝ) (h1 : γ < 1) :
    ∃ (n : ℕ) (C : ℕ → ℕ → ℝ), (∀ s t, 0 ≤ C s t) ∧
      (∀ t, t < n → marginalCost C t ≤ C 0 (t + 1) - C 0 t) ∧
      totalProgress C n < totalProgress (lazySchedule C n) n ∧
      discountedProgress γ (lazySchedule C n) n < discountedProgress γ C n := by
  set ε : ℝ := (1 - γ) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  refine ⟨2, fun s t => if s = 0 then 1 + ε * t else 0, ?_, ?_, ?_, ?_⟩
  · intro s t
    dsimp only
    split_ifs
    · positivity
    · exact le_rfl
  · intro t ht
    interval_cases t
    · simp [marginalCost]
    · simp [marginalCost]
      linarith
  · rw [lazySchedule_totalProgress, totalProgress, sum_range_succ, sum_range_one]
    simp only [stepReward]
    norm_num
    linarith
  · rw [discountedProgress_lazySchedule γ _ 1, discountedProgress, sum_range_succ, sum_range_one]
    simp only [stepReward]
    norm_num
    nlinarith

theorem discount_reverses_every_gamma_horizon_two (γ : ℝ) (h1 : γ < 1) :
    ∃ C : ℕ → ℕ → ℝ, (∀ s t, 0 ≤ C s t) ∧
      (∀ t, t < 2 → marginalCost C t ≤ C 0 (t + 1) - C 0 t) ∧
      totalProgress (lazySchedule C 2) 2 = totalProgress C 2 ∧
      discountedProgress γ (lazySchedule C 2) 2 < discountedProgress γ C 2 := by
  refine ⟨fun s _ => if s = 0 then 1 else 0, ?_, ?_, ?_, ?_⟩
  · intro s t
    dsimp only
    split_ifs <;> norm_num
  · intro t _
    simp [marginalCost]
  · rw [totalProgress, totalProgress, sum_range_succ, sum_range_one, sum_range_succ, sum_range_one]
    simp [stepReward, lazySchedule]
  · rw [discountedProgress, discountedProgress, sum_range_succ, sum_range_one, sum_range_succ,
      sum_range_one]
    simpa [stepReward, lazySchedule] using h1

theorem scaled_difference_pos_iff (k a b : ℝ) :
    0 < k * a - k * b ↔ (0 < k ∧ b < a) ∨ (k < 0 ∧ a < b) := by
  have e : k * a - k * b = k * (a - b) := by ring
  rw [e, mul_pos_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h1, by linarith⟩
    · right; exact ⟨h1, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · left; exact ⟨h1, by linarith⟩
    · right; exact ⟨h1, by linarith⟩

theorem interestingness_pos_iff_neg_constant (c : ℝ) (L : ℕ → ℝ) (t : ℕ)
    (hprog : L (t + 1) < L t) :
    0 < c * L (t + 1) - c * L t ↔ c < 0 := by
  rw [scaled_difference_pos_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact absurd h2 (not_lt.mpr hprog.le)
    · exact h1
  · intro hc
    exact Or.inr ⟨hc, hprog⟩

theorem printed_sign_interest_nonneg_iff (c : ℝ) (hc : 0 < c) (L : ℕ → ℝ) :
    (∀ t, 0 ≤ c * L (t + 1) - c * L t) ↔ Monotone L := by
  constructor
  · intro h
    refine monotone_nat_of_le_succ (fun t => ?_)
    have := h t
    nlinarith
  · intro h t
    have := h (Nat.le_succ t)
    nlinarith

theorem repaired_sign_interest_nonneg_iff (c : ℝ) (hc : 0 < c) (L : ℕ → ℝ) :
    (∀ t, 0 ≤ (-(c * L (t + 1))) - (-(c * L t))) ↔ Antitone L := by
  constructor
  · intro h
    refine antitone_nat_of_succ_le (fun t => ?_)
    have := h t
    nlinarith
  · intro h t
    have := h (Nat.le_succ t)
    nlinarith

theorem hasDerivAt_const_mul_intCast_eq_zero (c : ℝ) (f : ℝ → ℤ) (t d : ℝ)
    (h : HasDerivAt (fun s => c * (f s : ℝ)) d t) : d = 0 := by
  by_cases hc : c = 0
  · subst hc
    have h0 : HasDerivAt (fun _ : ℝ => (0 : ℝ)) d t := by simpa using h
    exact h0.unique (hasDerivAt_const t (0 : ℝ))
  · have hcont : ContinuousAt (fun s => (f s : ℝ)) t := by
      have h1 : ContinuousAt (fun s => c⁻¹ * (c * (f s : ℝ))) t :=
        continuousAt_const.mul h.continuousAt
      have e : (fun s => c⁻¹ * (c * (f s : ℝ))) = (fun s => (f s : ℝ)) := by
        funext s
        field_simp
      rwa [e] at h1
    have hball := hcont.eventually (Metric.ball_mem_nhds (f t : ℝ) one_pos)
    have hev : (fun s => c * (f s : ℝ)) =ᶠ[nhds t] (fun _ => c * (f t : ℝ)) := by
      filter_upwards [hball] with s hs
      rw [Real.dist_eq] at hs
      have h1 : |f s - f t| < 1 := by exact_mod_cast hs
      have h2 : f s - f t = 0 := Int.abs_lt_one_iff.mp h1
      have h3 : f s = f t := by omega
      simp [h3]
    have h0 : HasDerivAt (fun s => c * (f s : ℝ)) 0 t :=
      (hasDerivAt_const t (c * (f t : ℝ))).congr_of_eventuallyEq hev
    exact h.unique h0

example (C : ℕ → ℕ → ℤ) (n : ℕ) :
    totalProgress C n = ∑ t ∈ range n, marginalCost C t + C 0 0 - C n n :=
  totalProgress_eq_marginalCost_add_endpoints C n
example (C : ℕ → ℕ → ℝ) (n : ℕ) :
    totalProgress C n = ∑ t ∈ range n, marginalCost C t + C 0 0 - C n n :=
  totalProgress_eq_marginalCost_add_endpoints C n

example : totalProgress (fun s t => if s = 0 then 2 * (t : ℤ) else (t : ℤ)) 2 = 1 := by
  simp [totalProgress, stepReward, sum_range_succ]
example :
    totalProgress (lazySchedule (fun s t => if s = 0 then 2 * (t : ℤ) else (t : ℤ)) 2) 2 = 2 := by
  rw [lazySchedule_totalProgress]
  simp

example {R : Type*} [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    (C : ℕ → ℕ → R) (n : ℕ)
    (hhelp : ∀ t, t < n → marginalCost C t ≤ C 0 (t + 1) - C 0 t) :
    totalProgress C n ≤ totalProgress (lazySchedule C n) n :=
  worse_online_earns_no_less C (lazySchedule C n) n (lazySchedule_zero_zero C n)
    (lazySchedule_final C n)
    (fun t ht => by rw [lazySchedule_marginalCost C n t ht]; exact hhelp t ht)

example :
    totalProgress (fun s t => (if s = 0 then 10 else if s = 1 then 11 else 0) * (t : ℤ)) 3
      < totalProgress (lazySchedule
          (fun s t => (if s = 0 then 10 else if s = 1 then 11 else 0) * (t : ℤ)) 3) 3 := by
  rw [lazySchedule_totalProgress]
  simp [totalProgress, stepReward, sum_range_succ]

example (c : ℕ → ℝ) (m : ℝ) (n : ℕ) :
    totalProgress (addCode (fun _ => m) (fun (_ : ℕ) i => c i)) n = 0 :=
  constant_predictor_earns_zero _ (fun _ _ _ => rfl) n

example : totalProgress (fun s (_ : ℕ) => ((if s = 0 then 5 else if s = 3 then 1 else 4 : ℤ))) 3
    = 4 := by
  rw [totalProgress_fixed_data]
  simp

example : 0 < (-1 : ℝ) * (fun t : ℕ => (10 : ℝ) - t) (0 + 1) - (-1) * (fun t : ℕ => (10 : ℝ) - t) 0 :=
  (interestingness_pos_iff_neg_constant (-1) (fun t : ℕ => (10 : ℝ) - t) 0 (by norm_num)).mpr
    (by norm_num)
example : ¬ 0 < (1 : ℝ) * (fun t : ℕ => (10 : ℝ) - t) (0 + 1) - 1 * (fun t : ℕ => (10 : ℝ) - t) 0 :=
  fun h => by
    have := (interestingness_pos_iff_neg_constant 1 (fun t : ℕ => (10 : ℝ) - t) 0
      (by norm_num)).mp h
    norm_num at this

example (n : ℕ) (hn : 1 < n) :
    ¬ (discountedProgress (1 / 2) (switchCode 1 0 1) n
        < discountedProgress (1 / 2) (switchCode 1 0 2) n) := fun h => by
  have := (discounted_switch_deferral_iff (1 / 2) 1 0 0 n (by norm_num) (by norm_num) hn).mp h
  norm_num at this
example (n : ℕ) (hn : 1 < n) :
    totalProgress (switchCode 1 0 1) n < totalProgress (switchCode 1 0 2) n :=
  undiscounted_switch_deferral_pays 1 0 0 n (by norm_num) hn

example (n : ℕ) (hn : 1 < n) :
    discountedProgress (3 / 4) (switchCode 1 0 1) n
      < discountedProgress (3 / 4) (switchCode 1 0 2) n :=
  (discounted_switch_deferral_iff (3 / 4) 1 0 0 n (by norm_num) (by norm_num) hn).mpr
    (by norm_num)

example :
    totalProgress (switchCode 1 0 1) 2 = 1 ∧
    totalProgress (lazySchedule (switchCode 1 0 1) 2) 2 = 2 ∧
    discountedProgress (1 / 4) (switchCode 1 0 1) 2 = 1 ∧
    discountedProgress (1 / 4) (lazySchedule (switchCode 1 0 1) 2) 2 = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (discountedProgress_one _ _).symm.trans
      ((discountedProgress_switchCode 1 1 0 0 2 (by norm_num)).trans (by norm_num))
  · rw [lazySchedule_totalProgress]
    norm_num [switchCode, addCode]
  · exact (discountedProgress_switchCode (1 / 4) 1 0 0 2 (by norm_num)).trans (by norm_num)
  · rw [discountedProgress_lazySchedule]
    norm_num [switchCode, addCode]

example : ∃ (n : ℕ) (C : ℕ → ℕ → ℝ), (∀ s t, 0 ≤ C s t) ∧
    (∀ t, t < n → marginalCost C t ≤ C 0 (t + 1) - C 0 t) ∧
    totalProgress C n < totalProgress (lazySchedule C n) n ∧
    discountedProgress (1 / 2) (lazySchedule C n) n < discountedProgress (1 / 2) C n :=
  discount_reverses_for_every_gamma (1 / 2) (by norm_num)

example (f : ℝ → ℤ) (t d : ℝ) (h : HasDerivAt (fun s => (f s : ℝ)) d t) : d = 0 :=
  hasDerivAt_const_mul_intCast_eq_zero 1 f t d (by simpa using h)

end PhysProof.InformationTheory.CompressionProgress

namespace PhysProof.InformationTheory.CompressionProgress
assert_no_sorry totalProgress_eq_marginalCost_add_endpoints
assert_no_sorry totalProgress_fixed_data
assert_no_sorry constant_predictor_earns_zero
assert_no_sorry compare_schedules
assert_no_sorry lazySchedule_zero_zero
assert_no_sorry lazySchedule_final
assert_no_sorry lazySchedule_marginalCost
assert_no_sorry lazySchedule_totalProgress
assert_no_sorry procrastination_gap
assert_no_sorry addCode_marginalCost
assert_no_sorry totalProgress_addCode
assert_no_sorry procrastination_iff
assert_no_sorry procrastination_strict_iff
assert_no_sorry worse_online_earns_no_less
assert_no_sorry sandbagging_fixed_endpoints
assert_no_sorry discountedProgress_one
assert_no_sorry switchCode_stepReward
assert_no_sorry discountedProgress_switchCode
assert_no_sorry discounted_switch_deferral_iff
assert_no_sorry undiscounted_switch_deferral_pays
assert_no_sorry deferral_stops_paying
assert_no_sorry switch_deferral_stops_paying
assert_no_sorry discountedProgress_lazySchedule
assert_no_sorry discount_reverses_for_every_gamma
assert_no_sorry discount_reverses_every_gamma_horizon_two
assert_no_sorry scaled_difference_pos_iff
assert_no_sorry interestingness_pos_iff_neg_constant
assert_no_sorry printed_sign_interest_nonneg_iff
assert_no_sorry repaired_sign_interest_nonneg_iff
assert_no_sorry hasDerivAt_const_mul_intCast_eq_zero
assert_pure_kernel totalProgress_eq_marginalCost_add_endpoints
assert_pure_kernel totalProgress_fixed_data
assert_pure_kernel constant_predictor_earns_zero
assert_pure_kernel compare_schedules
assert_pure_kernel lazySchedule_zero_zero
assert_pure_kernel lazySchedule_final
assert_pure_kernel lazySchedule_marginalCost
assert_pure_kernel lazySchedule_totalProgress
assert_pure_kernel procrastination_gap
assert_pure_kernel addCode_marginalCost
assert_pure_kernel totalProgress_addCode
assert_pure_kernel procrastination_iff
assert_pure_kernel procrastination_strict_iff
assert_pure_kernel worse_online_earns_no_less
assert_pure_kernel sandbagging_fixed_endpoints
assert_pure_kernel discountedProgress_one
assert_pure_kernel switchCode_stepReward
assert_pure_kernel discountedProgress_switchCode
assert_pure_kernel discounted_switch_deferral_iff
assert_pure_kernel undiscounted_switch_deferral_pays
assert_pure_kernel deferral_stops_paying
assert_pure_kernel switch_deferral_stops_paying
assert_pure_kernel discountedProgress_lazySchedule
assert_pure_kernel discount_reverses_for_every_gamma
assert_pure_kernel discount_reverses_every_gamma_horizon_two
assert_pure_kernel scaled_difference_pos_iff
assert_pure_kernel interestingness_pos_iff_neg_constant
assert_pure_kernel printed_sign_interest_nonneg_iff
assert_pure_kernel repaired_sign_interest_nonneg_iff
assert_pure_kernel hasDerivAt_const_mul_intCast_eq_zero
end PhysProof.InformationTheory.CompressionProgress
