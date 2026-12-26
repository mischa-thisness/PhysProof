import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Pregeometry.PartialOrderCount
import PhysProof.Foundations.Pregeometry.TriangleFreeGraphCount
import Mathlib.Util.AssertNoSorry
import Mathlib.Analysis.Asymptotics.Defs

/-! Kleitman-Rothschild Asymptotics — Leading-order log2 P_n = n^2 / 4 + o(n^2) for posets. -/

namespace PhysProof.Pregeometry.KleitmanRothschild

open Asymptotics

private theorem factorial_le_self_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    have hpow : k ^ k ≤ (k + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ k) k
    exact Nat.mul_le_mul_left (k + 1) (ih.trans hpow)

theorem logb_factorial_eventually_le (η : ℝ) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, Real.logb 2 (n.factorial : ℝ) ≤ η * (n : ℝ) ^ 2 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := η * Real.log 2 / 2
  have hc_pos : 0 < c := by positivity
  let K : ℝ := |Real.log c| / Real.log 2
  have hK_nonneg : 0 ≤ K := by positivity
  let N₀ : ℕ := max 1 ⌈2 * K / η⌉₊
  refine ⟨N₀, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnK : ⌈2 * K / η⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hfac_le : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    have h := factorial_le_self_pow n
    exact_mod_cast h
  have hlog_fac : Real.logb 2 (n.factorial : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := by
    calc
      Real.logb 2 (n.factorial : ℝ) ≤ Real.logb 2 ((n : ℝ) ^ n) :=
        Real.logb_le_logb_of_le h2 hfac_pos hfac_le
      _ = (n : ℝ) * Real.logb 2 (n : ℝ) := Real.logb_pow 2 (n : ℝ) n
  have hlog_n : Real.log (n : ℝ) ≤ c * (n : ℝ) + |Real.log c| := by
    have h1 : Real.log (c * (n : ℝ)) ≤ c * (n : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (mul_pos hc_pos hnr_pos)
    rw [Real.log_mul hc_pos.ne' hnr_pos.ne'] at h1
    have habs : -Real.log c ≤ |Real.log c| := neg_le_abs (Real.log c)
    linarith
  have hlogb_n : Real.logb 2 (n : ℝ) ≤ (η / 2) * (n : ℝ) + K := by
    rw [Real.logb, div_le_iff₀ hlog2_pos]
    have hmul : ((η / 2) * (n : ℝ) + K) * Real.log 2 = c * (n : ℝ) + |Real.log c| := by
      dsimp [c, K]
      field_simp [hlog2_pos.ne']
    linarith
  have hK_le : K ≤ (η / 2) * (n : ℝ) := by
    have hceil : 2 * K / η ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hnK)
    rw [div_le_iff₀ hη] at hceil
    linarith
  calc
    Real.logb 2 (n.factorial : ℝ) ≤ (n : ℝ) * Real.logb 2 (n : ℝ) := hlog_fac
    _ ≤ (n : ℝ) * ((η / 2) * (n : ℝ) + K) := mul_le_mul_of_nonneg_left hlogb_n hnr_pos.le
    _ ≤ (n : ℝ) * ((η / 2) * (n : ℝ) + (η / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith) hnr_pos.le
    _ = η * (n : ℝ) ^ 2 := by ring

theorem kleitman_rothschild_card_lower_bound (n : ℕ) :
    2 ^ ((n / 2) * (n - n / 2)) ≤ partialOrderCount n :=
  partialOrderCount_ge_bipartite n

theorem kleitman_rothschild_logb_lower_bound (n : ℕ) :
    ((n : ℝ) ^ 2 - 1) / 4 ≤ Real.logb 2 (partialOrderCount n : ℝ) := by
  have hdiv : ((n : ℝ) ^ 2 - 1) / 4 ≤ ((n ^ 2 / 4 : ℕ) : ℝ) := by
    have hnat : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 1 := by
      obtain ⟨k, rfl⟩ | ⟨k, rfl⟩ := Nat.even_or_odd n
      · have hsq : (k + k) ^ 2 = 4 * (k * k) := by ring
        rw [hsq, Nat.mul_div_cancel_left (k * k) (by omega)]
        omega
      · have hsq : (2 * k + 1) ^ 2 = 1 + 4 * (k * (k + 1)) := by ring
        rw [hsq, Nat.add_mul_div_left 1 (k * (k + 1)) (by omega)]
        simp
        omega
    have hr : (n : ℝ) ^ 2 ≤ 4 * ((n ^ 2 / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    linarith
  exact hdiv.trans (logb_partialOrderCount_ge n)

theorem kleitman_rothschild_logb_upper_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      Real.logb 2 (partialOrderCount n : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := logb_factorial_eventually_le (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := logb_triangleFreeCount_eventually_le (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have h2 : (1 : ℝ) < 2 := by norm_num
  have hp_pos : (0 : ℝ) < (partialOrderCount n : ℝ) := Nat.cast_pos.mpr (partialOrderCount_pos n)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have htf_pos : (0 : ℝ) < (triangleFreeCount n : ℝ) :=
    Nat.cast_pos.mpr (triangleFreeCount_pos n)
  have hcard : (partialOrderCount n : ℝ) ≤ (n.factorial : ℝ) * (triangleFreeCount n : ℝ) := by
    exact_mod_cast partialOrderCount_le_factorial_mul_triangleFreeCount n
  have hlog :
      Real.logb 2 (partialOrderCount n : ℝ) ≤
        Real.logb 2 (n.factorial : ℝ) + Real.logb 2 (triangleFreeCount n : ℝ) := by
    calc
      Real.logb 2 (partialOrderCount n : ℝ)
          ≤ Real.logb 2 ((n.factorial : ℝ) * (triangleFreeCount n : ℝ)) :=
        Real.logb_le_logb_of_le h2 hp_pos hcard
      _ = Real.logb 2 (n.factorial : ℝ) + Real.logb 2 (triangleFreeCount n : ℝ) :=
        Real.logb_mul hfac_pos.ne' htf_pos.ne'
  have hf := hN₁ n hn1
  have ht := hN₂ n hn2
  linarith

theorem kleitman_rothschild_eventually_sandwiched (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀,
      (1 / 4 - ε) * (n : ℝ) ^ 2 ≤ Real.logb 2 (partialOrderCount n : ℝ) ∧
      Real.logb 2 (partialOrderCount n : ℝ) ≤ (1 / 4 + ε) * (n : ℝ) ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := kleitman_rothschild_logb_upper_bound ε hε
  let N₂ : ℕ := ⌈1 / (4 * ε)⌉₊ + 1
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  refine ⟨?_, hN₁ n hn1⟩
  have hlow := kleitman_rothschild_logb_lower_bound n
  have hge1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : 1 ≤ n := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hn2
    exact_mod_cast this
  have hge : 1 / (4 * ε) < (n : ℝ) := by
    have hc : 1 / (4 * ε) ≤ (⌈1 / (4 * ε)⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈1 / (4 * ε)⌉₊ : ℝ) < (n : ℝ) := by
      exact_mod_cast (by omega : ⌈1 / (4 * ε)⌉₊ < n)
    linarith
  have h4e : 0 < 4 * ε := by positivity
  have hmul : 1 < 4 * ε * (n : ℝ) := by rwa [div_lt_iff₀ h4e, mul_comm] at hge
  have hsq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  nlinarith

theorem kleitman_rothschild_leading_order :
    Filter.Tendsto
      (fun n : ℕ => Real.logb 2 (partialOrderCount n : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := kleitman_rothschild_eventually_sandwiched (ε / 2) (by positivity)
  refine ⟨max N₀ 1, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnsq_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by
    have : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one hn1)
    exact sq_pos_of_pos this
  obtain ⟨hlow, hup⟩ := hN₀ n hn0
  have hlow_div : 1 / 4 - ε / 2 ≤ Real.logb 2 (partialOrderCount n : ℝ) / (n : ℝ) ^ 2 := by
    rwa [le_div_iff₀ hnsq_pos]
  have hup_div : Real.logb 2 (partialOrderCount n : ℝ) / (n : ℝ) ^ 2 ≤ 1 / 4 + ε / 2 := by
    rwa [div_le_iff₀ hnsq_pos]
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

theorem kleitman_rothschild_fintype_card (inst : ∀ n : ℕ, Fintype (PartialOrder (Fin n))) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 (@Fintype.card (PartialOrder (Fin n)) (inst n) : ℝ) / (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) := by
  have heq :
      (fun n : ℕ =>
        Real.logb 2 (@Fintype.card (PartialOrder (Fin n)) (inst n) : ℝ) / (n : ℝ) ^ 2) =
      (fun n : ℕ => Real.logb 2 (partialOrderCount n : ℝ) / (n : ℝ) ^ 2) := by
    funext n
    rw [← partialOrderCount_eq_fintype_card n (inst n)]
  rw [heq]
  exact kleitman_rothschild_leading_order

theorem kleitman_rothschild_partialOrderFintype :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.logb 2 (@Fintype.card (PartialOrder (Fin n)) (partialOrderFintype n) : ℝ) /
          (n : ℝ) ^ 2)
      Filter.atTop (nhds (1 / 4 : ℝ)) :=
  kleitman_rothschild_fintype_card partialOrderFintype

theorem kleitman_rothschild_isLittleO :
    (fun n : ℕ => Real.logb 2 (partialOrderCount n : ℝ) - (n : ℝ) ^ 2 / 4) =o[Filter.atTop]
      (fun n : ℕ => (n : ℝ) ^ 2) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨N₀, hN₀⟩ := kleitman_rothschild_eventually_sandwiched c hc
  rw [Filter.eventually_atTop]
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨hlow, hup⟩ := hN₀ n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (n : ℝ)), abs_le]
  constructor <;> linarith

assert_pure_kernel logb_factorial_eventually_le
assert_pure_kernel kleitman_rothschild_card_lower_bound
assert_pure_kernel kleitman_rothschild_logb_lower_bound
assert_pure_kernel kleitman_rothschild_logb_upper_bound
assert_pure_kernel kleitman_rothschild_eventually_sandwiched
assert_pure_kernel kleitman_rothschild_leading_order
assert_pure_kernel kleitman_rothschild_fintype_card
assert_pure_kernel kleitman_rothschild_partialOrderFintype
assert_pure_kernel kleitman_rothschild_isLittleO

assert_no_sorry logb_factorial_eventually_le
assert_no_sorry kleitman_rothschild_card_lower_bound
assert_no_sorry kleitman_rothschild_logb_lower_bound
assert_no_sorry kleitman_rothschild_logb_upper_bound
assert_no_sorry kleitman_rothschild_eventually_sandwiched
assert_no_sorry kleitman_rothschild_leading_order
assert_no_sorry kleitman_rothschild_fintype_card
assert_no_sorry kleitman_rothschild_partialOrderFintype
assert_no_sorry kleitman_rothschild_isLittleO

end PhysProof.Pregeometry.KleitmanRothschild
