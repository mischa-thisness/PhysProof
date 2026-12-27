import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.JointDistribution
import PhysProof.Foundations.InformationTheory.BayesMixture
import PhysProof.Foundations.InformationTheory.CompressionProgress

/-! Prequential Progress (per-symbol codes, dark room) — Compression-progress reward for a learner that codes its own growing history symbol by symbol. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.PrequentialProgress

open Real Finset
open scoped BigOperators
open PhysProof.InformationTheory.CompressionProgress
  (stepReward marginalCost totalProgress totalProgress_eq_marginalCost_add_endpoints
    totalProgress_fixed_data)

section Types

variable {α : Type*} [DecidableEq α]

def symCount (x : ℕ → α) (n : ℕ) (a : α) : ℕ :=
  ((range n).filter (fun i => x i = a)).card

variable [Fintype α]

theorem sum_symCount (x : ℕ → α) (n : ℕ) : ∑ a, symCount x n a = n := by
  unfold symCount
  have h := Finset.card_eq_sum_card_fiberwise (s := range n)
    (t := (Finset.univ : Finset α)) (f := x) (fun i _ => Finset.mem_univ _)
  rw [← h, card_range]

noncomputable def empirical (x : ℕ → α) (n : ℕ) (hn : 0 < n) : FinDist α where
  prob := fun a => (symCount x n a : ℝ) / n
  nonneg := fun a => by positivity
  sum_one := by
    rw [← Finset.sum_div]
    have h : (∑ a, (symCount x n a : ℝ)) = n := by exact_mod_cast sum_symCount x n
    rw [h]
    exact div_self (by exact_mod_cast hn.ne')

theorem sum_range_eq_sum_symCount (x : ℕ → α) (n : ℕ) (g : α → ℝ) :
    ∑ i ∈ range n, g (x i) = ∑ a, (symCount x n a : ℝ) * g a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := range n) (t := Finset.univ) (g := x)
    (fun i _ => Finset.mem_univ _) (fun i => g (x i))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hc : ∀ i ∈ (range n).filter (fun i => x i = a), g (x i) = g a :=
    fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
  rfl

end Types

section Code

variable {α : Type*} [Fintype α]

/-- A code length only if each `q s` gives positive probability to the symbols seen; a symbol of probability 0 costs 0 here. -/
noncomputable def codeLen (q : ℕ → FinDist α) (x : ℕ → α) (s t : ℕ) : ℝ :=
  ∑ i ∈ range t, infoContent (q s) (x i)

theorem codeLen_zero_length (q : ℕ → FinDist α) (x : ℕ → α) (s : ℕ) :
    codeLen q x s 0 = 0 := by
  simp [codeLen]

theorem marginalCost_codeLen (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ) :
    marginalCost (codeLen q x) t = infoContent (q t) (x t) := by
  unfold marginalCost codeLen
  rw [sum_range_succ]
  ring

theorem total_reward_eq (q : ℕ → FinDist α) (x : ℕ → α) (n : ℕ) :
    totalProgress (codeLen q x) n
      = ∑ t ∈ range n, infoContent (q t) (x t) - codeLen q x n n := by
  rw [totalProgress_eq_marginalCost_add_endpoints, codeLen_zero_length]
  simp only [marginalCost_codeLen, add_zero]

theorem stepReward_const_data (q : ℕ → FinDist α) (a : α) (t : ℕ) :
    stepReward (codeLen q (fun _ => a)) t
      = ((t : ℝ) + 1) * (Real.log ((q (t + 1)).prob a) - Real.log ((q t).prob a)) := by
  unfold stepReward codeLen infoContent
  simp only [Finset.sum_const, card_range, nsmul_eq_mul]
  push_cast
  ring

end Code

section CrossEntropy

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem codeLen_eq_mul_crossEntropy (q : ℕ → FinDist α) (x : ℕ → α) (s n : ℕ) (hn : 0 < n) :
    codeLen q x s n = n * crossEntropy (empirical x n hn) (q s) := by
  unfold codeLen
  rw [sum_range_eq_sum_symCount x n (fun a => infoContent (q s) a)]
  unfold crossEntropy
  rw [mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  change (symCount x n a : ℝ) * (- Real.log ((q s).prob a))
      = -((n : ℝ) * ((symCount x n a : ℝ) / n * Real.log ((q s).prob a)))
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- An identity without a positivity hypothesis: a new model that gives probability 0 to every symbol seen has code length 0, so it can get a large reward. -/
theorem stepReward_eq_crossEntropy_drop (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ) :
    stepReward (codeLen q x) t
      = ((t : ℝ) + 1) * (crossEntropy (empirical x (t + 1) t.succ_pos) (q t)
          - crossEntropy (empirical x (t + 1) t.succ_pos) (q (t + 1))) := by
  unfold stepReward
  rw [codeLen_eq_mul_crossEntropy q x t (t + 1) t.succ_pos,
    codeLen_eq_mul_crossEntropy q x (t + 1) (t + 1) t.succ_pos]
  push_cast
  ring

omit [DecidableEq α] in
theorem crossEntropy_eq_H_add_kl_of_ac (p q : FinDist α)
    (hac : ∀ i, q.prob i = 0 → p.prob i = 0) :
    crossEntropy p q = H p + klDivD p q := by
  have hterm : ∀ i ∈ (Finset.univ : Finset α),
      - (p.prob i * Real.log (q.prob i))
        = Real.negMulLog (p.prob i) + p.prob i * Real.log (p.prob i / q.prob i) := by
    intro i _
    rcases (p.nonneg i).eq_or_lt with hpi | hpi
    · rw [← hpi]; simp [Real.negMulLog]
    · have hpne : p.prob i ≠ 0 := hpi.ne'
      have hqne : q.prob i ≠ 0 := fun h0 => hpne (hac i h0)
      rw [Real.negMulLog, Real.log_div hpne hqne]; ring
  unfold crossEntropy H klDivD
  rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl hterm

theorem stepReward_eq_kl_drop_of_ac (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ)
    (h0 : ∀ i, (q t).prob i = 0 → (empirical x (t + 1) t.succ_pos).prob i = 0)
    (h1 : ∀ i, (q (t + 1)).prob i = 0 → (empirical x (t + 1) t.succ_pos).prob i = 0) :
    stepReward (codeLen q x) t
      = ((t : ℝ) + 1) * (klDivD (empirical x (t + 1) t.succ_pos) (q t)
          - klDivD (empirical x (t + 1) t.succ_pos) (q (t + 1))) := by
  rw [stepReward_eq_crossEntropy_drop,
    crossEntropy_eq_H_add_kl_of_ac _ _ h0, crossEntropy_eq_H_add_kl_of_ac _ _ h1]
  ring

theorem stepReward_eq_mul_kl_of_new_model_empirical (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ)
    (hnew : q (t + 1) = empirical x (t + 1) t.succ_pos)
    (hac : ∀ i, (q t).prob i = 0 → (empirical x (t + 1) t.succ_pos).prob i = 0) :
    stepReward (codeLen q x) t
        = ((t : ℝ) + 1) * klDivD (empirical x (t + 1) t.succ_pos) (q t) ∧
      0 ≤ stepReward (codeLen q x) t := by
  have hEq : stepReward (codeLen q x) t
      = ((t : ℝ) + 1) * klDivD (empirical x (t + 1) t.succ_pos) (q t) := by
    rw [stepReward_eq_crossEntropy_drop, hnew, crossEntropy_self',
      crossEntropy_eq_H_add_kl_of_ac _ _ hac]
    ring
  refine ⟨hEq, ?_⟩
  rw [hEq]
  exact mul_nonneg (by positivity) (klDivD_nonneg_of_absolutelyContinuous _ _ hac)

theorem stepReward_genuine_ml (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ) (ht : 0 < t)
    (hml : ∀ s (hs : 0 < s), q s = empirical x s hs)
    (hseen : ∃ j < t, x j = x t) :
    stepReward (codeLen q x) t
        = ((t : ℝ) + 1) * klDivD (empirical x (t + 1) t.succ_pos) (empirical x t ht) ∧
      0 ≤ stepReward (codeLen q x) t := by
  have := stepReward_eq_mul_kl_of_new_model_empirical q x t (hml _ _) ?_
  · rwa [hml t ht] at this
  · intro i hi
    rw [hml t ht] at hi
    have hc : symCount x t i = 0 := by
      have : (symCount x t i : ℝ) / t = 0 := hi
      have ht' : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
      have := (div_eq_zero_iff.mp this).resolve_right ht'
      exact_mod_cast this
    have hc1 : symCount x (t + 1) i = 0 := by
      unfold symCount at hc ⊢
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc ⊢
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Finset.mem_range.mp hj) with h | h
      · exact hc (Finset.mem_range.mpr h)
      · obtain ⟨k, hk, hkx⟩ := hseen
        rw [h, ← hkx]; exact hc (Finset.mem_range.mpr hk)
    change (symCount x (t + 1) i : ℝ) / ((t + 1 : ℕ) : ℝ) = 0
    rw [hc1]; simp

end CrossEntropy

section Counts

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem stepReward_eq_sum_counts (q : ℕ → FinDist α) (x : ℕ → α) (t : ℕ) :
    stepReward (codeLen q x) t
      = ∑ a, (symCount x (t + 1) a : ℝ)
          * (infoContent (q t) a - infoContent (q (t + 1)) a) := by
  unfold stepReward codeLen
  rw [sum_range_eq_sum_symCount x (t + 1) (fun a => infoContent (q t) a),
    sum_range_eq_sum_symCount x (t + 1) (fun a => infoContent (q (t + 1)) a),
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

theorem stepReward_depends_only_on_counts (q : ℕ → FinDist α) (x x' : ℕ → α) (t : ℕ)
    (hcount : ∀ a, symCount x (t + 1) a = symCount x' (t + 1) a) :
    stepReward (codeLen q x) t = stepReward (codeLen q x') t := by
  rw [stepReward_eq_sum_counts, stepReward_eq_sum_counts]
  exact Finset.sum_congr rfl fun a _ => by rw [hcount a]

end Counts

section Regret

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem total_reward_le_static_regret_of_ac (q : ℕ → FinDist α) (x : ℕ → α) (n : ℕ)
    (hn : 0 < n) (hac : ∀ i, (q n).prob i = 0 → (empirical x n hn).prob i = 0) :
    totalProgress (codeLen q x) n
      ≤ ∑ t ∈ range n, infoContent (q t) (x t) - n * H (empirical x n hn) := by
  rw [total_reward_eq, codeLen_eq_mul_crossEntropy q x n n hn,
    crossEntropy_eq_H_add_kl_of_ac _ _ hac]
  have h3 := klDivD_nonneg_of_absolutelyContinuous _ _ hac
  have h4 : (0 : ℝ) ≤ n := by positivity
  nlinarith

theorem total_reward_eq_static_regret_iff_of_ac (q : ℕ → FinDist α) (x : ℕ → α) (n : ℕ)
    (hn : 0 < n) (hac : ∀ i, (q n).prob i = 0 → (empirical x n hn).prob i = 0) :
    totalProgress (codeLen q x) n
        = ∑ t ∈ range n, infoContent (q t) (x t) - n * H (empirical x n hn)
      ↔ empirical x n hn = q n := by
  rw [total_reward_eq, codeLen_eq_mul_crossEntropy q x n n hn,
    crossEntropy_eq_H_add_kl_of_ac _ _ hac, ← Bayes.klDivD_eq_zero_iff_of_ac _ _ hac]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  constructor
  · intro h
    have h2 : (n : ℝ) * klDivD (empirical x n hn) (q n) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hn'
  · intro h
    rw [h]
    ring

end Regret

noncomputable def biasCoin (p : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 1) : FinDist (Fin 2) where
  prob := ![p, 1 - p]
  nonneg := fun i => by fin_cases i <;> simp <;> linarith
  sum_one := by rw [Fin.sum_univ_two]; simp

def darkStream : ℕ → Fin 2 := Function.const ℕ 0

theorem darkStream_apply (i : ℕ) : darkStream i = 0 := rfl

def x01 : ℕ → Fin 2 := fun i => if i = 0 then 0 else 1

theorem stepReward_counts_matter :
    ∃ (q : ℕ → FinDist (Fin 2)) (x x' : ℕ → Fin 2),
      stepReward (codeLen q x) 0 ≠ stepReward (codeLen q x') 0 := by
  let q : ℕ → FinDist (Fin 2) := fun s => if s = 0 then biasCoin (1 / 2) (by norm_num) (by norm_num)
      else biasCoin (3 / 4) (by norm_num) (by norm_num)
  have p00 : (q 0).prob 0 = 1 / 2 := by simp [q, biasCoin]
  have p01 : (q 0).prob 1 = 1 / 2 := by simp [q, biasCoin]; norm_num
  have p10 : (q (0 + 1)).prob 0 = 3 / 4 := by simp [q, biasCoin]
  have p11 : (q (0 + 1)).prob 1 = 1 / 4 := by simp [q, biasCoin]; norm_num
  refine ⟨q, darkStream, fun _ => 1, ?_⟩
  change stepReward (codeLen q (fun _ => (0 : Fin 2))) 0 ≠ _
  rw [stepReward_const_data, stepReward_const_data, p00, p01, p10, p11]
  intro h
  push_cast at h
  have h1 : Real.log (3 / 4) = Real.log (1 / 4) := by linarith
  have h2 : (3 / 4 : ℝ) = 1 / 4 :=
    Real.log_injOn_pos (by norm_num : (0 : ℝ) < 3 / 4) (by norm_num : (0 : ℝ) < 1 / 4) h1
  norm_num at h2

lemma empirical_x01_one_zero : (empirical x01 1 one_pos).prob 0 = 1 := by
  have h : symCount x01 1 0 = 1 := by decide
  change (symCount x01 1 0 : ℝ) / ((1 : ℕ) : ℝ) = 1
  rw [h]; norm_num

lemma empirical_x01_one_one : (empirical x01 1 one_pos).prob 1 = 0 := by
  have h : symCount x01 1 1 = 0 := by decide
  change (symCount x01 1 1 : ℝ) / ((1 : ℕ) : ℝ) = 0
  rw [h]; norm_num

lemma empirical_x01_two (a : Fin 2) : (empirical x01 2 two_pos).prob a = 1 / 2 := by
  have h : symCount x01 2 a = 1 := by fin_cases a <;> decide
  change (symCount x01 2 a : ℝ) / ((2 : ℕ) : ℝ) = 1 / 2
  rw [h]; norm_num

theorem genuine_ml_identity_fails_at_first_seen_symbol :
    ∃ (q : ℕ → FinDist (Fin 2)) (x : ℕ → Fin 2) (t : ℕ) (ht : 0 < t),
      (∀ s (hs : 0 < s), q s = empirical x s hs) ∧ ¬ (∃ j < t, x j = x t) ∧
      stepReward (codeLen q x) t < 0 ∧
      stepReward (codeLen q x) t
        ≠ ((t : ℝ) + 1) * klDivD (empirical x (t + 1) t.succ_pos) (empirical x t ht) := by
  let q : ℕ → FinDist (Fin 2) := fun s =>
    if h : 0 < s then empirical x01 s h else empirical x01 1 one_pos
  have hq : ∀ s (hs : 0 < s), q s = empirical x01 s hs := fun s hs => by simp [q, hs]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hR : stepReward (codeLen q x01) 1 = -(2 * Real.log 2) := by
    unfold stepReward codeLen infoContent
    rw [hq 1 one_pos, hq (1 + 1) (Nat.succ_pos 1)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have e2 : ∀ a, (empirical x01 (1 + 1) (Nat.succ_pos 1)).prob a = 1 / 2 := empirical_x01_two
    rw [e2, e2]
    simp only [x01, if_true, show (1 : ℕ) ≠ 0 from one_ne_zero, if_false,
      empirical_x01_one_zero, empirical_x01_one_one]
    simp [Real.log_inv]
    ring
  have hK : klDivD (empirical x01 (1 + 1) (Nat.succ_pos 1)) (empirical x01 1 one_pos)
      = -(1 / 2 * Real.log 2) := by
    unfold klDivD
    rw [Fin.sum_univ_two, empirical_x01_two, empirical_x01_two, empirical_x01_one_zero,
      empirical_x01_one_one]
    simp [Real.log_inv]
  refine ⟨q, x01, 1, one_pos, hq, ?_, ?_, ?_⟩
  · rintro ⟨j, hj, hjx⟩
    have : j = 0 := by omega
    subst this
    simp [x01] at hjx
  · rw [hR]; linarith
  · rw [hR, hK]; intro h; push_cast at h; linarith

theorem static_regret_bound_fails_without_support :
    ∃ (q : ℕ → FinDist (Fin 2)) (x : ℕ → Fin 2) (n : ℕ) (hn : 0 < n),
      ∑ t ∈ range n, infoContent (q t) (x t) - n * H (empirical x n hn)
        < totalProgress (codeLen q x) n := by
  refine ⟨fun _ => biasCoin 1 (by norm_num) (by norm_num), x01, 2, two_pos, ?_⟩
  have hH : H (empirical x01 2 two_pos) = Real.log 2 := by
    unfold H; rw [Fin.sum_univ_two, empirical_x01_two, empirical_x01_two]
    simp [Real.negMulLog, Real.log_inv]; ring
  have hzero : totalProgress (codeLen (fun _ => biasCoin 1 (by norm_num) (by norm_num)) x01) 2
      = 0 :=
    CompressionProgress.constant_predictor_earns_zero _ (fun _ _ _ => rfl) 2
  rw [hH, hzero]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  simp [Finset.sum_range_succ, infoContent, biasCoin, x01]
  linarith

theorem static_regret_iff_fails_without_ac :
    ∃ (q : ℕ → FinDist (Fin 2)) (x : ℕ → Fin 2) (n : ℕ) (hn : 0 < n),
      totalProgress (codeLen q x) n
          = ∑ t ∈ range n, infoContent (q t) (x t) - n * H (empirical x n hn) ∧
        empirical x n hn ≠ q n := by
  let x : ℕ → Fin 2 := darkStream
  let q : ℕ → FinDist (Fin 2) := fun _ => biasCoin 0 (by norm_num) (by norm_num)
  have he0 : (empirical x 1 one_pos).prob 0 = 1 := by
    have h : symCount x 1 0 = 1 := by decide
    change (symCount x 1 0 : ℝ) / ((1 : ℕ) : ℝ) = 1
    rw [h]; norm_num
  have he1 : (empirical x 1 one_pos).prob 1 = 0 := by
    have h : symCount x 1 1 = 0 := by decide
    change (symCount x 1 1 : ℝ) / ((1 : ℕ) : ℝ) = 0
    rw [h]; norm_num
  refine ⟨q, x, 1, one_pos, ?_, ?_⟩
  · have hH : H (empirical x 1 one_pos) = 0 := by
      unfold H; rw [Fin.sum_univ_two, he0, he1]; simp
    have hzero : totalProgress (codeLen q x) 1 = 0 :=
      CompressionProgress.constant_predictor_earns_zero _ (fun _ _ _ => rfl) 1
    rw [hH, hzero]
    simp [q, x, darkStream_apply, infoContent, biasCoin]
  · intro h
    have := congrArg (fun d => d.prob 0) h
    simp only [he0] at this
    simp [q, biasCoin] at this

noncomputable def lateLearner : ℕ → FinDist (Fin 2) := fun t =>
  if t = 0 then biasCoin (1 / 8) (by norm_num) (by norm_num)
  else if t ≤ 9 then biasCoin (1 / 2) (by norm_num) (by norm_num)
  else biasCoin (3 / 4) (by norm_num) (by norm_num)

theorem per_symbol_gain_and_history_saving_disagree :
    (Real.log ((lateLearner 10).prob 0) - Real.log ((lateLearner 9).prob 0)
      < Real.log ((lateLearner 1).prob 0) - Real.log ((lateLearner 0).prob 0)) ∧
    stepReward (codeLen lateLearner (fun _ => (0 : Fin 2))) 0
      < stepReward (codeLen lateLearner (fun _ => (0 : Fin 2))) 9 := by
  have e0 : (lateLearner 0).prob 0 = 1 / 8 := by simp [lateLearner, biasCoin]
  have e1 : (lateLearner 1).prob 0 = 1 / 2 := by simp [lateLearner, biasCoin]
  have e9 : (lateLearner 9).prob 0 = 1 / 2 := by simp [lateLearner, biasCoin]
  have e10 : (lateLearner 10).prob 0 = 3 / 4 := by simp [lateLearner, biasCoin]
  have hA : Real.log (1 / 2 : ℝ) - Real.log (1 / 8) = Real.log 4 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have hB : Real.log (3 / 4 : ℝ) - Real.log (1 / 2) = Real.log (3 / 2) := by
    rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  have h32 : Real.log (3 / 2 : ℝ) < Real.log 4 :=
    Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 < 10 * Real.log (3 / 2 : ℝ) := by
    have : (10 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2 : ℝ) ^ 10) := by
      rw [Real.log_pow]; push_cast; ring
    rw [this]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [e0, e1, e9, e10, hA, hB]; exact h32
  · rw [stepReward_const_data, stepReward_const_data]
    have e1' : (lateLearner (0 + 1)).prob 0 = 1 / 2 := by simpa using e1
    have e10' : (lateLearner (9 + 1)).prob 0 = 3 / 4 := by simpa using e10
    rw [e1', e0, e10', e9, hA, hB]
    push_cast
    linarith

noncomputable def awayLearner : ℕ → FinDist (Fin 2) := fun t =>
  if t = 0 then biasCoin (1 / 2) (by norm_num) (by norm_num)
  else biasCoin (1 / 4) (by norm_num) (by norm_num)

theorem reward_negative_while_models_differ :
    stepReward (codeLen awayLearner (fun _ => (0 : Fin 2))) 0 < 0 ∧
      awayLearner 1 ≠ awayLearner 0 ∧ 0 < klDivD (awayLearner 1) (awayLearner 0) := by
  have e0 : (awayLearner 0).prob 0 = 1 / 2 := by simp [awayLearner, biasCoin]
  have e1 : (awayLearner (0 + 1)).prob 0 = 1 / 4 := by simp [awayLearner, biasCoin]
  refine ⟨?_, ?_, ?_⟩
  · rw [stepReward_const_data, e1, e0]
    have : Real.log ((1 : ℝ) / 4) < Real.log (1 / 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    push_cast; linarith
  · intro h
    have := congrArg (fun d => d.prob 0) h
    rw [e0] at this
    have e1' : (awayLearner 1).prob 0 = 1 / 4 := by simpa using e1
    rw [e1'] at this; norm_num at this
  · have f0 : (awayLearner 0).prob 1 = 1 / 2 := by simp [awayLearner, biasCoin]; norm_num
    have e1' : (awayLearner 1).prob 0 = 1 / 4 := by simp [awayLearner, biasCoin]
    have f1 : (awayLearner 1).prob 1 = 3 / 4 := by simp [awayLearner, biasCoin]; norm_num
    unfold klDivD
    rw [Fin.sum_univ_two, e0, f0, e1', f1]
    have h1 : Real.log ((1 / 4 : ℝ) / (1 / 2)) = - Real.log 2 := by
      rw [← Real.log_inv]; norm_num
    have h2 : Real.log ((3 / 4 : ℝ) / (1 / 2)) = Real.log (3 / 2) := by norm_num
    have h3 : Real.log 2 < 3 * Real.log (3 / 2) := by
      have : (3 : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2) ^ 3) := by
        rw [Real.log_pow]; norm_num
      rw [this]; exact Real.log_lt_log (by norm_num) (by norm_num)
    rw [h1, h2]; linarith

section Laplace

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

noncomputable def laplaceLearner (x : ℕ → α) (s : ℕ) : FinDist α where
  prob := fun a => ((symCount x s a : ℝ) + 1) / ((s : ℝ) + Fintype.card α)
  nonneg := fun a => by positivity
  sum_one := by
    have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
    have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    have h : (∑ a, (symCount x s a : ℝ)) = s := by exact_mod_cast sum_symCount x s
    rw [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact div_self (by linarith)

end Laplace

theorem laplaceLearner_dark_prob_zero (s : ℕ) :
    (laplaceLearner darkStream s).prob 0 = ((s : ℝ) + 1) / ((s : ℝ) + 2) := by
  have h : symCount darkStream s 0 = s := by
    simp [symCount, darkStream_apply]
  change ((symCount darkStream s 0 : ℝ) + 1) / ((s : ℝ) + Fintype.card (Fin 2)) = _
  rw [h, Fintype.card_fin]
  norm_num

theorem laplaceLearner_dark_prob_one (s : ℕ) :
    (laplaceLearner darkStream s).prob 1 = 1 / ((s : ℝ) + 2) := by
  have h : symCount darkStream s 1 = 0 := by
    simp [symCount, darkStream_apply]
  change ((symCount darkStream s 1 : ℝ) + 1) / ((s : ℝ) + Fintype.card (Fin 2)) = _
  rw [h, Fintype.card_fin]
  norm_num

noncomputable def lapLoss (s : ℕ) : ℝ := Real.log (((s : ℝ) + 2) / ((s : ℝ) + 1))

theorem infoContent_laplace_dark (s : ℕ) :
    infoContent (laplaceLearner darkStream s) 0 = lapLoss s := by
  unfold infoContent lapLoss
  rw [laplaceLearner_dark_prob_zero, ← Real.log_inv, inv_div]

noncomputable def darkCode : ℕ → ℕ → ℝ := codeLen (laplaceLearner darkStream) darkStream

theorem darkCode_eq (s t : ℕ) : darkCode s t = t * lapLoss s := by
  unfold darkCode codeLen
  simp only [darkStream_apply, infoContent_laplace_dark, Finset.sum_const, card_range, nsmul_eq_mul]

theorem lapLoss_eq (s : ℕ) : lapLoss s = Real.log ((s : ℝ) + 2) - Real.log ((s : ℝ) + 1) := by
  unfold lapLoss
  rw [Real.log_div (by positivity) (by positivity)]

theorem lapLoss_pos (s : ℕ) : 0 < lapLoss s := by
  unfold lapLoss
  apply Real.log_pos
  rw [lt_div_iff₀ (by positivity)]
  linarith

theorem lapLoss_strictAnti : StrictAnti lapLoss := by
  apply strictAnti_nat_of_succ_lt
  intro s
  unfold lapLoss
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg s
  apply Real.log_lt_log (by positivity)
  push_cast
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem dark_stepReward_eq (t : ℕ) :
    stepReward darkCode t = ((t : ℝ) + 1) * (lapLoss t - lapLoss (t + 1)) := by
  unfold stepReward
  rw [darkCode_eq, darkCode_eq]
  push_cast
  ring

theorem dark_real_reward_pos (t : ℕ) : 0 < stepReward darkCode t := by
  rw [dark_stepReward_eq]
  have h := lapLoss_strictAnti (Nat.lt_succ_self t)
  have ht : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  nlinarith

theorem dark_real_reward_le (t : ℕ) : stepReward darkCode t ≤ 1 / ((t : ℝ) + 3) := by
  rw [dark_stepReward_eq]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e : lapLoss t - lapLoss (t + 1)
      = Real.log ((((t : ℝ) + 2) / ((t : ℝ) + 1)) / ((((t : ℝ) + 1) + 2) / (((t : ℝ) + 1) + 1))) := by
    unfold lapLoss
    push_cast
    exact (Real.log_div (by positivity) (by positivity)).symm
  have hx : (((t : ℝ) + 2) / ((t : ℝ) + 1)) / ((((t : ℝ) + 1) + 2) / (((t : ℝ) + 1) + 1))
      = 1 + 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)) := by
    field_simp
    ring
  have hlog : lapLoss t - lapLoss (t + 1) ≤ 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)) := by
    rw [e, hx]
    have hpos : (0 : ℝ) < 1 + 1 / (((t : ℝ) + 1) * ((t : ℝ) + 3)) := by positivity
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hmul : ((t : ℝ) + 1) * (lapLoss t - lapLoss (t + 1))
      ≤ ((t : ℝ) + 1) * (1 / (((t : ℝ) + 1) * ((t : ℝ) + 3))) :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hsimp : ((t : ℝ) + 1) * (1 / (((t : ℝ) + 1) * ((t : ℝ) + 3))) = 1 / ((t : ℝ) + 3) := by
    field_simp
  linarith

theorem dark_real_reward_ge (t : ℕ) : ((t : ℝ) + 1) / ((t : ℝ) + 2) ^ 2 ≤ stepReward darkCode t := by
  rw [dark_stepReward_eq]
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have e : lapLoss t - lapLoss (t + 1)
      = Real.log ((((t : ℝ) + 2) / ((t : ℝ) + 1)) / ((((t : ℝ) + 1) + 2) / (((t : ℝ) + 1) + 1))) := by
    unfold lapLoss
    push_cast
    exact (Real.log_div (by positivity) (by positivity)).symm
  have hpos : (0 : ℝ) < (((t : ℝ) + 2) / ((t : ℝ) + 1)) / ((((t : ℝ) + 1) + 2) / (((t : ℝ) + 1) + 1)) := by
    positivity
  have h := Real.one_sub_inv_le_log_of_pos hpos
  have hx : 1 - ((((t : ℝ) + 2) / ((t : ℝ) + 1)) / ((((t : ℝ) + 1) + 2) / (((t : ℝ) + 1) + 1)))⁻¹
      = 1 / ((t : ℝ) + 2) ^ 2 := by
    field_simp
    ring
  rw [hx, ← e] at h
  have hmul := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ (t : ℝ) + 1 by positivity)
  have hs : ((t : ℝ) + 1) * (1 / ((t : ℝ) + 2) ^ 2) = ((t : ℝ) + 1) / ((t : ℝ) + 2) ^ 2 := by
    ring
  rw [hs] at hmul
  linarith

theorem dark_real_total (n : ℕ) :
    totalProgress darkCode n = Real.log ((n : ℝ) + 1) - (n : ℝ) * lapLoss n := by
  have h := total_reward_eq (laplaceLearner darkStream) darkStream n
  have hon : ∑ t ∈ range n, infoContent (laplaceLearner darkStream t) (darkStream t)
      = Real.log ((n : ℝ) + 1) := by
    simp only [darkStream_apply, infoContent_laplace_dark]
    have hs : ∀ t ∈ range n, lapLoss t
        = Real.log (((t + 1 : ℕ) : ℝ) + 1) - Real.log ((t : ℝ) + 1) := by
      intro t _
      rw [lapLoss_eq]
      push_cast
      ring_nf
    rw [Finset.sum_congr rfl hs, Finset.sum_range_sub (fun t : ℕ => Real.log ((t : ℝ) + 1)) n]
    simp
  change totalProgress (codeLen (laplaceLearner darkStream) darkStream) n = _
  rw [h, hon]
  change Real.log ((n : ℝ) + 1) - darkCode n n = _
  rw [darkCode_eq]

theorem dark_hindsight_le_one (n : ℕ) : (n : ℝ) * lapLoss n ≤ 1 := by
  unfold lapLoss
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpos : (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) := by positivity
  have h := Real.log_le_sub_one_of_pos hpos
  have e : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
    field_simp; ring
  rw [e] at h
  have h2 : (n : ℝ) * Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ (n : ℝ) * (1 / ((n : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left h hn
  have h3 : (n : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 1 := by
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  linarith

theorem dark_real_total_bracket (n : ℕ) :
    Real.log ((n : ℝ) + 1) - 1 ≤ totalProgress darkCode n
      ∧ totalProgress darkCode n ≤ Real.log ((n : ℝ) + 1) := by
  rw [dark_real_total]
  have h1 := dark_hindsight_le_one n
  have h2 : 0 ≤ (n : ℝ) * lapLoss n := mul_nonneg (Nat.cast_nonneg n) (lapLoss_pos n).le
  constructor <;> linarith

theorem dark_integer_bits_eq_two (t : ℕ) (ht : 3 ≤ t) :
    ⌈darkCode t (t + 1) / Real.log 2⌉₊ = 2 ∧ ⌈darkCode (t + 1) (t + 1) / Real.log 2⌉₊ = 2 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hl2u : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hl2l : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have htr : (3 : ℝ) ≤ t := by exact_mod_cast ht
  have hup : darkCode t (t + 1) ≤ 2 * (1 / 2 : ℝ) + (0.3 : ℝ) := by
    rw [darkCode_eq]
    have h1 := dark_hindsight_le_one t
    have h2 : lapLoss t ≤ 1 / ((t : ℝ) + 1) := by
      unfold lapLoss
      have hpos : (0 : ℝ) < ((t : ℝ) + 2) / ((t : ℝ) + 1) := by positivity
      have h := Real.log_le_sub_one_of_pos hpos
      have e : ((t : ℝ) + 2) / ((t : ℝ) + 1) - 1 = 1 / ((t : ℝ) + 1) := by field_simp; ring
      linarith
    have h3 : 1 / ((t : ℝ) + 1) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num); linarith
    push_cast
    nlinarith
  have hlo : Real.log 2 < darkCode (t + 1) (t + 1) := by
    rw [darkCode_eq]
    unfold lapLoss
    rcases Nat.eq_or_lt_of_le ht with h3 | h4
    · subst h3
      have : (((3 + 1 : ℕ) : ℝ)) * Real.log ((((3 + 1 : ℕ) : ℝ) + 2) / (((3 + 1 : ℕ) : ℝ) + 1))
          = Real.log (((6 : ℝ) / 5) ^ 4) := by
        rw [Real.log_pow]; norm_num
      rw [this]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    · have h4r : (4 : ℝ) ≤ t := by exact_mod_cast h4
      have hpos : (0 : ℝ) < ((((t + 1 : ℕ) : ℝ)) + 2) / ((((t + 1 : ℕ) : ℝ)) + 1) := by positivity
      have h := Real.one_sub_inv_le_log_of_pos hpos
      have hx : 1 - (((((t + 1 : ℕ) : ℝ)) + 2) / ((((t + 1 : ℕ) : ℝ)) + 1))⁻¹
          = 1 / ((t : ℝ) + 3) := by
        push_cast; field_simp; ring
      rw [hx] at h
      have hm := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ ((t + 1 : ℕ) : ℝ) by positivity)
      have hfrac : (5 : ℝ) / 7 ≤ ((t + 1 : ℕ) : ℝ) * (1 / ((t : ℝ) + 3)) := by
        push_cast
        rw [mul_one_div, div_le_div_iff₀ (by norm_num) (by positivity)]
        linarith
      linarith
  have hnew_le : darkCode (t + 1) (t + 1) ≤ darkCode t (t + 1) := by
    rw [darkCode_eq, darkCode_eq]
    exact mul_le_mul_of_nonneg_left (lapLoss_strictAnti (Nat.lt_succ_self t)).le (by positivity)
  have key : ∀ x : ℝ, Real.log 2 < x → x ≤ 1.3 → ⌈x / Real.log 2⌉₊ = 2 := by
    intro x hx1 hx2
    rw [Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [lt_div_iff₀ hl2]; push_cast; linarith
    · rw [div_le_iff₀ hl2]; push_cast; linarith
  exact ⟨key _ (lt_of_lt_of_le hlo hnew_le) (by linarith), key _ hlo (by linarith)⟩

theorem dark_integer_bits_zero (t : ℕ) (ht : 3 ≤ t) :
    stepReward (fun s u => (⌈darkCode s u / Real.log 2⌉₊ : ℤ)) t = 0 := by
  obtain ⟨h1, h2⟩ := dark_integer_bits_eq_two t ht
  unfold stepReward
  beta_reduce
  rw [h1, h2]
  simp

noncomputable def darkTwoPartCode (s t : ℕ) : ℝ := darkCode s t + Real.log ((s : ℝ) + 1)

theorem dark_two_part_net_neg (t : ℕ) : stepReward darkTwoPartCode t < 0 := by
  have hst : stepReward darkTwoPartCode t = stepReward darkCode t - lapLoss t := by
    unfold stepReward darkTwoPartCode
    rw [lapLoss_eq]
    push_cast
    ring_nf
  rw [hst]
  have h1 := dark_real_reward_le t
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have hpos : (0 : ℝ) < ((t : ℝ) + 2) / ((t : ℝ) + 1) := by positivity
  have h2 := Real.one_sub_inv_le_log_of_pos hpos
  have hx : 1 - (((t : ℝ) + 2) / ((t : ℝ) + 1))⁻¹ = 1 / ((t : ℝ) + 2) := by
    field_simp; ring
  rw [hx] at h2
  have h3 : 1 / ((t : ℝ) + 3) < 1 / ((t : ℝ) + 2) := by
    apply one_div_lt_one_div_of_lt (by positivity); linarith
  unfold lapLoss
  linarith

theorem dark_two_part_total (n : ℕ) :
    totalProgress darkTwoPartCode n = -((n : ℝ) * lapLoss n)
      ∧ -1 ≤ totalProgress darkTwoPartCode n ∧ totalProgress darkTwoPartCode n ≤ 0 := by
  have hsplit : totalProgress darkTwoPartCode n
      = totalProgress darkCode n - Real.log ((n : ℝ) + 1) := by
    unfold totalProgress stepReward darkTwoPartCode
    have e : ∀ t ∈ range n,
        darkCode t (t + 1) + Real.log ((t : ℝ) + 1)
          - (darkCode (t + 1) (t + 1) + Real.log (((t + 1 : ℕ) : ℝ) + 1))
        = (darkCode t (t + 1) - darkCode (t + 1) (t + 1))
          + (Real.log ((t : ℝ) + 1) - Real.log (((t + 1 : ℕ) : ℝ) + 1)) :=
      fun t _ => by ring
    rw [Finset.sum_congr rfl e, Finset.sum_add_distrib,
      Finset.sum_range_sub' (fun t : ℕ => Real.log ((t : ℝ) + 1)) n]
    simp only [Nat.cast_zero, zero_add, Real.log_one, zero_sub]
    ring
  have h := dark_real_total n
  have h1 := dark_hindsight_le_one n
  have h2 : 0 ≤ (n : ℝ) * lapLoss n := mul_nonneg (Nat.cast_nonneg n) (lapLoss_pos n).le
  rw [hsplit, h]
  refine ⟨by ring, by linarith, by linarith⟩

theorem laplace_joke_real_progress_pos (t : ℕ) :
    0 < stepReward (fun s (_ : ℕ) => darkCode s 1) t := by
  unfold stepReward
  simp only [darkCode_eq, Nat.cast_one, one_mul]
  have := lapLoss_strictAnti (Nat.lt_succ_self t)
  linarith

theorem laplace_joke_real_total (n : ℕ) :
    totalProgress (fun s (_ : ℕ) => darkCode s 1) n = Real.log 2 - lapLoss n
      ∧ totalProgress (fun s (_ : ℕ) => darkCode s 1) n < Real.log 2 := by
  have h0 : lapLoss 0 = Real.log 2 := by unfold lapLoss; norm_num
  have h := totalProgress_fixed_data (fun s => darkCode s 1) n
  simp only [darkCode_eq, Nat.cast_one, one_mul] at h ⊢
  rw [h, h0]
  exact ⟨rfl, by linarith [lapLoss_pos n]⟩

theorem laplace_joke_whole_bit_reward_zero (t : ℕ) :
    ⌈darkCode t 1 / Real.log 2⌉₊ = 1
      ∧ stepReward (fun s (_ : ℕ) => (⌈darkCode s 1 / Real.log 2⌉₊ : ℤ)) t = 0 := by
  have hl2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : lapLoss 0 = Real.log 2 := by unfold lapLoss; norm_num
  have hone : ∀ s, ⌈darkCode s 1 / Real.log 2⌉₊ = 1 := by
    intro s
    have hle : lapLoss s ≤ Real.log 2 := by
      rw [← h0]; exact lapLoss_strictAnti.antitone (Nat.zero_le s)
    rw [darkCode_eq, Nat.cast_one, one_mul, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · simpa using div_pos (lapLoss_pos s) hl2
    · rw [div_le_iff₀ hl2]; simpa using hle
  refine ⟨hone t, ?_⟩
  unfold stepReward
  beta_reduce
  rw [hone t, hone (t + 1)]
  simp

theorem card_strict_descents_add_le (L : ℕ → ℕ) (hL : Antitone L) (n : ℕ) :
    ((range n).filter (fun t => L (t + 1) < L t)).card + L n ≤ L 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : L (n + 1) ≤ L n := hL (Nat.le_succ n)
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [card_insert_of_notMem (by simp)]
      omega
    · omega

theorem nat_code_eventually_constant (L : ℕ → ℕ) (hL : Antitone L) :
    ∃ T, ∀ t, T ≤ t → L (t + 1) = L t := by
  obtain ⟨T, hT⟩ := Nat.sInf_mem (Set.range_nonempty L)
  refine ⟨T, fun t ht => ?_⟩
  have h1 : L (t + 1) ≤ L T := hL (by omega)
  have h2 : L t ≤ L T := hL ht
  have h3 : L T ≤ L (t + 1) := by rw [hT]; exact Nat.sInf_le ⟨t + 1, rfl⟩
  have h4 : L T ≤ L t := by rw [hT]; exact Nat.sInf_le ⟨t, rfl⟩
  omega

theorem card_strict_descents_needs_antitone :
    ¬ (∀ (f : ℕ → ℕ) (n : ℕ),
        ((range n).filter (fun s => f (s + 1) < f s)).card + f n ≤ f 0) := by
  intro h
  have := h (fun s => if s % 2 = 0 then 1 else 0) 4
  revert this
  decide

theorem laplace_reward_ne_history_times_kl_new_old :
    stepReward darkCode 0
      ≠ ((0 : ℕ) + 1 : ℝ) * klDivD (laplaceLearner darkStream 1) (laplaceLearner darkStream 0) := by
  have e0 : (laplaceLearner darkStream 0).prob 0 = 1 / 2 := by
    rw [laplaceLearner_dark_prob_zero]; norm_num
  have e1 : (laplaceLearner darkStream 1).prob 0 = 2 / 3 := by
    rw [laplaceLearner_dark_prob_zero]; norm_num
  have f0 : (laplaceLearner darkStream 0).prob 1 = 1 / 2 := by
    rw [laplaceLearner_dark_prob_one]; norm_num
  have f1 : (laplaceLearner darkStream 1).prob 1 = 1 / 3 := by
    rw [laplaceLearner_dark_prob_one]; norm_num
  have l0 : lapLoss 0 = Real.log 2 := by unfold lapLoss; norm_num
  have l1 : lapLoss (0 + 1) = Real.log (3 / 2) := by unfold lapLoss; norm_num
  have hR : stepReward darkCode 0 = Real.log (4 / 3) := by
    rw [dark_stepReward_eq, l1, l0, ← Real.log_div (by norm_num) (by norm_num)]
    norm_num
  have hK : klDivD (laplaceLearner darkStream 1) (laplaceLearner darkStream 0)
      = 2 / 3 * Real.log (4 / 3) + 1 / 3 * Real.log (2 / 3) := by
    unfold klDivD
    rw [Fin.sum_univ_two, e1, e0, f1, f0]
    norm_num
  rw [hR, hK]
  have hp : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hn : Real.log (2 / 3) < 0 := Real.log_neg (by norm_num) (by norm_num)
  intro h
  norm_num at h
  linarith

example (q : ℕ → FinDist (Fin 2)) (hml : ∀ s (hs : 0 < s), q s = empirical x01 s hs) :
    stepReward (codeLen q x01) 2
      = (((2 : ℕ) : ℝ) + 1) * klDivD (empirical x01 (2 + 1) (Nat.succ_pos 2))
          (empirical x01 2 two_pos) :=
  (stepReward_genuine_ml q x01 2 two_pos hml ⟨1, by norm_num, by decide⟩).1

example (q : ℕ → FinDist (Fin 2)) :
    stepReward (codeLen q (fun i => if i = 0 then 0 else 1)) 1
      = stepReward (codeLen q (fun i => if i = 0 then 1 else 0)) 1 :=
  stepReward_depends_only_on_counts q _ _ 1 (fun a => by fin_cases a <;> decide)

example : 1 / 4 ≤ stepReward darkCode 0 ∧ stepReward darkCode 0 ≤ 1 / 3 :=
  ⟨le_trans (by norm_num) (dark_real_reward_ge 0), le_trans (dark_real_reward_le 0) (by norm_num)⟩

example : stepReward (fun s u => (⌈darkCode s u / Real.log 2⌉₊ : ℤ)) 3 = 0 :=
  dark_integer_bits_zero 3 le_rfl

example : stepReward (fun s u => (⌈darkCode s u / Real.log 2⌉₊ : ℤ)) 1 = 1 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : lapLoss 1 = Real.log (3 / 2) := by unfold lapLoss; norm_num
  have l2 : lapLoss (1 + 1) = Real.log (4 / 3) := by unfold lapLoss; norm_num
  have two : Real.log ((2 : ℝ) ^ 2) = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have a : ⌈darkCode 1 (1 + 1) / Real.log 2⌉₊ = 2 := by
    rw [darkCode_eq, l1, Nat.ceil_eq_iff (by norm_num)]
    have e : ((1 + 1 : ℕ) : ℝ) * Real.log (3 / 2) = Real.log ((3 / 2) ^ 2) := by
      rw [Real.log_pow]
    have hx1 : Real.log 2 < Real.log ((3 / 2 : ℝ) ^ 2) :=
      Real.log_lt_log (by norm_num) (by norm_num)
    have hx2 : Real.log ((3 / 2 : ℝ) ^ 2) ≤ 2 * Real.log 2 := by
      rw [← two]; exact Real.log_le_log (by norm_num) (by norm_num)
    rw [e]
    constructor
    · rw [lt_div_iff₀ hl2]; push_cast; linarith
    · rw [div_le_iff₀ hl2]; push_cast; linarith
  have b : ⌈darkCode (1 + 1) (1 + 1) / Real.log 2⌉₊ = 1 := by
    rw [darkCode_eq, l2, Nat.ceil_eq_iff (by norm_num)]
    have e : ((1 + 1 : ℕ) : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3) ^ 2) := by
      rw [Real.log_pow]
    have hx1 : 0 < Real.log ((4 / 3 : ℝ) ^ 2) := Real.log_pos (by norm_num)
    have hx2 : Real.log ((4 / 3 : ℝ) ^ 2) ≤ Real.log 2 :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [e]
    constructor
    · rw [lt_div_iff₀ hl2]; push_cast; linarith
    · rw [div_le_iff₀ hl2]; push_cast; linarith
  unfold stepReward
  beta_reduce
  rw [a, b]
  norm_num

example : -1 ≤ totalProgress darkTwoPartCode 3 ∧ totalProgress darkTwoPartCode 3 ≤ 0 :=
  (dark_two_part_total 3).2

end PhysProof.InformationTheory.PrequentialProgress

namespace PhysProof.InformationTheory.PrequentialProgress
assert_no_sorry sum_symCount
assert_no_sorry sum_range_eq_sum_symCount
assert_no_sorry codeLen_zero_length
assert_no_sorry marginalCost_codeLen
assert_no_sorry total_reward_eq
assert_no_sorry stepReward_const_data
assert_no_sorry codeLen_eq_mul_crossEntropy
assert_no_sorry stepReward_eq_crossEntropy_drop
assert_no_sorry crossEntropy_eq_H_add_kl_of_ac
assert_no_sorry stepReward_eq_kl_drop_of_ac
assert_no_sorry stepReward_eq_mul_kl_of_new_model_empirical
assert_no_sorry stepReward_genuine_ml
assert_no_sorry stepReward_eq_sum_counts
assert_no_sorry stepReward_depends_only_on_counts
assert_no_sorry total_reward_le_static_regret_of_ac
assert_no_sorry total_reward_eq_static_regret_iff_of_ac
assert_no_sorry darkStream_apply
assert_no_sorry stepReward_counts_matter
assert_no_sorry empirical_x01_one_zero
assert_no_sorry empirical_x01_one_one
assert_no_sorry empirical_x01_two
assert_no_sorry genuine_ml_identity_fails_at_first_seen_symbol
assert_no_sorry static_regret_bound_fails_without_support
assert_no_sorry static_regret_iff_fails_without_ac
assert_no_sorry per_symbol_gain_and_history_saving_disagree
assert_no_sorry reward_negative_while_models_differ
assert_no_sorry laplaceLearner_dark_prob_zero
assert_no_sorry laplaceLearner_dark_prob_one
assert_no_sorry infoContent_laplace_dark
assert_no_sorry darkCode_eq
assert_no_sorry lapLoss_eq
assert_no_sorry lapLoss_pos
assert_no_sorry lapLoss_strictAnti
assert_no_sorry dark_stepReward_eq
assert_no_sorry dark_real_reward_pos
assert_no_sorry dark_real_reward_le
assert_no_sorry dark_real_reward_ge
assert_no_sorry dark_real_total
assert_no_sorry dark_hindsight_le_one
assert_no_sorry dark_real_total_bracket
assert_no_sorry dark_integer_bits_eq_two
assert_no_sorry dark_integer_bits_zero
assert_no_sorry dark_two_part_net_neg
assert_no_sorry dark_two_part_total
assert_no_sorry laplace_joke_real_progress_pos
assert_no_sorry laplace_joke_real_total
assert_no_sorry laplace_joke_whole_bit_reward_zero
assert_no_sorry card_strict_descents_add_le
assert_no_sorry nat_code_eventually_constant
assert_no_sorry card_strict_descents_needs_antitone
assert_no_sorry laplace_reward_ne_history_times_kl_new_old
assert_pure_kernel sum_symCount
assert_pure_kernel sum_range_eq_sum_symCount
assert_pure_kernel codeLen_zero_length
assert_pure_kernel marginalCost_codeLen
assert_pure_kernel total_reward_eq
assert_pure_kernel stepReward_const_data
assert_pure_kernel codeLen_eq_mul_crossEntropy
assert_pure_kernel stepReward_eq_crossEntropy_drop
assert_pure_kernel crossEntropy_eq_H_add_kl_of_ac
assert_pure_kernel stepReward_eq_kl_drop_of_ac
assert_pure_kernel stepReward_eq_mul_kl_of_new_model_empirical
assert_pure_kernel stepReward_genuine_ml
assert_pure_kernel stepReward_eq_sum_counts
assert_pure_kernel stepReward_depends_only_on_counts
assert_pure_kernel total_reward_le_static_regret_of_ac
assert_pure_kernel total_reward_eq_static_regret_iff_of_ac
assert_pure_kernel darkStream_apply
assert_pure_kernel stepReward_counts_matter
assert_pure_kernel empirical_x01_one_zero
assert_pure_kernel empirical_x01_one_one
assert_pure_kernel empirical_x01_two
assert_pure_kernel genuine_ml_identity_fails_at_first_seen_symbol
assert_pure_kernel static_regret_bound_fails_without_support
assert_pure_kernel static_regret_iff_fails_without_ac
assert_pure_kernel per_symbol_gain_and_history_saving_disagree
assert_pure_kernel reward_negative_while_models_differ
assert_pure_kernel laplaceLearner_dark_prob_zero
assert_pure_kernel laplaceLearner_dark_prob_one
assert_pure_kernel infoContent_laplace_dark
assert_pure_kernel darkCode_eq
assert_pure_kernel lapLoss_eq
assert_pure_kernel lapLoss_pos
assert_pure_kernel lapLoss_strictAnti
assert_pure_kernel dark_stepReward_eq
assert_pure_kernel dark_real_reward_pos
assert_pure_kernel dark_real_reward_le
assert_pure_kernel dark_real_reward_ge
assert_pure_kernel dark_real_total
assert_pure_kernel dark_hindsight_le_one
assert_pure_kernel dark_real_total_bracket
assert_pure_kernel dark_integer_bits_eq_two
assert_pure_kernel dark_integer_bits_zero
assert_pure_kernel dark_two_part_net_neg
assert_pure_kernel dark_two_part_total
assert_pure_kernel laplace_joke_real_progress_pos
assert_pure_kernel laplace_joke_real_total
assert_pure_kernel laplace_joke_whole_bit_reward_zero
assert_pure_kernel card_strict_descents_add_le
assert_pure_kernel nat_code_eventually_constant
assert_pure_kernel card_strict_descents_needs_antitone
assert_pure_kernel laplace_reward_ne_history_times_kl_new_old
end PhysProof.InformationTheory.PrequentialProgress
