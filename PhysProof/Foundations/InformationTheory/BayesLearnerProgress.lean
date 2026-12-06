import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.BayesMixture
import PhysProof.Foundations.InformationTheory.PrequentialProgress

/-! Bayes Learner Progress (mixture code minus final plug-in code) — Compression-progress reward of the Bayes plug-in learner over a finite class of i.i.d. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.BayesLearnerProgress

open Real Finset
open scoped BigOperators
open PhysProof.InformationTheory.CompressionProgress (stepReward totalProgress)
open PhysProof.InformationTheory.PrequentialProgress
  (symCount empirical codeLen total_reward_eq codeLen_eq_mul_crossEntropy biasCoin)

section Learner

variable {α Θ : Type*} [Fintype α] [Fintype Θ]

noncomputable def lik (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ) (n : ℕ) : ℝ :=
  ∏ i ∈ range n, (k θ).prob (x i)

noncomputable def seqEvidence (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (n : ℕ) : ℝ :=
  ∑ θ, w.prob θ * lik k x θ n

omit [Fintype Θ] in
theorem lik_nonneg (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ) (n : ℕ) : 0 ≤ lik k x θ n :=
  Finset.prod_nonneg fun _ _ => (k θ).nonneg _

omit [Fintype Θ] in
theorem lik_pos (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ) (n : ℕ)
    (hk : ∀ a, 0 < (k θ).prob a) : 0 < lik k x θ n :=
  Finset.prod_pos fun _ _ => hk _

omit [Fintype Θ] in
theorem lik_succ (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ) (n : ℕ) :
    lik k x θ (n + 1) = lik k x θ n * (k θ).prob (x n) :=
  Finset.prod_range_succ _ _

omit [Fintype Θ] in
theorem lik_factor_pos (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ) (n : ℕ)
    (h : 0 < lik k x θ n) (i : ℕ) (hi : i < n) : 0 < (k θ).prob (x i) :=
  lt_of_le_of_ne ((k θ).nonneg _)
    (Ne.symm ((Finset.prod_ne_zero_iff.mp h.ne') i (Finset.mem_range.mpr hi)))

theorem seqEvidence_ge (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ) (n : ℕ) :
    w.prob θ * lik k x θ n ≤ seqEvidence w k x n :=
  Finset.single_le_sum (f := fun θ' => w.prob θ' * lik k x θ' n)
    (fun θ' _ => mul_nonneg (w.nonneg _) (lik_nonneg k x θ' n)) (Finset.mem_univ θ)

theorem seqEvidence_pos_of_full_support (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (θ : Θ) (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) :
    ∀ n, 0 < seqEvidence w k x n := fun n =>
  lt_of_lt_of_le (mul_pos hw (lik_pos k x θ n hk)) (seqEvidence_ge w k x θ n)

theorem seqEvidence_zero (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) :
    seqEvidence w k x 0 = 1 := by
  simp [seqEvidence, lik, w.sum_one]

noncomputable def bayesPred (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (t : ℕ)
    (h : 0 < seqEvidence w k x t) : FinDist α where
  prob := fun a => (∑ θ, w.prob θ * lik k x θ t * (k θ).prob a) / seqEvidence w k x t
  nonneg := fun _ => div_nonneg
    (Finset.sum_nonneg fun θ _ =>
      mul_nonneg (mul_nonneg (w.nonneg _) (lik_nonneg k x θ t)) ((k θ).nonneg _)) h.le
  sum_one := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ θ ∈ (Finset.univ : Finset Θ),
        ∑ a, w.prob θ * lik k x θ t * (k θ).prob a = w.prob θ * lik k x θ t := by
      intro θ _
      rw [← Finset.mul_sum, (k θ).sum_one, mul_one]
    rw [Finset.sum_congr rfl this]
    exact div_self h.ne'

noncomputable def bayesLearner (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) : ℕ → FinDist α :=
  fun t => bayesPred w k x t (hev t)

noncomputable def postWeight (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ)
    (n : ℕ) : ℝ :=
  w.prob θ * lik k x θ n / seqEvidence w k x n

noncomputable def seqPosterior (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (n : ℕ)
    (h : 0 < seqEvidence w k x n) : FinDist Θ where
  prob := fun θ => postWeight w k x θ n
  nonneg := fun θ => div_nonneg (mul_nonneg (w.nonneg _) (lik_nonneg k x θ n)) h.le
  sum_one := by
    unfold postWeight
    rw [← Finset.sum_div]
    exact div_self h.ne'

end Learner

section Bridge

variable {α Θ : Type*} [Fintype α] [Fintype Θ]

theorem seqPosterior_zero (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (h : 0 < seqEvidence w k x 0) : seqPosterior w k x 0 h = w := by
  refine FinDist.ext fun θ => ?_
  change postWeight w k x θ 0 = w.prob θ
  simp [postWeight, seqEvidence_zero, lik]

theorem bayesPred_prob_eq_evidence (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (t : ℕ)
    (h : 0 < seqEvidence w k x t) (a : α) :
    (bayesPred w k x t h).prob a = Bayes.evidence (seqPosterior w k x t h) k a := by
  change (∑ θ, w.prob θ * lik k x θ t * (k θ).prob a) / seqEvidence w k x t
    = ∑ θ, postWeight w k x θ t * (k θ).prob a
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun θ _ => ?_
  unfold postWeight
  ring

theorem evidence_seqPosterior (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (t : ℕ)
    (h : 0 < seqEvidence w k x t) :
    Bayes.evidence (seqPosterior w k x t h) k (x t)
      = seqEvidence w k x (t + 1) / seqEvidence w k x t := by
  change ∑ θ, postWeight w k x θ t * (k θ).prob (x t) = _
  have hterm : ∀ θ ∈ (Finset.univ : Finset Θ),
      postWeight w k x θ t * (k θ).prob (x t)
        = w.prob θ * lik k x θ (t + 1) / seqEvidence w k x t := by
    intro θ _
    unfold postWeight
    rw [lik_succ]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div]
  rfl

theorem evidence_seqPosterior_pos (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (t : ℕ)
    (h0 : 0 < seqEvidence w k x t) (h1 : 0 < seqEvidence w k x (t + 1)) :
    0 < Bayes.evidence (seqPosterior w k x t h0) k (x t) := by
  rw [evidence_seqPosterior]
  exact div_pos h1 h0

theorem seqPosterior_succ_eq_bayesUpdate (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (t : ℕ) (h0 : 0 < seqEvidence w k x t) (h1 : 0 < seqEvidence w k x (t + 1))
    (hE : 0 < Bayes.evidence (seqPosterior w k x t h0) k (x t)) :
    seqPosterior w k x (t + 1) h1 = Bayes.bayesUpdate (seqPosterior w k x t h0) k (x t) hE := by
  refine FinDist.ext fun θ => ?_
  change postWeight w k x θ (t + 1)
    = postWeight w k x θ t * (k θ).prob (x t) / Bayes.evidence (seqPosterior w k x t h0) k (x t)
  rw [evidence_seqPosterior]
  unfold postWeight
  rw [lik_succ]
  field_simp

theorem infoGain_seqPosterior_eq_klDivD_succ (w : FinDist Θ) (k : Θ → FinDist α)
    (x : ℕ → α) (t : ℕ) (h0 : 0 < seqEvidence w k x t) (h1 : 0 < seqEvidence w k x (t + 1))
    (hE : 0 < Bayes.evidence (seqPosterior w k x t h0) k (x t)) :
    Bayes.infoGain (seqPosterior w k x t h0) k (x t) hE
      = klDivD (seqPosterior w k x (t + 1) h1) (seqPosterior w k x t h0) := by
  rw [seqPosterior_succ_eq_bayesUpdate w k x t h0 h1 hE]
  rfl

end Bridge

section Online

variable {α Θ : Type*} [Fintype α] [Fintype Θ]

theorem infoContent_bayesLearner (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (t : ℕ) :
    infoContent (bayesLearner w k x hev t) (x t)
      = Real.log (seqEvidence w k x t) - Real.log (seqEvidence w k x (t + 1)) := by
  have hnum : ∑ θ, w.prob θ * lik k x θ t * (k θ).prob (x t) = seqEvidence w k x (t + 1) := by
    unfold seqEvidence
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [lik_succ]
    ring
  change - Real.log ((∑ θ, w.prob θ * lik k x θ t * (k θ).prob (x t))
      / seqEvidence w k x t) = _
  rw [hnum, Real.log_div (hev (t + 1)).ne' (hev t).ne']
  ring

theorem online_codeLen_bayesLearner (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (n : ℕ) :
    ∑ t ∈ range n, infoContent (bayesLearner w k x hev t) (x t)
      = - Real.log (seqEvidence w k x n) := by
  induction n with
  | zero => simp [seqEvidence_zero]
  | succ n ih => rw [sum_range_succ, ih, infoContent_bayesLearner]; ring

theorem online_codeLen_bayesLearner_le (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) :
    ∑ t ∈ range n, infoContent (bayesLearner w k x hev t) (x t)
      ≤ ∑ t ∈ range n, infoContent (k θ) (x t) + (- Real.log (w.prob θ)) := by
  rw [online_codeLen_bayesLearner]
  have hl := lik_pos k x θ n hk
  have hlog := Real.log_le_log (mul_pos hw hl) (seqEvidence_ge w k x θ n)
  rw [Real.log_mul hw.ne' hl.ne'] at hlog
  have hprod : Real.log (lik k x θ n) = ∑ i ∈ range n, Real.log ((k θ).prob (x i)) := by
    unfold lik
    exact Real.log_prod (fun i _ => (hk (x i)).ne')
  have hsum : ∑ t ∈ range n, infoContent (k θ) (x t)
      = - ∑ i ∈ range n, Real.log ((k θ).prob (x i)) := by
    unfold infoContent; rw [Finset.sum_neg_distrib]
  rw [hsum, ← hprod]
  linarith

end Online

section Headline

variable {α Θ : Type*} [Fintype α] [Fintype Θ]

theorem bayes_total_reward_eq (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (n : ℕ) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n
      = - Real.log (seqEvidence w k x n) - codeLen (bayesLearner w k x hev) x n n := by
  rw [total_reward_eq, online_codeLen_bayesLearner]

theorem bayes_rule_log_form (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (θ : Θ)
    (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) :
    (Real.log (postWeight w k x θ n) - Real.log (w.prob θ))
        + ∑ i ∈ range n, infoContent (k θ) (x i)
      = - Real.log (seqEvidence w k x n) := by
  have hl := lik_pos k x θ n hk
  have hev := seqEvidence_pos_of_full_support w k x θ hw hk n
  have hprod : Real.log (lik k x θ n) = ∑ i ∈ range n, Real.log ((k θ).prob (x i)) := by
    unfold lik
    exact Real.log_prod (fun i _ => (hk (x i)).ne')
  have hsum : ∑ i ∈ range n, infoContent (k θ) (x i)
      = - ∑ i ∈ range n, Real.log ((k θ).prob (x i)) := by
    unfold infoContent; rw [Finset.sum_neg_distrib]
  unfold postWeight
  rw [hsum, ← hprod, Real.log_div (mul_pos hw hl).ne' hev.ne', Real.log_mul hw.ne' hl.ne']
  ring

theorem bayes_total_reward_theta_split (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n
      = (Real.log (postWeight w k x θ n) - Real.log (w.prob θ))
        + (∑ i ∈ range n, infoContent (k θ) (x i) - codeLen (bayesLearner w k x hev) x n n) := by
  have h1 := bayes_total_reward_eq w k x hev n
  have h2 := bayes_rule_log_form w k x θ hw hk n
  linarith

end Headline

theorem weighted_log_le_log_sum {ι : Type*} [Fintype ι] (p y : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hy : ∀ i, 0 < p i → 0 < y i) :
    ∑ i, p i * Real.log (y i) ≤ Real.log (∑ i, p i * y i) := by
  classical
  have hne : ∀ i, p i ≠ 0 → 0 < p i := fun i h => lt_of_le_of_ne (hp i) (Ne.symm h)
  have e1 : ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), p i = 1 := by
    rw [Finset.sum_filter_of_ne (fun i _ h => hne i h)]; exact hs
  have e2 : ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), p i * Real.log (y i)
      = ∑ i, p i * Real.log (y i) :=
    Finset.sum_filter_of_ne (fun i _ h => hne i (left_ne_zero_of_mul h))
  have e3 : ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), p i * y i = ∑ i, p i * y i :=
    Finset.sum_filter_of_ne (fun i _ h => hne i (left_ne_zero_of_mul h))
  have := strictConcaveOn_log_Ioi.concaveOn.le_map_sum
    (t := Finset.univ.filter (fun i => 0 < p i)) (w := p) (p := y)
    (fun i _ => hp i) e1 (fun i hi => hy i (Finset.mem_filter.mp hi).2)
  simp only [smul_eq_mul] at this
  rw [e2, e3] at this
  exact this

section Lower

variable {α Θ : Type*} [Fintype α] [Fintype Θ]

theorem netInfoGain_le_total_reward (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (n : ℕ) :
    klDivD (seqPosterior w k x n (hev n)) w
      ≤ totalProgress (codeLen (bayesLearner w k x hev) x) n := by
  rw [total_reward_eq, online_codeLen_bayesLearner]
  have hevn := hev n
  have hpostpos : ∀ θ', 0 < postWeight w k x θ' n → 0 < lik k x θ' n := by
    intro θ' h
    refine lt_of_le_of_ne (lik_nonneg k x θ' n) (Ne.symm ?_)
    intro h0
    unfold postWeight at h
    rw [h0] at h
    simp at h
  have hKL : klDivD (seqPosterior w k x n hevn) w
      = ∑ θ', postWeight w k x θ' n * Real.log (lik k x θ' n)
        - Real.log (seqEvidence w k x n) := by
    unfold klDivD
    have hterm : ∀ θ' ∈ (Finset.univ : Finset Θ),
        (seqPosterior w k x n hevn).prob θ'
            * Real.log ((seqPosterior w k x n hevn).prob θ' / w.prob θ')
          = postWeight w k x θ' n * Real.log (lik k x θ' n)
            - postWeight w k x θ' n * Real.log (seqEvidence w k x n) := by
      intro θ' _
      change postWeight w k x θ' n * Real.log (postWeight w k x θ' n / w.prob θ') = _
      rcases (w.nonneg θ').eq_or_lt with h0 | _
      · have hz : postWeight w k x θ' n = 0 := by
          unfold postWeight; rw [← h0]; simp
        rw [hz]; simp
      · rcases (lik_nonneg k x θ' n).eq_or_lt with hl0 | hl
        · have hz : postWeight w k x θ' n = 0 := by
            unfold postWeight; rw [← hl0]; simp
          rw [hz]; simp
        · have hq : postWeight w k x θ' n / w.prob θ'
              = lik k x θ' n / seqEvidence w k x n := by
            unfold postWeight; field_simp
          rw [hq, Real.log_div hl.ne' hevn.ne']
          ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
    have hs : ∑ θ', postWeight w k x θ' n = 1 := (seqPosterior w k x n hevn).sum_one
    rw [hs, one_mul]
  have hpred : ∀ a, (bayesLearner w k x hev n).prob a
      = ∑ θ', postWeight w k x θ' n * (k θ').prob a := by
    intro a
    change (∑ θ', w.prob θ' * lik k x θ' n * (k θ').prob a) / seqEvidence w k x n = _
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    unfold postWeight; ring
  have hJ : ∀ i, i < n → ∑ θ', postWeight w k x θ' n * Real.log ((k θ').prob (x i))
      ≤ Real.log ((bayesLearner w k x hev n).prob (x i)) := by
    intro i hi
    rw [hpred (x i)]
    exact weighted_log_le_log_sum _ _ (fun θ' => (seqPosterior w k x n hevn).nonneg θ')
      (seqPosterior w k x n hevn).sum_one
      (fun θ' h => lik_factor_pos k x θ' n (hpostpos θ' h) i hi)
  have hswap : ∑ θ', postWeight w k x θ' n * Real.log (lik k x θ' n)
      = ∑ i ∈ range n, ∑ θ', postWeight w k x θ' n * Real.log ((k θ').prob (x i)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ' _ => ?_
    rcases ((seqPosterior w k x n hevn).nonneg θ').eq_or_lt with h0 | hpos
    · have hz : postWeight w k x θ' n = 0 := h0.symm
      rw [hz]; simp
    · have hl := hpostpos θ' hpos
      have : Real.log (lik k x θ' n) = ∑ i ∈ range n, Real.log ((k θ').prob (x i)) := by
        unfold lik
        exact Real.log_prod
          (fun i hi => (lik_factor_pos k x θ' n hl i (Finset.mem_range.mp hi)).ne')
      rw [this, Finset.mul_sum]
  have hcode : codeLen (bayesLearner w k x hev) x n n
      = - ∑ i ∈ range n, Real.log ((bayesLearner w k x hev n).prob (x i)) := by
    unfold codeLen infoContent; rw [Finset.sum_neg_distrib]
  have hle : ∑ θ', postWeight w k x θ' n * Real.log (lik k x θ' n)
      ≤ ∑ i ∈ range n, Real.log ((bayesLearner w k x hev n).prob (x i)) := by
    rw [hswap]
    exact Finset.sum_le_sum fun i hi => hJ i (Finset.mem_range.mp hi)
  rw [hKL, hcode]
  linarith

theorem bayes_total_reward_nonneg (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (n : ℕ) :
    0 ≤ totalProgress (codeLen (bayesLearner w k x hev) x) n := by
  refine le_trans ?_ (netInfoGain_le_total_reward w k x hev n)
  refine klDivD_nonneg_of_absolutelyContinuous _ _ ?_
  intro θ' h0
  change postWeight w k x θ' n = 0
  unfold postWeight
  rw [h0]
  simp

end Lower

section Upper

variable {α Θ : Type*} [Fintype α] [DecidableEq α] [Fintype Θ]

omit [DecidableEq α] in
theorem bayesLearner_full_support (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) (a : α) :
    0 < (bayesLearner w k x hev n).prob a := by
  have hterm : 0 < w.prob θ * lik k x θ n * (k θ).prob a :=
    mul_pos (mul_pos hw (lik_pos k x θ n hk)) (hk a)
  have hsum : 0 < ∑ θ', w.prob θ' * lik k x θ' n * (k θ').prob a :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum
        (f := fun θ' => w.prob θ' * lik k x θ' n * (k θ').prob a)
        (fun θ' _ => mul_nonneg (mul_nonneg (w.nonneg _) (lik_nonneg k x θ' n))
          ((k θ').nonneg _)) (Finset.mem_univ θ))
  exact div_pos hsum (hev n)

theorem bayes_total_reward_le_prior_surprisal_add_kl_gap (w : FinDist Θ) (k : Θ → FinDist α)
    (x : ℕ → α) (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) (hn : 0 < n) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n
      ≤ - Real.log (w.prob θ)
        + n * (klDivD (empirical x n hn) (k θ)
               - klDivD (empirical x n hn) (bayesLearner w k x hev n)) := by
  rw [total_reward_eq]
  have h1 := online_codeLen_bayesLearner_le w k x hev θ hw hk n
  have hs : ∑ t ∈ range n, infoContent (k θ) (x t)
      = n * crossEntropy (empirical x n hn) (k θ) :=
    codeLen_eq_mul_crossEntropy (fun _ => k θ) x 0 n hn
  rw [crossEntropy_eq_H_add_kl _ _ hk, mul_add] at hs
  have hc : codeLen (bayesLearner w k x hev) x n n
      = n * crossEntropy (empirical x n hn) (bayesLearner w k x hev n) :=
    codeLen_eq_mul_crossEntropy _ x n n hn
  rw [crossEntropy_eq_H_add_kl _ _ (bayesLearner_full_support w k x hev θ hw hk n),
    mul_add] at hc
  rw [mul_sub]
  linarith

theorem bayes_total_reward_le_prior_surprisal_of_empirical_eq (w : FinDist Θ)
    (k : Θ → FinDist α) (x : ℕ → α) (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ)
    (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) (hn : 0 < n)
    (htype : empirical x n hn = k θ) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n ≤ - Real.log (w.prob θ) := by
  have h := bayes_total_reward_le_prior_surprisal_add_kl_gap w k x hev θ hw hk n hn
  rw [htype, klDivD_self] at h
  have hkl : 0 ≤ klDivD (k θ) (bayesLearner w k x hev n) :=
    klDivD_nonneg_of_absolutelyContinuous _ _
      (fun i h0 => absurd h0 (bayesLearner_full_support w k x hev θ hw hk n i).ne')
  have hn' : (0 : ℝ) ≤ n := by positivity
  nlinarith

omit [DecidableEq α] in
theorem bayes_total_reward_zero_of_hypotheses_equal (w : FinDist Θ) (k : Θ → FinDist α)
    (x : ℕ → α) (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ) (hdeg : ∀ θ', k θ' = k θ)
    (n : ℕ) : totalProgress (codeLen (bayesLearner w k x hev) x) n = 0 := by
  have hconst : ∀ t, bayesLearner w k x hev t = k θ := by
    intro t
    refine FinDist.ext fun a => ?_
    change (∑ θ', w.prob θ' * lik k x θ' t * (k θ').prob a) / seqEvidence w k x t
      = (k θ).prob a
    have : ∑ θ', w.prob θ' * lik k x θ' t * (k θ').prob a
        = seqEvidence w k x t * (k θ).prob a := by
      unfold seqEvidence
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun θ' _ => ?_
      rw [hdeg θ']
    rw [this]
    field_simp [(hev t).ne']
  exact CompressionProgress.constant_predictor_earns_zero _
    (fun s s' t => by unfold codeLen; rw [hconst, hconst]) n

end Upper

noncomputable def twoCoins : Fin 2 → FinDist (Fin 2) := fun θ =>
  if θ = 0 then biasCoin (1 / 4) (by norm_num) (by norm_num)
  else biasCoin (3 / 4) (by norm_num) (by norm_num)

def altData : ℕ → Fin 2 := fun i => if i % 2 = 0 then 0 else 1

theorem altData_even (m : ℕ) : altData (2 * m) = 0 := by simp [altData]

theorem altData_odd (m : ℕ) : altData (2 * m + 1) = 1 := by
  have : (2 * m + 1) % 2 = 1 := by omega
  simp [altData, this]

theorem lik_alt (θ : Fin 2) (m : ℕ) : lik twoCoins altData θ (2 * m) = (3 / 16 : ℝ) ^ m := by
  induction m with
  | zero => simp [lik]
  | succ m ih =>
    have h2 : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
    rw [h2, lik_succ, lik_succ, ih, altData_even, altData_odd, pow_succ]
    fin_cases θ <;> simp [twoCoins, biasCoin] <;> ring

theorem uniformDist_fin_two_prob_pos (i : Fin 2) : 0 < (uniformDist (Fin 2)).prob i := by
  simp [uniformDist]

theorem twoCoins_zero_full_support : ∀ a, 0 < (twoCoins 0).prob a := by
  intro a; fin_cases a <;> norm_num [twoCoins, biasCoin]

theorem alt_seqEvidence_pos : ∀ t, 0 < seqEvidence (uniformDist (Fin 2)) twoCoins altData t :=
  seqEvidence_pos_of_full_support (uniformDist (Fin 2)) twoCoins altData 0 (uniformDist_fin_two_prob_pos 0)
    twoCoins_zero_full_support

theorem alt_seqEvidence_even (m : ℕ) :
    seqEvidence (uniformDist (Fin 2)) twoCoins altData (2 * m) = (3 / 16 : ℝ) ^ m := by
  unfold seqEvidence
  rw [Fin.sum_univ_two, lik_alt, lik_alt]
  simp [uniformDist]
  ring

theorem alt_seqPosterior_even_eq_prior (m : ℕ) :
    seqPosterior (uniformDist (Fin 2)) twoCoins altData (2 * m) (alt_seqEvidence_pos _) = uniformDist (Fin 2) := by
  refine FinDist.ext fun θ => ?_
  change postWeight (uniformDist (Fin 2)) twoCoins altData θ (2 * m) = (uniformDist (Fin 2)).prob θ
  unfold postWeight
  rw [alt_seqEvidence_even, lik_alt]
  have hc : (0 : ℝ) < (3 / 16) ^ m := by positivity
  field_simp

theorem alt_netInfoGain_even_eq_zero (m : ℕ) :
    klDivD (seqPosterior (uniformDist (Fin 2)) twoCoins altData (2 * m) (alt_seqEvidence_pos _))
      (uniformDist (Fin 2)) = 0 := by
  rw [alt_seqPosterior_even_eq_prior, klDivD_self]

theorem alt_total_reward (m : ℕ) :
    totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos)
      altData) (2 * m) = m * Real.log (4 / 3) := by
  rw [bayes_total_reward_eq]
  have hpred : ∀ a,
      (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos (2 * m)).prob a = 1 / 2 := by
    intro a
    change (∑ θ', (uniformDist (Fin 2)).prob θ' * lik twoCoins altData θ' (2 * m) * (twoCoins θ').prob a)
        / seqEvidence (uniformDist (Fin 2)) twoCoins altData (2 * m) = 1 / 2
    have hc : (0 : ℝ) < (3 / 16) ^ m := by positivity
    rw [alt_seqEvidence_even, Fin.sum_univ_two, lik_alt, lik_alt]
    fin_cases a <;> simp [uniformDist, twoCoins, biasCoin] <;> field_simp <;> ring
  have hcode : codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos) altData
      (2 * m) (2 * m) = 2 * m * Real.log 2 := by
    unfold codeLen infoContent
    simp only [hpred]
    rw [Finset.sum_const, card_range, nsmul_eq_mul, one_div, Real.log_inv]
    push_cast
    ring
  have h16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    have : (16 : ℝ) = 2 ^ 4 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]; push_cast; ring
  rw [alt_seqEvidence_even, hcode, Real.log_pow, Real.log_div (by norm_num) (by norm_num),
    Real.log_div (by norm_num) (by norm_num), h16, h4]
  ring

theorem alt_total_reward_pos :
    0 < totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos)
      altData) (2 * 1) := by
  rw [alt_total_reward]
  have : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  simpa using this

theorem alt_total_reward_exceeds_prior_surprisal (θ : Fin 2) :
    - Real.log ((uniformDist (Fin 2)).prob θ)
      < totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos)
          altData) (2 * 3) := by
  rw [alt_total_reward]
  have hw : (uniformDist (Fin 2)).prob θ = 1 / 2 := by
    fin_cases θ <;> norm_num [uniformDist, biasCoin]
  rw [hw, one_div, Real.log_inv, neg_neg]
  have : (3 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 3) := by
    rw [Real.log_pow]; push_cast; ring
  push_cast
  rw [this]
  exact Real.log_lt_log (by norm_num) (by norm_num)

theorem alt_total_reward_unbounded (B : ℝ) :
    ∃ n, B < totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData
      alt_seqEvidence_pos) altData) n := by
  have hpos : 0 < Real.log (4 / 3 : ℝ) := Real.log_pos (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (B / Real.log (4 / 3))
  refine ⟨2 * m, ?_⟩
  rw [alt_total_reward]
  exact (div_lt_iff₀ hpos).mp hm

noncomputable def fairOrBiasedCoins : Fin 2 → FinDist (Fin 2) := fun θ =>
  if θ = 0 then biasCoin (1 / 2) (by norm_num) (by norm_num)
  else biasCoin (3 / 4) (by norm_num) (by norm_num)

theorem empirical_eq_hypothesis_satisfiable :
    empirical altData 2 two_pos = fairOrBiasedCoins 0 ∧ (∀ a, 0 < (fairOrBiasedCoins 0).prob a)
      ∧ 0 < (uniformDist (Fin 2)).prob 0 := by
  refine ⟨?_, ?_, uniformDist_fin_two_prob_pos 0⟩
  · refine FinDist.ext fun a => ?_
    have h0 : symCount altData 2 (0 : Fin 2) = 1 := by decide
    have h1 : symCount altData 2 (1 : Fin 2) = 1 := by decide
    fin_cases a
    · change ((symCount altData 2 (0 : Fin 2) : ℝ)) / ((2 : ℕ) : ℝ) = (fairOrBiasedCoins 0).prob 0
      rw [h0]; simp [fairOrBiasedCoins, biasCoin]
    · change ((symCount altData 2 (1 : Fin 2) : ℝ)) / ((2 : ℕ) : ℝ) = (fairOrBiasedCoins 0).prob 1
      rw [h1]; simp [fairOrBiasedCoins, biasCoin]; norm_num
  · intro a; fin_cases a <;> norm_num [fairOrBiasedCoins, biasCoin]

section IID

variable {α : Type*} [Fintype α]

noncomputable def iidWeight (p : FinDist α) {n : ℕ} (y : Fin n → α) : ℝ :=
  ∏ i, p.prob (y i)

noncomputable def iidExp (p : FinDist α) (n : ℕ) (f : (Fin n → α) → ℝ) : ℝ :=
  ∑ y : Fin n → α, iidWeight p y * f y

theorem iidWeight_nonneg (p : FinDist α) {n : ℕ} (y : Fin n → α) : 0 ≤ iidWeight p y :=
  Finset.prod_nonneg fun _ _ => p.nonneg _

theorem iidWeight_sum_one (p : FinDist α) (n : ℕ) : ∑ y : Fin n → α, iidWeight p y = 1 := by
  unfold iidWeight
  rw [← Fintype.prod_sum (fun (_ : Fin n) (a : α) => p.prob a)]
  simp [p.sum_one]

theorem iidExp_mono (p : FinDist α) (n : ℕ) (f g : (Fin n → α) → ℝ) (h : ∀ y, f y ≤ g y) :
    iidExp p n f ≤ iidExp p n g :=
  Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (h y) (iidWeight_nonneg p y)

theorem iidExp_const (p : FinDist α) (n : ℕ) (c : ℝ) : iidExp p n (fun _ => c) = c := by
  unfold iidExp
  rw [← Finset.sum_mul, iidWeight_sum_one, one_mul]

theorem iidExp_add (p : FinDist α) (n : ℕ) (f g : (Fin n → α) → ℝ) :
    iidExp p n (fun y => f y + g y) = iidExp p n f + iidExp p n g := by
  unfold iidExp
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem iidExp_const_mul (p : FinDist α) (n : ℕ) (c : ℝ) (f : (Fin n → α) → ℝ) :
    iidExp p n (fun y => c * f y) = c * iidExp p n f := by
  unfold iidExp
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

theorem iidExp_sum {ι : Type*} [Fintype ι] (p : FinDist α) (n : ℕ) (f : ι → (Fin n → α) → ℝ) :
    iidExp p n (fun y => ∑ i, f i y) = ∑ i, iidExp p n (f i) := by
  unfold iidExp
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

theorem iidExp_succ (p : FinDist α) (n : ℕ) (F : (Fin (n + 1) → α) → ℝ) :
    iidExp p (n + 1) F = ∑ b, p.prob b * iidExp p n (fun y => F (Fin.cons b y)) := by
  unfold iidExp
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => α))
    (fun q => iidWeight p (Fin.cons q.1 q.2 : Fin (n + 1) → α) * F (Fin.cons q.1 q.2)) _
    (fun q => rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [iidWeight, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  ring

end IID

section Counts

variable {α : Type*} [DecidableEq α]

noncomputable def finCount {n : ℕ} (y : Fin n → α) (a : α) : ℝ :=
  ∑ i, if y i = a then (1 : ℝ) else 0

theorem finCount_cons {n : ℕ} (b : α) (y : Fin n → α) (a : α) :
    finCount (Fin.cons b y : Fin (n + 1) → α) a = (if b = a then 1 else 0) + finCount y a := by
  unfold finCount
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

theorem finCount_zero (y : Fin 0 → α) (a : α) : finCount y a = 0 := by simp [finCount]

def padString {n : ℕ} (a0 : α) (y : Fin n → α) : ℕ → α :=
  fun i => if h : i < n then y ⟨i, h⟩ else a0

theorem symCount_padString {n : ℕ} (a0 : α) (y : Fin n → α) (a : α) :
    (symCount (padString a0 y) n a : ℝ) = finCount y a := by
  unfold symCount finCount padString
  rw [← Finset.sum_boole, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [i.isLt]

end Counts

section Moments

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem iidExp_finCount (p : FinDist α) (n : ℕ) (a : α) :
    iidExp p n (fun y => finCount y a) = n * p.prob a := by
  induction n with
  | zero => simp [finCount_zero, iidExp_const]
  | succ n ih =>
    rw [iidExp_succ]
    simp_rw [finCount_cons, iidExp_add, iidExp_const, ih]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, p.sum_one]
    simp [Finset.sum_ite_eq']
    ring

theorem iidExp_finCount_sq (p : FinDist α) (n : ℕ) (a : α) :
    iidExp p n (fun y => finCount y a ^ 2) = n * p.prob a + n * (n - 1) * p.prob a ^ 2 := by
  induction n with
  | zero => simp [finCount_zero, iidExp_const]
  | succ n ih =>
    rw [iidExp_succ]
    have hsq : ∀ b (y : Fin n → α), finCount (Fin.cons b y : Fin (n + 1) → α) a ^ 2
        = (if b = a then 1 else 0) + (2 * (if b = a then 1 else 0)) * finCount y a
          + finCount y a ^ 2 := by
      intro b y
      rw [finCount_cons]
      split_ifs <;> ring
    simp_rw [hsq, iidExp_add, iidExp_const, iidExp_const_mul, iidExp_finCount, ih]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have e1 : ∑ b, p.prob b * (if b = a then (1 : ℝ) else 0) = p.prob a := by simp
    have e2 : ∑ b, p.prob b * (2 * (if b = a then (1 : ℝ) else 0) * (n * p.prob a))
        = 2 * p.prob a * (n * p.prob a) := by
      simp [Finset.sum_ite_eq']; ring
    have e3 : ∀ c : ℝ, ∑ b, p.prob b * c = c := fun c => by
      rw [← Finset.sum_mul, p.sum_one, one_mul]
    rw [e1, e2, e3, e3]
    push_cast; ring

theorem iidExp_chiSq (p : FinDist α) (hp : ∀ a, 0 < p.prob a) (n : ℕ) (hn : 0 < n) :
    iidExp p n (fun y => ∑ a, (finCount y a / n) ^ 2 / p.prob a)
      = 1 + ((Fintype.card α : ℝ) - 1) / n := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [iidExp_sum]
  have hterm : ∀ a, iidExp p n (fun y => (finCount y a / n) ^ 2 / p.prob a)
      = 1 / n + ((n : ℝ) - 1) / n * p.prob a := by
    intro a
    have hpa := (hp a).ne'
    have : (fun y : Fin n → α => (finCount y a / n) ^ 2 / p.prob a)
        = fun y => (1 / ((n : ℝ) ^ 2 * p.prob a)) * finCount y a ^ 2 := by
      funext y; field_simp
    rw [this, iidExp_const_mul, iidExp_finCount_sq]
    field_simp
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, p.sum_one, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp
  ring

end Moments

section KL

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem iidExp_kl_empirical_le (p : FinDist α) (hp : ∀ a, 0 < p.prob a) (a0 : α) (n : ℕ)
    (hn : 0 < n) :
    iidExp p n (fun y => klDivD (empirical (padString a0 y) n hn) p)
      ≤ Real.log (1 + ((Fintype.card α : ℝ) - 1) / n) := by
  have he' : ∀ (y : Fin n → α) a, (empirical (padString a0 y) n hn).prob a = finCount y a / n :=
    fun y a => by
      change (symCount (padString a0 y) n a : ℝ) / n = _
      rw [symCount_padString]
  have hJ := weighted_log_le_log_sum (ι := (Fin n → α) × α)
    (fun q => iidWeight p q.1 * (empirical (padString a0 q.1) n hn).prob q.2)
    (fun q => (empirical (padString a0 q.1) n hn).prob q.2 / p.prob q.2)
    (fun q => mul_nonneg (iidWeight_nonneg p q.1) ((empirical _ n hn).nonneg _))
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, (empirical _ n hn).sum_one, mul_one]
      exact iidWeight_sum_one p n)
    (fun q hq => div_pos (pos_of_mul_pos_right hq (iidWeight_nonneg p q.1)) (hp q.2))
  have hL : iidExp p n (fun y => klDivD (empirical (padString a0 y) n hn) p)
      = ∑ q : (Fin n → α) × α, iidWeight p q.1 * (empirical (padString a0 q.1) n hn).prob q.2
          * Real.log ((empirical (padString a0 q.1) n hn).prob q.2 / p.prob q.2) := by
    rw [Fintype.sum_prod_type]
    unfold iidExp klDivD
    simp_rw [Finset.mul_sum, mul_assoc]
  have hR : ∑ q : (Fin n → α) × α, iidWeight p q.1 * (empirical (padString a0 q.1) n hn).prob q.2
          * ((empirical (padString a0 q.1) n hn).prob q.2 / p.prob q.2)
      = iidExp p n (fun y => ∑ a, (finCount y a / n) ^ 2 / p.prob a) := by
    rw [Fintype.sum_prod_type]
    unfold iidExp
    simp_rw [Finset.mul_sum, he']
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hL]
  rw [hR, iidExp_chiSq p hp n hn] at hJ
  exact hJ

omit [DecidableEq α] in
theorem klDivD_le_chiSq (q p : FinDist α) (hp : ∀ a, 0 < p.prob a) :
    klDivD q p ≤ (∑ a, q.prob a ^ 2 / p.prob a) - 1 := by
  have h : ∀ a, q.prob a * Real.log (q.prob a / p.prob a)
      ≤ q.prob a ^ 2 / p.prob a - q.prob a := by
    intro a
    rcases (q.nonneg a).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have h1 := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hpos (hp a))) hpos.le
      have h2 : q.prob a * (q.prob a / p.prob a - 1) = q.prob a ^ 2 / p.prob a - q.prob a := by
        field_simp
      linarith
  unfold klDivD
  calc ∑ a, q.prob a * Real.log (q.prob a / p.prob a)
      ≤ ∑ a, (q.prob a ^ 2 / p.prob a - q.prob a) := Finset.sum_le_sum fun a _ => h a
    _ = _ := by rw [Finset.sum_sub_distrib, q.sum_one]

theorem nat_mul_log_one_add_div_le (c : ℝ) (hc : 0 ≤ c) (n : ℕ) :
    (n : ℝ) * Real.log (1 + c / n) ≤ c := by
  rcases Nat.eq_zero_or_pos n with h0 | hpos
  · subst h0; simpa using hc
  · have hn : (0 : ℝ) < n := by exact_mod_cast hpos
    have h1 : 0 < 1 + c / n := by positivity
    have := Real.log_le_sub_one_of_pos h1
    have h2 : (n : ℝ) * Real.log (1 + c / n) ≤ n * (1 + c / n - 1) :=
      mul_le_mul_of_nonneg_left this hn.le
    have h3 : (n : ℝ) * (1 + c / n - 1) = c := by field_simp; ring
    linarith

end KL

section Target

variable {α Θ : Type*} [Fintype α] [Fintype Θ]

theorem bayes_total_reward_le_prior_surprisal_add_kl [DecidableEq α] (w : FinDist Θ) (k : Θ → FinDist α)
    (x : ℕ → α) (hev : ∀ t, 0 < seqEvidence w k x t) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (n : ℕ) (hn : 0 < n) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n
      ≤ - Real.log (w.prob θ) + n * klDivD (empirical x n hn) (k θ) := by
  have h := bayes_total_reward_le_prior_surprisal_add_kl_gap w k x hev θ hw hk n hn
  have hkl : 0 ≤ klDivD (empirical x n hn) (bayesLearner w k x hev n) :=
    klDivD_nonneg _ _ (bayesLearner_full_support w k x hev θ hw hk n)
  have hn' : (0 : ℝ) ≤ n := by positivity
  nlinarith

noncomputable def totalOn (w : FinDist Θ) (k : Θ → FinDist α) (θ : Θ) (hw : 0 < w.prob θ)
    (hk : ∀ a, 0 < (k θ).prob a) (a0 : α) {n : ℕ} (y : Fin n → α) : ℝ :=
  totalProgress (codeLen (bayesLearner w k (padString a0 y)
    (seqEvidence_pos_of_full_support w k (padString a0 y) θ hw hk)) (padString a0 y)) n

theorem expected_total_reward_le (w : FinDist Θ) (k : Θ → FinDist α) (θ : Θ)
    (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) (a0 : α) (n : ℕ) :
    iidExp (k θ) n (fun y => totalOn w k θ hw hk a0 y)
      ≤ - Real.log (w.prob θ) + n * Real.log (1 + ((Fintype.card α : ℝ) - 1) / n) := by
  classical
  rcases Nat.eq_zero_or_pos n with h0 | hn
  · subst h0
    have hz : ∀ y : Fin 0 → α, totalOn w k θ hw hk a0 y = 0 := fun y => by
      simp [totalOn, totalProgress]
    have hlog : Real.log (w.prob θ) ≤ 0 := Real.log_nonpos (w.nonneg θ) (w.prob_le_one θ)
    simp only [hz, iidExp_const]
    simp only [CharP.cast_eq_zero, zero_mul, add_zero]
    linarith
  · have hpt : ∀ y : Fin n → α, totalOn w k θ hw hk a0 y
        ≤ - Real.log (w.prob θ) + n * klDivD (empirical (padString a0 y) n hn) (k θ) :=
      fun y => bayes_total_reward_le_prior_surprisal_add_kl w k (padString a0 y) _ θ hw hk n hn
    have h1 := iidExp_mono (k θ) n _ _ hpt
    rw [iidExp_add, iidExp_const, iidExp_const_mul] at h1
    have h2 := iidExp_kl_empirical_le (k θ) hk a0 n hn
    have hn' : (0 : ℝ) ≤ n := by positivity
    nlinarith

theorem expected_total_reward_le_card (w : FinDist Θ) (k : Θ → FinDist α) (θ : Θ)
    (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) (a0 : α) (n : ℕ) :
    iidExp (k θ) n (fun y => totalOn w k θ hw hk a0 y)
      ≤ - Real.log (w.prob θ) + ((Fintype.card α : ℝ) - 1) := by
  have h := expected_total_reward_le w k θ hw hk a0 n
  have hA : (0 : ℝ) ≤ (Fintype.card α : ℝ) - 1 := by
    have := (k θ).card_pos
    have : (1 : ℝ) ≤ Fintype.card α := by exact_mod_cast this
    linarith
  have := nat_mul_log_one_add_div_le _ hA n
  linarith

theorem total_reward_congr (w : FinDist Θ) (k : Θ → FinDist α) (x x' : ℕ → α)
    (hev : ∀ t, 0 < seqEvidence w k x t) (hev' : ∀ t, 0 < seqEvidence w k x' t) (n : ℕ)
    (h : ∀ i, i < n → x i = x' i) :
    totalProgress (codeLen (bayesLearner w k x hev) x) n
      = totalProgress (codeLen (bayesLearner w k x' hev') x') n := by
  have hlik : ∀ θ', lik k x θ' n = lik k x' θ' n := fun θ' =>
    Finset.prod_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]
  have hev_eq : seqEvidence w k x n = seqEvidence w k x' n := by
    unfold seqEvidence; simp_rw [hlik]
  have hq : bayesLearner w k x hev n = bayesLearner w k x' hev' n := by
    refine FinDist.ext fun a => ?_
    change (∑ θ', w.prob θ' * lik k x θ' n * (k θ').prob a) / seqEvidence w k x n
      = (∑ θ', w.prob θ' * lik k x' θ' n * (k θ').prob a) / seqEvidence w k x' n
    simp_rw [hlik, hev_eq]
  rw [bayes_total_reward_eq, bayes_total_reward_eq, hev_eq]
  congr 1
  unfold codeLen
  rw [hq]
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.mp hi)]

theorem totalOn_indep_pad (w : FinDist Θ) (k : Θ → FinDist α) (θ : Θ)
    (hw : 0 < w.prob θ) (hk : ∀ a, 0 < (k θ).prob a) (a0 a1 : α) {n : ℕ} (y : Fin n → α) :
    totalOn w k θ hw hk a0 y = totalOn w k θ hw hk a1 y := by
  unfold totalOn
  exact total_reward_congr w k _ _ _ _ n fun i hi => by simp [padString, hi]

end Target

section Witness

open PhysProof.InformationTheory.PrequentialProgress (biasCoin)

noncomputable def budgetWitnessPrior : FinDist (Fin 2) :=
  biasCoin (9 / 10) (by norm_num) (by norm_num)

noncomputable def budgetWitnessModels : Fin 2 → FinDist (Fin 2) := fun θ =>
  if θ = 0 then biasCoin (9 / 10) (by norm_num) (by norm_num)
  else biasCoin (1 / 100) (by norm_num) (by norm_num)

theorem budgetWitnessPrior_pos : 0 < budgetWitnessPrior.prob 0 := by
  norm_num [budgetWitnessPrior, biasCoin]

theorem budgetWitnessModels_full : ∀ a, 0 < (budgetWitnessModels 0).prob a := by
  intro a; fin_cases a <;> norm_num [budgetWitnessModels, biasCoin]

noncomputable abbrev budgetWitnessTotal {n : ℕ} (y : Fin n → Fin 2) : ℝ :=
  totalOn budgetWitnessPrior budgetWitnessModels 0 budgetWitnessPrior_pos
    budgetWitnessModels_full 0 y

theorem iidExp_zero {α : Type*} [Fintype α] (p : FinDist α)
    (f : (Fin 0 → α) → ℝ) : iidExp p 0 f = f Fin.elim0 := by
  unfold iidExp iidWeight
  rw [Fintype.sum_unique]
  simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1

theorem total_reward_one {α Θ : Type*} [Fintype α] [Fintype Θ]
    (w : FinDist Θ) (k : Θ → FinDist α) (x : ℕ → α) (hev : ∀ t, 0 < seqEvidence w k x t) :
    totalProgress (codeLen (bayesLearner w k x hev) x) 1
      = - Real.log (∑ θ, w.prob θ * (k θ).prob (x 0))
        + Real.log ((∑ θ, w.prob θ * (k θ).prob (x 0) * (k θ).prob (x 0))
            / ∑ θ, w.prob θ * (k θ).prob (x 0)) := by
  rw [bayes_total_reward_eq]
  have hs : seqEvidence w k x 1 = ∑ θ, w.prob θ * (k θ).prob (x 0) := by
    unfold seqEvidence lik; simp
  have hc : codeLen (bayesLearner w k x hev) x 1 1
      = - Real.log ((∑ θ, w.prob θ * (k θ).prob (x 0) * (k θ).prob (x 0))
            / ∑ θ, w.prob θ * (k θ).prob (x 0)) := by
    unfold codeLen infoContent
    simp only [Finset.sum_range_one]
    change - Real.log ((∑ θ, w.prob θ * lik k x θ 1 * (k θ).prob (x 0)) / seqEvidence w k x 1) = _
    rw [hs]
    unfold lik; simp
  rw [hs, hc]; ring

theorem expected_total_exceeds_prior_surprisal :
    - Real.log (budgetWitnessPrior.prob 0)
      < iidExp (budgetWitnessModels 0) 1 (fun y => budgetWitnessTotal y) := by
  rw [iidExp_succ]
  simp only [iidExp_zero]
  unfold budgetWitnessTotal totalOn
  simp only [total_reward_one]
  have hx : ∀ b : Fin 2, padString (0 : Fin 2) (Fin.cons b Fin.elim0 : Fin 1 → Fin 2) 0 = b := by
    intro b; simp [padString]
  simp only [hx, Fin.sum_univ_two]
  norm_num [budgetWitnessPrior, budgetWitnessModels, biasCoin]
  have h1 : Real.log ((72901 / 81100 : ℝ) ^ 9 * (1189 / 2100) * (9 / 10) ^ 10
        / ((811 / 1000) ^ 9 * (189 / 1000)))
      = 9 * Real.log (72901 / 81100) + Real.log (1189 / 2100) + 10 * Real.log (9 / 10)
        - (9 * Real.log (811 / 1000) + Real.log (189 / 1000)) := by
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have h2 : 0 < Real.log ((72901 / 81100 : ℝ) ^ 9 * (1189 / 2100) * (9 / 10) ^ 10
        / ((811 / 1000) ^ 9 * (189 / 1000))) := Real.log_pos (by norm_num)
  linarith

example : - Real.log (budgetWitnessPrior.prob 0)
      < iidExp (budgetWitnessModels 0) 1 (fun y => budgetWitnessTotal y)
    ∧ iidExp (budgetWitnessModels 0) 1 (fun y => budgetWitnessTotal y)
      ≤ - Real.log (budgetWitnessPrior.prob 0) + ((Fintype.card (Fin 2) : ℝ) - 1) :=
  ⟨expected_total_exceeds_prior_surprisal,
    expected_total_reward_le_card budgetWitnessPrior budgetWitnessModels 0
      budgetWitnessPrior_pos budgetWitnessModels_full 0 1⟩

example : ¬ (∀ n, iidExp (budgetWitnessModels 0) n (fun y => budgetWitnessTotal y)
    ≤ - Real.log (budgetWitnessPrior.prob 0)) := fun h =>
  absurd (h 1) (not_le.mpr expected_total_exceeds_prior_surprisal)

end Witness

example :
    totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) fairOrBiasedCoins altData
      (seqEvidence_pos_of_full_support (uniformDist (Fin 2)) fairOrBiasedCoins altData 0 (uniformDist_fin_two_prob_pos 0)
        empirical_eq_hypothesis_satisfiable.2.1)) altData) 2
      ≤ - Real.log ((uniformDist (Fin 2)).prob 0) :=
  bayes_total_reward_le_prior_surprisal_of_empirical_eq _ _ _ _ 0 (uniformDist_fin_two_prob_pos 0)
    empirical_eq_hypothesis_satisfiable.2.1 2 two_pos empirical_eq_hypothesis_satisfiable.1

example :
    totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos)
      altData) (2 * 2) = 2 * Real.log (4 / 3) := by
  rw [alt_total_reward]; norm_num

example (m : ℕ) :
    0 ≤ totalProgress (codeLen (bayesLearner (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos)
      altData) (2 * m) := by
  have h := netInfoGain_le_total_reward (uniformDist (Fin 2)) twoCoins altData alt_seqEvidence_pos (2 * m)
  rwa [alt_netInfoGain_even_eq_zero] at h

example :
    0 < klDivD (seqPosterior (uniformDist (Fin 2)) twoCoins altData 1 (alt_seqEvidence_pos 1))
      (uniformDist (Fin 2)) := by
  have hac : ∀ i, (uniformDist (Fin 2)).prob i = 0 →
      (seqPosterior (uniformDist (Fin 2)) twoCoins altData 1 (alt_seqEvidence_pos 1)).prob i = 0 :=
    fun i h => absurd h (uniformDist_fin_two_prob_pos i).ne'
  have hne : seqPosterior (uniformDist (Fin 2)) twoCoins altData 1 (alt_seqEvidence_pos 1)
      ≠ uniformDist (Fin 2) := by
    intro h
    have h0 := congrArg (fun d => d.prob 0) h
    change postWeight (uniformDist (Fin 2)) twoCoins altData 0 1 = (uniformDist (Fin 2)).prob 0 at h0
    simp [postWeight, seqEvidence, lik, altData, twoCoins, biasCoin, uniformDist,
      Fin.sum_univ_two] at h0
    norm_num at h0
  exact lt_of_le_of_ne (klDivD_nonneg_of_absolutelyContinuous _ _ hac)
    (fun h => hne ((Bayes.klDivD_eq_zero_iff_of_ac _ _ hac).mp h.symm))

example : seqPosterior (uniformDist (Fin 2)) twoCoins altData 0 (alt_seqEvidence_pos 0) = uniformDist (Fin 2) :=
  seqPosterior_zero _ _ _ _

end PhysProof.InformationTheory.BayesLearnerProgress

namespace PhysProof.InformationTheory.BayesLearnerProgress
assert_no_sorry lik_nonneg
assert_no_sorry lik_pos
assert_no_sorry lik_succ
assert_no_sorry lik_factor_pos
assert_no_sorry seqEvidence_ge
assert_no_sorry seqEvidence_pos_of_full_support
assert_no_sorry seqEvidence_zero
assert_no_sorry seqPosterior_zero
assert_no_sorry bayesPred_prob_eq_evidence
assert_no_sorry evidence_seqPosterior
assert_no_sorry evidence_seqPosterior_pos
assert_no_sorry seqPosterior_succ_eq_bayesUpdate
assert_no_sorry infoGain_seqPosterior_eq_klDivD_succ
assert_no_sorry infoContent_bayesLearner
assert_no_sorry online_codeLen_bayesLearner
assert_no_sorry online_codeLen_bayesLearner_le
assert_no_sorry bayes_total_reward_eq
assert_no_sorry bayes_rule_log_form
assert_no_sorry bayes_total_reward_theta_split
assert_no_sorry weighted_log_le_log_sum
assert_no_sorry netInfoGain_le_total_reward
assert_no_sorry bayes_total_reward_nonneg
assert_no_sorry bayesLearner_full_support
assert_no_sorry bayes_total_reward_le_prior_surprisal_add_kl_gap
assert_no_sorry bayes_total_reward_le_prior_surprisal_of_empirical_eq
assert_no_sorry bayes_total_reward_zero_of_hypotheses_equal
assert_no_sorry altData_even
assert_no_sorry altData_odd
assert_no_sorry lik_alt
assert_no_sorry uniformDist_fin_two_prob_pos
assert_no_sorry twoCoins_zero_full_support
assert_no_sorry alt_seqEvidence_pos
assert_no_sorry alt_seqEvidence_even
assert_no_sorry alt_seqPosterior_even_eq_prior
assert_no_sorry alt_netInfoGain_even_eq_zero
assert_no_sorry alt_total_reward
assert_no_sorry alt_total_reward_pos
assert_no_sorry alt_total_reward_exceeds_prior_surprisal
assert_no_sorry alt_total_reward_unbounded
assert_no_sorry empirical_eq_hypothesis_satisfiable
assert_pure_kernel lik_nonneg
assert_pure_kernel lik_pos
assert_pure_kernel lik_succ
assert_pure_kernel lik_factor_pos
assert_pure_kernel seqEvidence_ge
assert_pure_kernel seqEvidence_pos_of_full_support
assert_pure_kernel seqEvidence_zero
assert_pure_kernel seqPosterior_zero
assert_pure_kernel bayesPred_prob_eq_evidence
assert_pure_kernel evidence_seqPosterior
assert_pure_kernel evidence_seqPosterior_pos
assert_pure_kernel seqPosterior_succ_eq_bayesUpdate
assert_pure_kernel infoGain_seqPosterior_eq_klDivD_succ
assert_pure_kernel infoContent_bayesLearner
assert_pure_kernel online_codeLen_bayesLearner
assert_pure_kernel online_codeLen_bayesLearner_le
assert_pure_kernel bayes_total_reward_eq
assert_pure_kernel bayes_rule_log_form
assert_pure_kernel bayes_total_reward_theta_split
assert_pure_kernel weighted_log_le_log_sum
assert_pure_kernel netInfoGain_le_total_reward
assert_pure_kernel bayes_total_reward_nonneg
assert_pure_kernel bayesLearner_full_support
assert_pure_kernel bayes_total_reward_le_prior_surprisal_add_kl_gap
assert_pure_kernel bayes_total_reward_le_prior_surprisal_of_empirical_eq
assert_pure_kernel bayes_total_reward_zero_of_hypotheses_equal
assert_pure_kernel altData_even
assert_pure_kernel altData_odd
assert_pure_kernel lik_alt
assert_pure_kernel uniformDist_fin_two_prob_pos
assert_pure_kernel twoCoins_zero_full_support
assert_pure_kernel alt_seqEvidence_pos
assert_pure_kernel alt_seqEvidence_even
assert_pure_kernel alt_seqPosterior_even_eq_prior
assert_pure_kernel alt_netInfoGain_even_eq_zero
assert_pure_kernel alt_total_reward
assert_pure_kernel alt_total_reward_pos
assert_pure_kernel alt_total_reward_exceeds_prior_surprisal
assert_pure_kernel alt_total_reward_unbounded
assert_pure_kernel empirical_eq_hypothesis_satisfiable
assert_no_sorry expected_total_reward_le
assert_no_sorry expected_total_reward_le_card
assert_pure_kernel iidExp_chiSq
assert_pure_kernel iidExp_kl_empirical_le
assert_pure_kernel bayes_total_reward_le_prior_surprisal_add_kl
assert_pure_kernel expected_total_reward_le
assert_pure_kernel expected_total_reward_le_card
assert_pure_kernel totalOn_indep_pad
assert_pure_kernel expected_total_exceeds_prior_surprisal
end PhysProof.InformationTheory.BayesLearnerProgress
