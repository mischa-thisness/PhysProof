import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.BayesMixture

/-! Curiosity Rewards — Textbook Bayesian information theory for the curiosity rewards of Schmidhuber 2009, over the BayesMixture definition set. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.CuriosityRewards

open Real Finset
open PhysProof.InformationTheory.Bayes
open scoped BigOperators

variable {X X' Θ : Type*} [Fintype X] [Fintype X'] [Fintype Θ]

noncomputable def predJoint (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X') :
    FinDist (X × X') where
  prob := fun p => ∑ θ, w.prob θ * (K₁ θ).prob p.1 * (K₂ θ).prob p.2
  nonneg := fun p => Finset.sum_nonneg fun θ _ =>
    mul_nonneg (mul_nonneg (w.nonneg _) ((K₁ θ).nonneg _)) ((K₂ θ).nonneg _)
  sum_one := by
    rw [Finset.sum_comm, Fintype.sum_congr _ (fun θ => w.prob θ) ?_]
    · exact w.sum_one
    · intro θ
      rw [Fintype.sum_prod_type]
      have : ∀ x ∈ (Finset.univ : Finset X),
          ∑ x', w.prob θ * (K₁ θ).prob x * (K₂ θ).prob x' = w.prob θ * (K₁ θ).prob x := by
        intro x _
        rw [← Finset.mul_sum, (K₂ θ).sum_one, mul_one]
      rw [Finset.sum_congr rfl this, ← Finset.mul_sum, (K₁ θ).sum_one, mul_one]

noncomputable def condPast (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X')
    (x' : X') : FinDist X :=
  if h : 0 < evidence w K₂ x' then (mixJoint (bayesUpdate w K₂ x' h) K₁).fst
  else (mixJoint w K₁).fst

noncomputable def condInfoGain (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X')
    (x' : X') : ℝ :=
  if h : 0 < evidence w K₂ x' then mutualInfo (mixJoint (bayesUpdate w K₂ x' h) K₁)
  else 0

noncomputable def predAfter (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X')
    (x : X) (x' : X') : ℝ :=
  if h : 0 < evidence w K₁ x then evidence (bayesUpdate w K₁ x h) K₂ x'
  else evidence w K₂ x'

noncomputable def klPostTo (w v : FinDist Θ) (K : Θ → FinDist X) (x : X) : ℝ :=
  if h : 0 < evidence w K x then klDivD (bayesUpdate w K x h) v else 0

noncomputable def totalGain (K : List X → Θ → FinDist X) : ℕ → List X → FinDist Θ → ℝ
  | 0, _, _ => 0
  | n + 1, hist, w => ∑ x, evidence w (K hist) x *
      (klPostTo w w (K hist) x +
        (if h : 0 < evidence w (K hist) x then
          totalGain K n (x :: hist) (bayesUpdate w (K hist) x h) else 0))

noncomputable def netGain (K : List X → Θ → FinDist X) (v : FinDist Θ) :
    ℕ → List X → FinDist Θ → ℝ
  | 0, _, w => klDivD w v
  | n + 1, hist, w => ∑ x, evidence w (K hist) x *
      (if h : 0 < evidence w (K hist) x then
        netGain K v n (x :: hist) (bayesUpdate w (K hist) x h) else 0)

noncomputable def predictionGain (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : ℝ :=
  Real.log (evidence (bayesUpdate w K x h) K x) - Real.log (evidence w K x)

theorem mul_eq_zero_of_not_evidence_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : ¬ 0 < evidence w K x) : ∀ θ, w.prob θ * (K θ).prob x = 0 := by
  have h0 : evidence w K x = 0 := le_antisymm (not_lt.mp h) (evidence_nonneg w K x)
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun θ _ => mul_nonneg (w.nonneg θ) ((K θ).nonneg x))).mp h0
  exact fun θ => hall θ (Finset.mem_univ θ)

theorem condInfoGain_nonneg (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X')
    (x' : X') : 0 ≤ condInfoGain w K₁ K₂ x' := by
  unfold condInfoGain
  split
  · exact mutualInfo_nonneg _
  · exact le_refl _

theorem predJoint_eq_mixJoint (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X') :
    predJoint w K₁ K₂ = mixJoint (mixJoint w K₂).fst (condPast w K₁ K₂) := by
  refine FinDist.ext fun p => ?_
  obtain ⟨x, x'⟩ := p
  change ∑ θ, w.prob θ * (K₁ θ).prob x * (K₂ θ).prob x'
      = evidence w K₂ x' * (condPast w K₁ K₂ x').prob x
  unfold condPast
  by_cases h : 0 < evidence w K₂ x'
  · rw [dif_pos h]
    change _ = evidence w K₂ x'
        * ∑ θ, (w.prob θ * (K₂ θ).prob x' / evidence w K₂ x') * (K₁ θ).prob x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    field_simp
  · rw [dif_neg h]
    have hz := mul_eq_zero_of_not_evidence_pos w K₂ x' h
    have h0 : evidence w K₂ x' = 0 := by
      unfold evidence; exact Finset.sum_eq_zero fun θ _ => hz θ
    rw [h0, zero_mul]
    refine Finset.sum_eq_zero fun θ _ => ?_
    calc w.prob θ * (K₁ θ).prob x * (K₂ θ).prob x'
        = (w.prob θ * (K₂ θ).prob x') * (K₁ θ).prob x := by ring
      _ = 0 := by rw [hz θ, zero_mul]

theorem fst_predJoint (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X') :
    (predJoint w K₁ K₂).fst = (mixJoint w K₁).fst := by
  refine FinDist.ext fun x => ?_
  change ∑ x', ∑ θ, w.prob θ * (K₁ θ).prob x * (K₂ θ).prob x'
      = ∑ θ, w.prob θ * (K₁ θ).prob x
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.mul_sum, (K₂ θ).sum_one, mul_one]

theorem snd_predJoint (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X') :
    (predJoint w K₁ K₂).snd = (mixJoint w K₂).fst := by
  rw [predJoint_eq_mixJoint, snd_mixJoint]

theorem fst_predJoint_prob (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X')
    (x : X) : (predJoint w K₁ K₂).fst.prob x = evidence w K₁ x := by
  rw [fst_predJoint]; rfl

theorem snd_predJoint_prob (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X')
    (x' : X') : (predJoint w K₁ K₂).snd.prob x' = evidence w K₂ x' := by
  rw [snd_predJoint]; rfl

theorem expected_infoGain_sub_predictiveInfo (w : FinDist Θ) (K₁ : Θ → FinDist X)
    (K₂ : Θ → FinDist X') :
    mutualInfo (mixJoint w K₁) - mutualInfo (predJoint w K₁ K₂)
      = ∑ x', evidence w K₂ x' * condInfoGain w K₁ K₂ x' := by
  have hA := H_fst_mixJoint_eq_mutualInfo_add_condEntropy w K₁
  have hB : mutualInfo (predJoint w K₁ K₂)
      = H (mixJoint w K₁).fst
        - ∑ x', evidence w K₂ x' * H (condPast w K₁ K₂ x') := by
    unfold mutualInfo
    rw [fst_predJoint, snd_predJoint]
    have hH : H (predJoint w K₁ K₂)
        = H (mixJoint w K₂).fst
          + ∑ x', evidence w K₂ x' * H (condPast w K₁ K₂ x') := by
      rw [predJoint_eq_mixJoint, H_mixJoint]
      rfl
    rw [hH]; ring
  have hC : ∀ x' ∈ (Finset.univ : Finset X'),
      evidence w K₂ x' * H (condPast w K₁ K₂ x')
        = evidence w K₂ x' * condInfoGain w K₁ K₂ x'
          + ∑ θ, w.prob θ * (K₂ θ).prob x' * H (K₁ θ) := by
    intro x' _
    unfold condPast condInfoGain
    by_cases h : 0 < evidence w K₂ x'
    · rw [dif_pos h, dif_pos h, H_fst_mixJoint_eq_mutualInfo_add_condEntropy, mul_add,
        Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun θ _ => ?_
      change evidence w K₂ x' * (w.prob θ * (K₂ θ).prob x' / evidence w K₂ x' * H (K₁ θ))
          = w.prob θ * (K₂ θ).prob x' * H (K₁ θ)
      field_simp
    · rw [dif_neg h, dif_neg h]
      have hz := mul_eq_zero_of_not_evidence_pos w K₂ x' h
      have h0 : evidence w K₂ x' = 0 := by
        unfold evidence; exact Finset.sum_eq_zero fun θ _ => hz θ
      rw [h0, zero_mul, zero_mul, zero_add]
      symm
      exact Finset.sum_eq_zero fun θ _ => by rw [hz θ, zero_mul]
  have hD : ∑ x', ∑ θ, w.prob θ * (K₂ θ).prob x' * H (K₁ θ)
      = ∑ θ, w.prob θ * H (K₁ θ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, (K₂ θ).sum_one, mul_one]
  rw [hB, Finset.sum_congr rfl hC, Finset.sum_add_distrib, hD]
  linarith [hA]

theorem predictiveInfo_le_expected_infoGain (w : FinDist Θ) (K₁ : Θ → FinDist X)
    (K₂ : Θ → FinDist X') :
    mutualInfo (predJoint w K₁ K₂) ≤ mutualInfo (mixJoint w K₁) := by
  have h := expected_infoGain_sub_predictiveInfo w K₁ K₂
  have hnn : 0 ≤ ∑ x', evidence w K₂ x' * condInfoGain w K₁ K₂ x' :=
    Finset.sum_nonneg fun x' _ =>
      mul_nonneg (evidence_nonneg w K₂ x') (condInfoGain_nonneg w K₁ K₂ x')
  linarith

theorem predictiveInfo_chain (w : FinDist Θ) (K₁ : Θ → FinDist X) (K₂ : Θ → FinDist X') :
    0 ≤ mutualInfo (predJoint w K₁ K₂) ∧
    mutualInfo (predJoint w K₁ K₂) ≤ mutualInfo (mixJoint w K₁) ∧
    mutualInfo (mixJoint w K₁) ≤ H (mixJoint w K₁).fst :=
  ⟨mutualInfo_nonneg _, predictiveInfo_le_expected_infoGain w K₁ K₂, mutualInfo_le_H_left _⟩

theorem predictiveInfo_const_future (w : FinDist Θ) (K₁ : Θ → FinDist X) (k : FinDist X') :
    mutualInfo (predJoint w K₁ (fun _ => k)) = 0 := by
  have hprod : predJoint w K₁ (fun _ => k) = (mixJoint w K₁).fst.prod k := by
    refine FinDist.ext fun p => ?_
    obtain ⟨x, x'⟩ := p
    change ∑ θ, w.prob θ * (K₁ θ).prob x * k.prob x'
        = (∑ θ, w.prob θ * (K₁ θ).prob x) * k.prob x'
    rw [Finset.sum_mul]
  rw [hprod, mutualInfo_prod]

theorem predictiveInfo_eq_expected_logLoss_saving (w : FinDist Θ) (K₁ : Θ → FinDist X)
    (K₂ : Θ → FinDist X') :
    mutualInfo (predJoint w K₁ K₂)
      = ∑ p : X × X', (predJoint w K₁ K₂).prob p *
          ((- Real.log (evidence w K₂ p.2)) - (- Real.log (predAfter w K₁ K₂ p.1 p.2))) := by
  rw [mutualInfo_eq_klDivD_prod]
  unfold klDivD
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨x, x'⟩ := p
  have hprod : ((predJoint w K₁ K₂).fst.prod (predJoint w K₁ K₂).snd).prob (x, x')
      = evidence w K₁ x * evidence w K₂ x' := by
    rw [← fst_predJoint_prob w K₁ K₂ x, ← snd_predJoint_prob w K₁ K₂ x']; rfl
  rw [hprod]
  rcases ((predJoint w K₁ K₂).nonneg (x, x')).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, zero_mul]
  · have h1 : 0 < evidence w K₁ x := by
      rw [← fst_predJoint_prob w K₁ K₂ x]
      exact lt_of_lt_of_le hpos ((predJoint w K₁ K₂).prob_le_fst x x')
    have h2 : 0 < evidence w K₂ x' := by
      rw [← snd_predJoint_prob w K₁ K₂ x']
      exact lt_of_lt_of_le hpos ((predJoint w K₁ K₂).prob_le_snd x x')
    have hpa : predAfter w K₁ K₂ x x' = (predJoint w K₁ K₂).prob (x, x') / evidence w K₁ x := by
      unfold predAfter
      rw [dif_pos h1]
      change ∑ θ, (w.prob θ * (K₁ θ).prob x / evidence w K₁ x) * (K₂ θ).prob x'
          = (∑ θ, w.prob θ * (K₁ θ).prob x * (K₂ θ).prob x') / evidence w K₁ x
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun θ _ => ?_
      ring
    rw [hpa, Real.log_div hpos.ne' (mul_pos h1 h2).ne', Real.log_mul h1.ne' h2.ne',
      Real.log_div hpos.ne' h1.ne']
    ring

theorem expected_logLoss_saving_bounds (w : FinDist Θ) (K₁ : Θ → FinDist X)
    (K₂ : Θ → FinDist X') :
    0 ≤ ∑ p : X × X', (predJoint w K₁ K₂).prob p *
          ((- Real.log (evidence w K₂ p.2)) - (- Real.log (predAfter w K₁ K₂ p.1 p.2))) ∧
    ∑ p : X × X', (predJoint w K₁ K₂).prob p *
          ((- Real.log (evidence w K₂ p.2)) - (- Real.log (predAfter w K₁ K₂ p.1 p.2)))
      ≤ mutualInfo (mixJoint w K₁) := by
  rw [← predictiveInfo_eq_expected_logLoss_saving]
  exact ⟨mutualInfo_nonneg _, predictiveInfo_le_expected_infoGain w K₁ K₂⟩

theorem klPostTo_self_eq (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : klPostTo w w K x = infoGain w K x h := by
  unfold klPostTo infoGain
  rw [dif_pos h]

theorem expected_klPostTo_split (w v : FinDist Θ) (K : Θ → FinDist X)
    (hac : ∀ θ, v.prob θ = 0 → w.prob θ = 0) :
    ∑ x, evidence w K x * klPostTo w v K x
      = ∑ x, evidence w K x * klPostTo w w K x + klDivD w v := by
  have hx : ∀ x ∈ (Finset.univ : Finset X),
      evidence w K x * klPostTo w v K x
        = evidence w K x * klPostTo w w K x
          + ∑ θ, w.prob θ * (K θ).prob x * Real.log (w.prob θ / v.prob θ) := by
    intro x _
    unfold klPostTo
    by_cases h : 0 < evidence w K x
    · rw [dif_pos h, dif_pos h]
      unfold klDivD
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun θ _ => ?_
      change evidence w K x * (w.prob θ * (K θ).prob x / evidence w K x
            * Real.log (w.prob θ * (K θ).prob x / evidence w K x / v.prob θ))
          = evidence w K x * (w.prob θ * (K θ).prob x / evidence w K x
            * Real.log (w.prob θ * (K θ).prob x / evidence w K x / w.prob θ))
            + w.prob θ * (K θ).prob x * Real.log (w.prob θ / v.prob θ)
      rcases (mul_nonneg (w.nonneg θ) ((K θ).nonneg x)).eq_or_lt with h0 | hpos
      · rw [← h0]; simp
      · have hw : 0 < w.prob θ := by
          rcases (w.nonneg θ).eq_or_lt with hz | hp
          · rw [← hz, zero_mul] at hpos; exact absurd hpos (lt_irrefl _)
          · exact hp
        have hv : 0 < v.prob θ := by
          rcases (v.nonneg θ).eq_or_lt with hz | hp
          · exact absurd (hac θ hz.symm) hw.ne'
          · exact hp
        have hpost : 0 < w.prob θ * (K θ).prob x / evidence w K x := div_pos hpos h
        rw [Real.log_div hpost.ne' hv.ne', Real.log_div hpost.ne' hw.ne',
          Real.log_div hw.ne' hv.ne']
        field_simp
        ring
    · rw [dif_neg h, dif_neg h]
      have hz := mul_eq_zero_of_not_evidence_pos w K x h
      rw [mul_zero, zero_add]
      symm
      exact Finset.sum_eq_zero fun θ _ => by rw [hz θ, zero_mul]
  rw [Finset.sum_congr rfl hx, Finset.sum_add_distrib, Finset.sum_comm]
  congr 1
  unfold klDivD
  refine Finset.sum_congr rfl fun θ _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, (K θ).sum_one, mul_one]

theorem bayesUpdate_ac (w v : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (hac : ∀ θ, v.prob θ = 0 → w.prob θ = 0) :
    ∀ θ, v.prob θ = 0 → (bayesUpdate w K x h).prob θ = 0 := by
  intro θ hv
  change w.prob θ * (K θ).prob x / evidence w K x = 0
  rw [hac θ hv, zero_mul, zero_div]

theorem klPostTo_self_nonneg (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    0 ≤ klPostTo w w K x := by
  unfold klPostTo
  split
  · next h =>
    exact klDivD_nonneg_of_absolutelyContinuous _ _ (bayesUpdate_ac w w K x h fun _ h => h)
  · exact le_refl _

theorem netGain_eq_totalGain_add (K : List X → Θ → FinDist X) (v : FinDist Θ) :
    ∀ (n : ℕ) (hist : List X) (w : FinDist Θ),
      (∀ θ, v.prob θ = 0 → w.prob θ = 0) →
      netGain K v n hist w = totalGain K n hist w + klDivD w v := by
  intro n
  induction n with
  | zero => intro hist w _; simp [netGain, totalGain]
  | succ n ih =>
    intro hist w hac
    have hsplit := expected_klPostTo_split w v (K hist) hac
    have hx : ∀ x ∈ (Finset.univ : Finset X),
        evidence w (K hist) x *
          (if h : 0 < evidence w (K hist) x then
            netGain K v n (x :: hist) (bayesUpdate w (K hist) x h) else 0)
        = evidence w (K hist) x *
            (if h : 0 < evidence w (K hist) x then
              totalGain K n (x :: hist) (bayesUpdate w (K hist) x h) else 0)
          + evidence w (K hist) x * klPostTo w v (K hist) x := by
      intro x _
      unfold klPostTo
      by_cases h : 0 < evidence w (K hist) x
      · rw [dif_pos h, dif_pos h, dif_pos h,
          ih (x :: hist) _ (bayesUpdate_ac w v (K hist) x h hac)]
        ring
      · rw [dif_neg h, dif_neg h, dif_neg h]; ring
    have hy : ∀ x ∈ (Finset.univ : Finset X),
        evidence w (K hist) x *
          (klPostTo w w (K hist) x +
            (if h : 0 < evidence w (K hist) x then
              totalGain K n (x :: hist) (bayesUpdate w (K hist) x h) else 0))
        = evidence w (K hist) x * klPostTo w w (K hist) x
          + evidence w (K hist) x *
            (if h : 0 < evidence w (K hist) x then
              totalGain K n (x :: hist) (bayesUpdate w (K hist) x h) else 0) :=
      fun x _ => mul_add _ _ _
    change ∑ x, _ = ∑ x, _ + klDivD w v
    rw [Finset.sum_congr rfl hx, Finset.sum_congr rfl hy, Finset.sum_add_distrib,
      Finset.sum_add_distrib, hsplit]
    ring

theorem klDivD_le_crossEntropy (w v : FinDist Θ) : klDivD w v ≤ crossEntropy w v := by
  unfold klDivD crossEntropy
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun θ _ => ?_
  rcases (w.nonneg θ).eq_or_lt with hw | hw
  · rw [← hw]; simp
  · rcases (v.nonneg θ).eq_or_lt with hv | hv
    · rw [← hv]; simp
    · rw [Real.log_div hw.ne' hv.ne']
      have : w.prob θ * Real.log (w.prob θ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hw.le (Real.log_nonpos hw.le (w.prob_le_one θ))
      linarith

theorem netGain_le_crossEntropy (K : List X → Θ → FinDist X) (v : FinDist Θ) :
    ∀ (n : ℕ) (hist : List X) (w : FinDist Θ), netGain K v n hist w ≤ crossEntropy w v := by
  intro n
  induction n with
  | zero => intro hist w; exact klDivD_le_crossEntropy w v
  | succ n ih =>
    intro hist w
    have hx : ∀ x ∈ (Finset.univ : Finset X),
        evidence w (K hist) x *
          (if h : 0 < evidence w (K hist) x then
            netGain K v n (x :: hist) (bayesUpdate w (K hist) x h) else 0)
        ≤ ∑ θ, w.prob θ * ((K hist) θ).prob x * (- Real.log (v.prob θ)) := by
      intro x _
      by_cases h : 0 < evidence w (K hist) x
      · rw [dif_pos h]
        refine le_trans (mul_le_mul_of_nonneg_left (ih (x :: hist) _) h.le) (le_of_eq ?_)
        unfold crossEntropy
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun θ _ => ?_
        change evidence w (K hist) x *
            -(w.prob θ * ((K hist) θ).prob x / evidence w (K hist) x * Real.log (v.prob θ)) = _
        field_simp
      · rw [dif_neg h, mul_zero]
        have hz := mul_eq_zero_of_not_evidence_pos w (K hist) x h
        exact le_of_eq (Finset.sum_eq_zero fun θ _ => by rw [hz θ, zero_mul]).symm
    change ∑ x, _ ≤ _
    refine le_trans (Finset.sum_le_sum hx) (le_of_eq ?_)
    rw [Finset.sum_comm]
    unfold crossEntropy
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ((K hist) θ).sum_one, mul_one, mul_neg]

theorem totalGain_nonneg (K : List X → Θ → FinDist X) :
    ∀ (n : ℕ) (hist : List X) (w : FinDist Θ), 0 ≤ totalGain K n hist w := by
  intro n
  induction n with
  | zero => intro hist w; exact le_refl _
  | succ n ih =>
    intro hist w
    change 0 ≤ ∑ x, _
    refine Finset.sum_nonneg fun x _ => mul_nonneg (evidence_nonneg _ _ _)
      (add_nonneg (klPostTo_self_nonneg _ _ _) ?_)
    split
    · exact ih _ _
    · exact le_refl _

theorem totalGain_le_prior_entropy (K : List X → Θ → FinDist X) (n : ℕ) (hist : List X)
    (w : FinDist Θ) :
    0 ≤ totalGain K n hist w ∧
    totalGain K n hist w = netGain K w n hist w ∧
    totalGain K n hist w ≤ H w := by
  have heq := netGain_eq_totalGain_add K w n hist w (fun _ h => h)
  rw [klDivD_self, add_zero] at heq
  refine ⟨totalGain_nonneg K n hist w, heq.symm, ?_⟩
  rw [← heq, ← crossEntropy_self']
  exact netGain_le_crossEntropy K w n hist w

theorem predictionGain_eq_infoGain_add_kl (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    predictionGain w K x h
      = infoGain w K x h
        + klDivD (bayesUpdate w K x h)
            (bayesUpdate (bayesUpdate w K x h) K x (evidence_bayesUpdate_pos w K x h)) := by
  set post := bayesUpdate w K x h with hpost
  have h' := evidence_bayesUpdate_pos w K x h
  set ξ := evidence w K x with hξ
  set ξ' := evidence post K x with hξ'
  unfold predictionGain infoGain klDivD
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ θ ∈ (Finset.univ : Finset Θ),
      post.prob θ * Real.log (post.prob θ / w.prob θ)
        + post.prob θ * Real.log (post.prob θ / (bayesUpdate post K x h').prob θ)
        = post.prob θ * (Real.log ξ' - Real.log ξ) := by
    intro θ _
    rcases (post.nonneg θ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hpdef : post.prob θ = w.prob θ * (K θ).prob x / ξ := rfl
      obtain ⟨hw, hK⟩ := pos_of_bayesUpdate_pos w K x h θ hpos
      have e1 : post.prob θ / w.prob θ = (K θ).prob x / ξ := by
        rw [hpdef]; field_simp
      have e2 : post.prob θ / (bayesUpdate post K x h').prob θ = ξ' / (K θ).prob x := by
        change post.prob θ / (post.prob θ * (K θ).prob x / ξ') = ξ' / (K θ).prob x
        field_simp
      rw [e1, e2, Real.log_div hK.ne' h.ne', Real.log_div h'.ne' hK.ne']
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, post.sum_one, one_mul]

theorem infoGain_le_predictionGain (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : infoGain w K x h ≤ predictionGain w K x h := by
  rw [predictionGain_eq_infoGain_add_kl]
  have h' := evidence_bayesUpdate_pos w K x h
  have hkl : 0 ≤ klDivD (bayesUpdate w K x h)
      (bayesUpdate (bayesUpdate w K x h) K x h') := by
    refine klDivD_nonneg_of_absolutelyContinuous _ _ fun θ hθ => ?_
    have hθ' : (bayesUpdate w K x h).prob θ * (K θ).prob x
        / evidence (bayesUpdate w K x h) K x = 0 := hθ
    rcases div_eq_zero_iff.mp hθ' with hz | hz
    · rcases mul_eq_zero.mp hz with hz1 | hz2
      · exact hz1
      · change w.prob θ * (K θ).prob x / evidence w K x = 0
        rw [hz2, mul_zero, zero_div]
    · exact absurd hz h'.ne'
  linarith

theorem infoContent_sub_predictionGain (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    infoContent (mixJoint w K).fst x - predictionGain w K x h
      = - Real.log (evidence (bayesUpdate w K x h) K x) := by
  change - Real.log (evidence w K x) - predictionGain w K x h = _
  unfold predictionGain; ring

theorem reward_ladder (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    0 ≤ infoGain w K x h ∧
    infoGain w K x h ≤ predictionGain w K x h ∧
    predictionGain w K x h ≤ infoContent (mixJoint w K).fst x := by
  refine ⟨infoGain_nonneg w K x h, infoGain_le_predictionGain w K x h, ?_⟩
  have htop := infoContent_sub_predictionGain w K x h
  have hle : Real.log (evidence (bayesUpdate w K x h) K x) ≤ 0 :=
    Real.log_nonpos (evidence_nonneg _ K x) (evidence_le_one _ K x)
  linarith

theorem infoContent_eq_infoGain_add_posterior_infoContent (w : FinDist Θ) (K : Θ → FinDist X)
    (x : X) (h : 0 < evidence w K x) :
    infoContent (mixJoint w K).fst x
      = infoGain w K x h + ∑ θ, (bayesUpdate w K x h).prob θ * infoContent (K θ) x := by
  set post := bayesUpdate w K x h with hpost
  change - Real.log (evidence w K x) = klDivD post w + ∑ θ, post.prob θ * (- Real.log ((K θ).prob x))
  unfold klDivD
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ θ ∈ (Finset.univ : Finset Θ),
      post.prob θ * Real.log (post.prob θ / w.prob θ)
        + post.prob θ * (- Real.log ((K θ).prob x))
        = post.prob θ * (- Real.log (evidence w K x)) := by
    intro θ _
    rcases (post.nonneg θ).eq_or_lt with h0 | hpos
    · rw [← h0]; simp
    · have hpdef : post.prob θ = w.prob θ * (K θ).prob x / evidence w K x := rfl
      obtain ⟨hw, hK⟩ := pos_of_bayesUpdate_pos w K x h θ hpos
      have e1 : post.prob θ / w.prob θ = (K θ).prob x / evidence w K x := by
        rw [hpdef]; field_simp
      rw [e1, Real.log_div hK.ne' h.ne']
      ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, post.sum_one, one_mul]

theorem infoGain_eq_infoContent_of_deterministic (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (hdet : ∀ θ, (K θ).prob x = 0 ∨ (K θ).prob x = 1) :
    infoGain w K x h = infoContent (mixJoint w K).fst x ∧
    predictionGain w K x h = infoContent (mixJoint w K).fst x := by
  have hIG : infoGain w K x h = infoContent (mixJoint w K).fst x := by
    rw [infoContent_eq_infoGain_add_posterior_infoContent w K x h]
    have hz : ∑ θ, (bayesUpdate w K x h).prob θ * infoContent (K θ) x = 0 := by
      refine Finset.sum_eq_zero fun θ _ => ?_
      unfold infoContent
      rcases hdet θ with h0 | h1
      · rw [h0, Real.log_zero, neg_zero, mul_zero]
      · rw [h1, Real.log_one, neg_zero, mul_zero]
    rw [hz, add_zero]
  obtain ⟨-, h2, h3⟩ := reward_ladder w K x h
  exact ⟨hIG, le_antisymm h3 (hIG ▸ h2)⟩

theorem infoGain_predictionGain_zero_of_const_on_support (w : FinDist Θ) (K : Θ → FinDist X)
    (x : X) (h : 0 < evidence w K x) (c : ℝ) (hc : ∀ θ, 0 < w.prob θ → (K θ).prob x = c) :
    infoGain w K x h = 0 ∧ predictionGain w K x h = 0 := by
  have hb := bayesUpdate_eq_prior_of_const_on_support w K x h c hc
  refine ⟨?_, ?_⟩
  · unfold infoGain; rw [hb, klDivD_self]
  · unfold predictionGain
    have hev : evidence (bayesUpdate w K x h) K x = evidence w K x := by rw [hb]
    rw [hev, sub_self]

theorem retold_posterior_fixed (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (hdet : ∀ θ, (K θ).prob x = 0 ∨ (K θ).prob x = 1) :
    bayesUpdate (bayesUpdate w K x h) K x (evidence_bayesUpdate_pos w K x h)
      = bayesUpdate w K x h := by
  refine bayesUpdate_eq_prior_of_const_on_support (bayesUpdate w K x h) K x
    (evidence_bayesUpdate_pos w K x h) 1 ?_
  intro θ hθ
  obtain ⟨-, hK⟩ := pos_of_bayesUpdate_pos w K x h θ hθ
  rcases hdet θ with h0 | h1
  · rw [h0] at hK; exact absurd hK (lt_irrefl _)
  · exact h1

theorem retold_deterministic_zero (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (hdet : ∀ θ, (K θ).prob x = 0 ∨ (K θ).prob x = 1) :
    infoGain (bayesUpdate w K x h) K x (evidence_bayesUpdate_pos w K x h) = 0 ∧
    predictionGain (bayesUpdate w K x h) K x (evidence_bayesUpdate_pos w K x h) = 0 := by
  refine infoGain_predictionGain_zero_of_const_on_support (bayesUpdate w K x h) K x
    (evidence_bayesUpdate_pos w K x h) 1 ?_
  intro θ hθ
  obtain ⟨-, hK⟩ := pos_of_bayesUpdate_pos w K x h θ hθ
  rcases hdet θ with h0 | h1
  · rw [h0] at hK; exact absurd hK (lt_irrefl _)
  · exact h1

theorem known_joke_not_funny (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (hdet : ∀ θ, (K θ).prob x = 0 ∨ (K θ).prob x = 1)
    (hnew : evidence w K x < 1) :
    0 < infoGain w K x h ∧
    infoGain w K x h = - Real.log (evidence w K x) ∧
    infoGain (bayesUpdate w K x h) K x (evidence_bayesUpdate_pos w K x h) = 0 := by
  obtain ⟨hIG, -⟩ := infoGain_eq_infoContent_of_deterministic w K x h hdet
  have hs : infoContent (mixJoint w K).fst x = - Real.log (evidence w K x) := rfl
  have hneg : Real.log (evidence w K x) < 0 := Real.log_neg h hnew
  refine ⟨?_, by rw [hIG, hs], (retold_deterministic_zero w K x h hdet).1⟩
  rw [hIG, hs]; linarith

theorem certain_observation_zero (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (hold : evidence w K x = 1) : infoGain w K x h = 0 := by
  refine (infoGain_predictionGain_zero_of_const_on_support w K x h 1 fun θ hθ => ?_).1
  have hsum : ∑ θ', w.prob θ' * (1 - (K θ').prob x) = 0 := by
    have e : ∑ θ', w.prob θ' * (1 - (K θ').prob x) = ∑ θ', w.prob θ' - evidence w K x := by
      unfold evidence; rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun θ' _ => by ring
    rw [e, w.sum_one, hold, sub_self]
  have hnn : ∀ θ' ∈ (Finset.univ : Finset Θ), 0 ≤ w.prob θ' * (1 - (K θ').prob x) :=
    fun θ' _ => mul_nonneg (w.nonneg _) (sub_nonneg.mpr ((K θ').prob_le_one x))
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum θ (Finset.mem_univ θ)
  rcases mul_eq_zero.mp h0 with h1 | h1
  · exact absurd h1 hθ.ne'
  · linarith

theorem uniformDist_fin_two_prob (i : Fin 2) : (uniformDist (Fin 2)).prob i = 1 / 2 := by
  change (1 : ℝ) / Fintype.card (Fin 2) = 1 / 2
  rw [Fintype.card_fin]; norm_num

theorem uniformDist_fin_three_prob (i : Fin 3) : (uniformDist (Fin 3)).prob i = 1 / 3 := by
  change (1 : ℝ) / Fintype.card (Fin 3) = 1 / 3
  rw [Fintype.card_fin]; norm_num

noncomputable def leanZero : FinDist (Fin 2) where
  prob := ![3/4, 1/4]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

noncomputable def swingK : Fin 2 → FinDist (Fin 2) := ![leanZero, skewCoin]

noncomputable def fairOrConstK : Fin 3 → FinDist (Fin 2) :=
  ![uniformDist (Fin 2), dirac 0, dirac 1]

theorem swing_ev0 : evidence (uniformDist (Fin 2)) swingK 0 = 1 / 2 := by
  simp only [evidence, Fin.sum_univ_two, uniformDist_fin_two_prob, swingK, leanZero, skewCoin,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem swing_ev0_pos : 0 < evidence (uniformDist (Fin 2)) swingK 0 := by
  rw [swing_ev0]; norm_num

theorem swing_post0 (h : 0 < evidence (uniformDist (Fin 2)) swingK 0) :
    bayesUpdate (uniformDist (Fin 2)) swingK 0 h = leanZero := by
  refine FinDist.ext fun θ => ?_
  change (uniformDist (Fin 2)).prob θ * (swingK θ).prob 0
      / evidence (uniformDist (Fin 2)) swingK 0 = leanZero.prob θ
  rw [swing_ev0, uniformDist_fin_two_prob]
  fin_cases θ <;> simp [swingK, leanZero, skewCoin] <;> norm_num

theorem swing_ev0_retold : evidence leanZero swingK 0 = 5 / 8 := by
  simp only [evidence, Fin.sum_univ_two, swingK, leanZero, skewCoin,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem swing_ev1 : evidence leanZero swingK 1 = 3 / 8 := by
  simp only [evidence, Fin.sum_univ_two, swingK, leanZero, skewCoin,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

theorem swing_post1 (h : 0 < evidence leanZero swingK 1) :
    bayesUpdate leanZero swingK 1 h = uniformDist (Fin 2) := by
  refine FinDist.ext fun θ => ?_
  change leanZero.prob θ * (swingK θ).prob 1 / evidence leanZero swingK 1
      = (uniformDist (Fin 2)).prob θ
  rw [swing_ev1, uniformDist_fin_two_prob]
  fin_cases θ <;> simp [swingK, leanZero, skewCoin] <;> norm_num

theorem leanZero_ne_uniform : leanZero ≠ uniformDist (Fin 2) := by
  intro h
  have h0 : leanZero.prob 0 = (uniformDist (Fin 2)).prob 0 := by rw [h]
  rw [uniformDist_fin_two_prob] at h0
  change (3 / 4 : ℝ) = 1 / 2 at h0
  norm_num at h0

theorem swingK_zero_ne_one : swingK 0 ≠ swingK 1 := by
  intro h
  have h0 : (swingK 0).prob 0 = (swingK 1).prob 0 := by rw [h]
  change (3 / 4 : ℝ) = 1 / 4 at h0
  norm_num at h0

theorem negMulLog_pos_of_pos_of_lt_one {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < Real.negMulLog x := by
  have hl : Real.log x < 0 := Real.log_neg h0 h1
  rw [Real.negMulLog]
  nlinarith

theorem H_skewCoin_pos : 0 < H skewCoin := by
  unfold H
  rw [Fin.sum_univ_two]
  have a : skewCoin.prob 0 = 1 / 4 := rfl
  have b : skewCoin.prob 1 = 3 / 4 := rfl
  rw [a, b]
  have ha := negMulLog_pos_of_pos_of_lt_one (x := 1 / 4) (by norm_num) (by norm_num)
  have hb := negMulLog_pos_of_pos_of_lt_one (x := 3 / 4) (by norm_num) (by norm_num)
  linarith

theorem H_skewCoin_lt_log_two : H skewCoin < Real.log 2 := by
  have hfull : ∀ i, 0 < (uniformDist (Fin 2)).prob i := fun i => by
    rw [uniformDist_fin_two_prob]; norm_num
  have hne : skewCoin ≠ uniformDist (Fin 2) := by
    intro h
    have h0 : skewCoin.prob 0 = (uniformDist (Fin 2)).prob 0 := by rw [h]
    rw [uniformDist_fin_two_prob] at h0
    change (1 / 4 : ℝ) = 1 / 2 at h0
    norm_num at h0
  have := gibbs_strict skewCoin (uniformDist (Fin 2)) hfull hne
  rwa [crossEntropy_skew_flat] at this

theorem predictiveInfo_chain_strict_witness :
    0 < mutualInfo (predJoint (uniformDist (Fin 2)) swingK swingK) ∧
    mutualInfo (predJoint (uniformDist (Fin 2)) swingK swingK)
      < mutualInfo (mixJoint (uniformDist (Fin 2)) swingK) ∧
    mutualInfo (mixJoint (uniformDist (Fin 2)) swingK)
      < H (mixJoint (uniformDist (Fin 2)) swingK).fst := by
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_le_of_ne (mutualInfo_nonneg _) (fun h0 => ?_)
    have hind := (mutualInfo_eq_zero_iff_indep _).mp h0.symm
    have h00 := congrArg (fun q => q.prob (0, 0)) hind
    simp only [FinDist.prod_prob] at h00
    rw [fst_predJoint_prob, snd_predJoint_prob, swing_ev0] at h00
    have hval : (predJoint (uniformDist (Fin 2)) swingK swingK).prob (0, 0) = 5 / 16 := by
      change ∑ θ, (uniformDist (Fin 2)).prob θ * (swingK θ).prob 0 * (swingK θ).prob 0 = 5 / 16
      simp only [Fin.sum_univ_two, uniformDist_fin_two_prob, swingK, leanZero, skewCoin,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    rw [hval] at h00
    norm_num at h00
  · have hgap := expected_infoGain_sub_predictiveInfo (uniformDist (Fin 2)) swingK swingK
    have hterm : 0 < evidence (uniformDist (Fin 2)) swingK 0
        * condInfoGain (uniformDist (Fin 2)) swingK swingK 0 := by
      refine mul_pos swing_ev0_pos ?_
      unfold condInfoGain
      rw [dif_pos swing_ev0_pos, swing_post0]
      refine (interesting_iff_live_hypotheses_disagree _ _).mpr
        ⟨0, 1, ?_, ?_, swingK_zero_ne_one⟩
      · change (0 : ℝ) < 3 / 4; norm_num
      · change (0 : ℝ) < 1 / 4; norm_num
    have hsum : evidence (uniformDist (Fin 2)) swingK 0
          * condInfoGain (uniformDist (Fin 2)) swingK swingK 0
        ≤ ∑ x', evidence (uniformDist (Fin 2)) swingK x'
          * condInfoGain (uniformDist (Fin 2)) swingK swingK x' :=
      Finset.single_le_sum
        (f := fun x' => evidence (uniformDist (Fin 2)) swingK x'
          * condInfoGain (uniformDist (Fin 2)) swingK swingK x')
        (fun x' _ => mul_nonneg (evidence_nonneg _ _ _) (condInfoGain_nonneg _ _ _ _))
        (Finset.mem_univ 0)
    linarith
  · have hH := H_fst_mixJoint_eq_mutualInfo_add_condEntropy (uniformDist (Fin 2)) swingK
    have hpos : 0 < ∑ θ, (uniformDist (Fin 2)).prob θ * H (swingK θ) := by
      rw [Fin.sum_univ_two, uniformDist_fin_two_prob, uniformDist_fin_two_prob]
      have h1 : 0 ≤ H (swingK 0) := H_nonneg _
      have h2 : 0 < H (swingK 1) := H_skewCoin_pos
      linarith
    linarith

theorem infoGain_path_not_additive :
    ∃ (h0 : 0 < evidence (uniformDist (Fin 2)) swingK 0)
      (h1 : 0 < evidence (bayesUpdate (uniformDist (Fin 2)) swingK 0 h0) swingK 1),
      klDivD (bayesUpdate (bayesUpdate (uniformDist (Fin 2)) swingK 0 h0) swingK 1 h1)
          (uniformDist (Fin 2)) = 0 ∧
      0 < infoGain (uniformDist (Fin 2)) swingK 0 h0 ∧
      0 < infoGain (bayesUpdate (uniformDist (Fin 2)) swingK 0 h0) swingK 1 h1 := by
  have hfullU : ∀ i, 0 < (uniformDist (Fin 2)).prob i := fun i => by
    rw [uniformDist_fin_two_prob]; norm_num
  have hfullZ : ∀ i, 0 < leanZero.prob i := fun i => by
    fin_cases i
    · change (0 : ℝ) < 3 / 4; norm_num
    · change (0 : ℝ) < 1 / 4; norm_num
  have key : ∀ q : FinDist (Fin 2), q = leanZero → ∀ h1 : 0 < evidence q swingK 1,
      klDivD (bayesUpdate q swingK 1 h1) (uniformDist (Fin 2)) = 0 ∧
        0 < infoGain q swingK 1 h1 := by
    rintro q rfl h1
    refine ⟨by rw [swing_post1, klDivD_self], ?_⟩
    unfold infoGain
    rw [swing_post1]
    exact klDivD_pos _ _ hfullZ (Ne.symm leanZero_ne_uniform)
  have h1 : 0 < evidence (bayesUpdate (uniformDist (Fin 2)) swingK 0 swing_ev0_pos) swingK 1 := by
    rw [swing_post0, swing_ev1]; norm_num
  obtain ⟨hnet, hstep2⟩ := key _ (swing_post0 _) h1
  refine ⟨swing_ev0_pos, h1, hnet, ?_, hstep2⟩
  unfold infoGain
  rw [swing_post0]
  exact klDivD_pos _ _ hfullU leanZero_ne_uniform

theorem fairOrConst_ev (x : Fin 2) : evidence (uniformDist (Fin 3)) fairOrConstK x = 1 / 2 := by
  fin_cases x <;>
    simp [evidence, Fin.sum_univ_three, uniformDist_fin_three_prob, fairOrConstK,
      uniformDist_fin_two_prob, dirac_prob] <;> norm_num

theorem fairOrConst_ev_pos (x : Fin 2) : 0 < evidence (uniformDist (Fin 3)) fairOrConstK x := by
  rw [fairOrConst_ev]; norm_num

theorem fairOrConst_predAfter (x x' : Fin 2) :
    predAfter (uniformDist (Fin 3)) fairOrConstK fairOrConstK x x'
      = if x = x' then 5 / 6 else 1 / 6 := by
  unfold predAfter
  rw [dif_pos (fairOrConst_ev_pos x)]
  change ∑ θ, ((uniformDist (Fin 3)).prob θ * (fairOrConstK θ).prob x
      / evidence (uniformDist (Fin 3)) fairOrConstK x) * (fairOrConstK θ).prob x' = _
  rw [fairOrConst_ev]
  fin_cases x <;> fin_cases x' <;>
    simp [Fin.sum_univ_three, uniformDist_fin_three_prob, fairOrConstK,
      uniformDist_fin_two_prob, dirac_prob] <;> norm_num

theorem saving_negative_under_truth :
    ∑ p : Fin 2 × Fin 2, (fairOrConstK 0).prob p.1 * (fairOrConstK 0).prob p.2 *
        ((- Real.log (evidence (uniformDist (Fin 3)) fairOrConstK p.2))
          - (- Real.log (predAfter (uniformDist (Fin 3)) fairOrConstK fairOrConstK p.1 p.2)))
      < 0 := by
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, fairOrConst_ev, fairOrConst_predAfter]
  have h56 : Real.log (5 / 6) + (Real.log 2 + Real.log 2) < Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num),
      ← Real.log_mul (by norm_num) (by norm_num)]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  simp [fairOrConstK, uniformDist_fin_two_prob]
  linarith [h56]

theorem dirac_ev (x : Fin 2) :
    evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x = 1 / 2 := by
  fin_cases x <;> simp [evidence, uniformDist_fin_two_prob, dirac_prob]

theorem split_fails_without_ac :
    ∑ x, evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x
        * klPostTo (uniformDist (Fin 2)) (dirac 0) (fun θ : Fin 2 => dirac θ) x
      ≠ ∑ x, evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x
          * klPostTo (uniformDist (Fin 2)) (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x
        + klDivD (uniformDist (Fin 2)) (dirac 0) := by
  have hk : ∀ (v : FinDist (Fin 2)) (x : Fin 2),
      klPostTo (uniformDist (Fin 2)) v (fun θ : Fin 2 => dirac θ) x
        = ∑ θ, ((uniformDist (Fin 2)).prob θ * (dirac θ : FinDist (Fin 2)).prob x / (1 / 2)) *
            Real.log ((uniformDist (Fin 2)).prob θ * (dirac θ : FinDist (Fin 2)).prob x
              / (1 / 2) / v.prob θ) := by
    intro v x
    unfold klPostTo
    rw [dif_pos (by rw [dirac_ev]; norm_num)]
    change ∑ θ, ((uniformDist (Fin 2)).prob θ * (dirac θ : FinDist (Fin 2)).prob x
          / evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x) *
          Real.log ((uniformDist (Fin 2)).prob θ * (dirac θ : FinDist (Fin 2)).prob x
          / evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x / v.prob θ) = _
    rw [dirac_ev]
  have hL : ∑ x, evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x
      * klPostTo (uniformDist (Fin 2)) (dirac 0) (fun θ : Fin 2 => dirac θ) x = 0 := by
    simp only [Fin.sum_univ_two, dirac_ev, hk]
    simp [uniformDist_fin_two_prob, dirac_prob]
  have hR : ∑ x, evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x
      * klPostTo (uniformDist (Fin 2)) (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) x
        + klDivD (uniformDist (Fin 2)) (dirac 0) = 1 / 2 * Real.log 2 := by
    simp only [Fin.sum_univ_two, dirac_ev, hk, klDivD]
    simp [uniformDist_fin_two_prob, dirac_prob]
  rw [hL, hR]
  have := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  linarith

theorem swing_infoGain :
    infoGain (uniformDist (Fin 2)) swingK 0 swing_ev0_pos = 3 / 4 * Real.log 3 - Real.log 2 := by
  unfold infoGain
  rw [swing_post0]
  unfold klDivD
  rw [Fin.sum_univ_two, uniformDist_fin_two_prob, uniformDist_fin_two_prob]
  have a0 : leanZero.prob 0 = 3 / 4 := rfl
  have a1 : leanZero.prob 1 = 1 / 4 := rfl
  have l32 : Real.log (3 / 2) = Real.log 3 - Real.log 2 :=
    Real.log_div (by norm_num) (by norm_num)
  have l12 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [a0, a1, show (3 / 4 : ℝ) / (1 / 2) = 3 / 2 by norm_num,
    show (1 / 4 : ℝ) / (1 / 2) = 1 / 2 by norm_num, l32, l12]
  ring

theorem swing_predictionGain :
    predictionGain (uniformDist (Fin 2)) swingK 0 swing_ev0_pos
      = Real.log 5 - 2 * Real.log 2 := by
  unfold predictionGain
  rw [swing_post0, swing_ev0_retold, swing_ev0]
  have l58 : Real.log (5 / 8) = Real.log 5 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have l12 : Real.log (1 / 2) = - Real.log 2 := by rw [one_div, Real.log_inv]
  rw [l58, l12]
  ring

theorem reward_ladder_strict_witness :
    0 < infoGain (uniformDist (Fin 2)) swingK 0 swing_ev0_pos ∧
    infoGain (uniformDist (Fin 2)) swingK 0 swing_ev0_pos
      < predictionGain (uniformDist (Fin 2)) swingK 0 swing_ev0_pos ∧
    predictionGain (uniformDist (Fin 2)) swingK 0 swing_ev0_pos
      < infoContent (mixJoint (uniformDist (Fin 2)) swingK).fst 0 := by
  have hs : infoContent (mixJoint (uniformDist (Fin 2)) swingK).fst 0 = Real.log 2 := by
    change - Real.log (evidence (uniformDist (Fin 2)) swingK 0) = Real.log 2
    rw [swing_ev0, one_div, Real.log_inv, neg_neg]
  rw [swing_infoGain, swing_predictionGain, hs]
  have l16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have l27 : Real.log 27 = 3 * Real.log 3 := by
    rw [show (27 : ℝ) = 3 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have l432 : Real.log 432 = 3 * Real.log 3 + 4 * Real.log 2 := by
    rw [show (432 : ℝ) = 27 * 16 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      l27, l16]
  have l625 : Real.log 625 = 4 * Real.log 5 := by
    rw [show (625 : ℝ) = 5 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have l8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; push_cast; ring
  have i1 : Real.log 16 < Real.log 27 := Real.log_lt_log (by norm_num) (by norm_num)
  have i2 : Real.log 432 < Real.log 625 := Real.log_lt_log (by norm_num) (by norm_num)
  have i3 : Real.log 5 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem fst_mixJoint_const (w : FinDist Θ) (k : FinDist X) :
    (mixJoint w (fun _ => k)).fst = k := by
  refine FinDist.ext fun x => ?_
  change ∑ θ, w.prob θ * k.prob x = k.prob x
  rw [← Finset.sum_mul, w.sum_one, one_mul]

theorem expected_surprisal_and_expected_infoGain_rank_oppositely :
    ∃ KA KB : Fin 2 → FinDist (Fin 2),
      H (mixJoint skewCoin KB).fst < H (mixJoint skewCoin KA).fst ∧
      mutualInfo (mixJoint skewCoin KA) < mutualInfo (mixJoint skewCoin KB) := by
  refine ⟨fun _ => uniformDist (Fin 2), fun θ => dirac θ, ?_, ?_⟩
  · rw [fst_mixJoint_const, H_uniform_eq_log_card]
    have hf : (mixJoint skewCoin (fun θ => dirac θ)).fst = skewCoin := fst_reveal skewCoin
    rw [hf, Fintype.card_fin]
    exact_mod_cast H_skewCoin_lt_log_two
  · rw [mutualInfo_mixJoint_const]
    have hm : mutualInfo (mixJoint skewCoin (fun θ => dirac θ)) = H skewCoin :=
      mutualInfo_reveal skewCoin
    rw [hm]
    exact H_skewCoin_pos

theorem known_joke_witness :
    ∃ h : 0 < evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) 0,
      infoGain (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) 0 h = Real.log 2 ∧
      infoGain (bayesUpdate (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) 0 h)
        (fun θ : Fin 2 => dirac θ) 0
        (evidence_bayesUpdate_pos (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) 0 h) = 0 := by
  have hev := dirac_ev 0
  have h : 0 < evidence (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ) 0 := by
    rw [hev]; norm_num
  have hdet : ∀ θ : Fin 2, (dirac θ : FinDist (Fin 2)).prob 0 = 0
      ∨ (dirac θ : FinDist (Fin 2)).prob 0 = 1 := by
    intro θ; fin_cases θ <;> simp [dirac_prob]
  obtain ⟨-, h2, h3⟩ := known_joke_not_funny (uniformDist (Fin 2)) (fun θ : Fin 2 => dirac θ)
    0 h hdet (by rw [hev]; norm_num)
  refine ⟨h, ?_, h3⟩
  rw [h2, hev, one_div, Real.log_inv, neg_neg]

theorem retold_noisy_still_informative :
    ∃ h : 0 < evidence (uniformDist (Fin 2)) swingK 0,
      0 < infoGain (bayesUpdate (uniformDist (Fin 2)) swingK 0 h) swingK 0
        (evidence_bayesUpdate_pos (uniformDist (Fin 2)) swingK 0 h) := by
  have key : ∀ q : FinDist (Fin 2), q = leanZero → ∀ h' : 0 < evidence q swingK 0,
      0 < infoGain q swingK 0 h' := by
    rintro q rfl h'
    unfold infoGain
    apply klDivD_pos
    · intro i
      fin_cases i
      · change (0 : ℝ) < 3 / 4; norm_num
      · change (0 : ℝ) < 1 / 4; norm_num
    · intro heq
      have h0 : (bayesUpdate leanZero swingK 0 h').prob 0 = leanZero.prob 0 := by rw [heq]
      have hdef : (bayesUpdate leanZero swingK 0 h').prob 0
          = leanZero.prob 0 * (swingK 0).prob 0 / evidence leanZero swingK 0 := rfl
      have a0 : leanZero.prob 0 = 3 / 4 := rfl
      have k0 : (swingK 0).prob 0 = 3 / 4 := rfl
      rw [hdef, swing_ev0_retold, a0, k0] at h0
      norm_num at h0
  exact ⟨swing_ev0_pos, key _ (swing_post0 _) _⟩

noncomputable def forkK : Fin 2 → FinDist (Fin 3) :=
  ![⟨![1/2, 1/2, 0], fun i => by fin_cases i <;> simp,
      by rw [Fin.sum_univ_three]; change (1 / 2 : ℝ) + 1 / 2 + 0 = 1; norm_num⟩,
    ⟨![1/2, 0, 1/2], fun i => by fin_cases i <;> simp,
      by rw [Fin.sum_univ_three]; change (1 / 2 : ℝ) + 0 + 1 / 2 = 1; norm_num⟩]

theorem zero_gains_with_hypothesis_dependent_likelihood :
    forkK 0 ≠ forkK 1 ∧ ∃ h : 0 < evidence (uniformDist (Fin 2)) forkK 0,
      infoGain (uniformDist (Fin 2)) forkK 0 h = 0 ∧
      predictionGain (uniformDist (Fin 2)) forkK 0 h = 0 := by
  have hc : ∀ θ : Fin 2, 0 < (uniformDist (Fin 2)).prob θ → (forkK θ).prob 0 = 1 / 2 := by
    intro θ _; fin_cases θ <;> rfl
  have hev : 0 < evidence (uniformDist (Fin 2)) forkK 0 := by
    have hval : evidence (uniformDist (Fin 2)) forkK 0 = 1 / 2 := by
      simp only [evidence, Fin.sum_univ_two, uniformDist_fin_two_prob]
      rw [hc 0 (by rw [uniformDist_fin_two_prob]; norm_num),
        hc 1 (by rw [uniformDist_fin_two_prob]; norm_num)]
      norm_num
    rw [hval]; norm_num
  refine ⟨?_, hev, infoGain_predictionGain_zero_of_const_on_support _ forkK 0 hev (1 / 2) hc⟩
  intro heq
  have h1 : (forkK 0).prob 1 = (forkK 1).prob 1 := by rw [heq]
  change (1 / 2 : ℝ) = 0 at h1
  norm_num at h1

example : 0 ≤ ∑ p : Fin 2 × Fin 2,
    (predJoint (uniformDist (Fin 3)) fairOrConstK fairOrConstK).prob p *
      ((- Real.log (evidence (uniformDist (Fin 3)) fairOrConstK p.2))
        - (- Real.log (predAfter (uniformDist (Fin 3)) fairOrConstK fairOrConstK p.1 p.2))) :=
  (expected_logLoss_saving_bounds (uniformDist (Fin 3)) fairOrConstK fairOrConstK).1

example (w : FinDist Unit) (K : Unit → FinDist X) (x : X) (h : 0 < evidence w K x) :
    infoGain w K x h = 0 ∧ predictionGain w K x h = 0 :=
  infoGain_predictionGain_zero_of_const_on_support w K x h ((K ()).prob x)
    (fun θ _ => by cases θ; rfl)

example : totalGain (fun _ => fairOrConstK) 0 [] (uniformDist (Fin 3)) = 0 := rfl

example (n : ℕ) : totalGain (fun _ => fairOrConstK) n [] (uniformDist (Fin 3)) ≤ Real.log 3 := by
  have h := (totalGain_le_prior_entropy (fun _ => fairOrConstK) n [] (uniformDist (Fin 3))).2.2
  rwa [H_uniform_eq_log_card, Fintype.card_fin, Nat.cast_ofNat] at h

example (w : FinDist (Fin 2)) :
    totalGain (fun _ θ => (dirac θ : FinDist (Fin 2))) 1 [] w = H w := by
  rw [← mutualInfo_reveal w]
  change _ = mutualInfo (mixJoint w fun θ => (dirac θ : FinDist (Fin 2)))
  rw [← expected_infoGain_eq_mutualInfo]
  change ∑ x, evidence w (fun θ => (dirac θ : FinDist (Fin 2))) x *
      (klPostTo w w (fun θ => (dirac θ : FinDist (Fin 2))) x +
        (if h : 0 < evidence w (fun θ => (dirac θ : FinDist (Fin 2))) x then
          totalGain (fun _ θ => (dirac θ : FinDist (Fin 2))) 0 [x]
            (bayesUpdate w (fun θ => (dirac θ : FinDist (Fin 2))) x h) else 0)) = _
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : 0 < evidence w (fun θ => (dirac θ : FinDist (Fin 2))) x
  · rw [dif_pos h, dif_pos h, klPostTo_self_eq _ _ x h]
    change _ * (_ + 0) = _
    rw [add_zero]
  · rw [dif_neg h, dif_neg h, mul_add, mul_zero, add_zero]
    unfold klPostTo; rw [dif_neg h, mul_zero]

example : mutualInfo (predJoint (uniformDist (Fin 2)) swingK (fun _ => uniformDist (Fin 2))) = 0 :=
  predictiveInfo_const_future _ _ _

end PhysProof.InformationTheory.CuriosityRewards

namespace PhysProof.InformationTheory.CuriosityRewards
assert_no_sorry mul_eq_zero_of_not_evidence_pos
assert_no_sorry condInfoGain_nonneg
assert_no_sorry predJoint_eq_mixJoint
assert_no_sorry fst_predJoint
assert_no_sorry snd_predJoint
assert_no_sorry fst_predJoint_prob
assert_no_sorry snd_predJoint_prob
assert_no_sorry expected_infoGain_sub_predictiveInfo
assert_no_sorry predictiveInfo_le_expected_infoGain
assert_no_sorry predictiveInfo_chain
assert_no_sorry predictiveInfo_const_future
assert_no_sorry predictiveInfo_eq_expected_logLoss_saving
assert_no_sorry expected_logLoss_saving_bounds
assert_no_sorry klPostTo_self_eq
assert_no_sorry expected_klPostTo_split
assert_no_sorry bayesUpdate_ac
assert_no_sorry klPostTo_self_nonneg
assert_no_sorry netGain_eq_totalGain_add
assert_no_sorry klDivD_le_crossEntropy
assert_no_sorry netGain_le_crossEntropy
assert_no_sorry totalGain_nonneg
assert_no_sorry totalGain_le_prior_entropy
assert_no_sorry predictionGain_eq_infoGain_add_kl
assert_no_sorry infoGain_le_predictionGain
assert_no_sorry infoContent_sub_predictionGain
assert_no_sorry reward_ladder
assert_no_sorry infoContent_eq_infoGain_add_posterior_infoContent
assert_no_sorry infoGain_eq_infoContent_of_deterministic
assert_no_sorry infoGain_predictionGain_zero_of_const_on_support
assert_no_sorry retold_posterior_fixed
assert_no_sorry retold_deterministic_zero
assert_no_sorry known_joke_not_funny
assert_no_sorry certain_observation_zero
assert_no_sorry uniformDist_fin_two_prob
assert_no_sorry uniformDist_fin_three_prob
assert_no_sorry swing_ev0
assert_no_sorry swing_ev0_pos
assert_no_sorry swing_post0
assert_no_sorry swing_ev0_retold
assert_no_sorry swing_ev1
assert_no_sorry swing_post1
assert_no_sorry leanZero_ne_uniform
assert_no_sorry swingK_zero_ne_one
assert_no_sorry negMulLog_pos_of_pos_of_lt_one
assert_no_sorry H_skewCoin_pos
assert_no_sorry H_skewCoin_lt_log_two
assert_no_sorry predictiveInfo_chain_strict_witness
assert_no_sorry infoGain_path_not_additive
assert_no_sorry fairOrConst_ev
assert_no_sorry fairOrConst_ev_pos
assert_no_sorry fairOrConst_predAfter
assert_no_sorry saving_negative_under_truth
assert_no_sorry dirac_ev
assert_no_sorry split_fails_without_ac
assert_no_sorry swing_infoGain
assert_no_sorry swing_predictionGain
assert_no_sorry reward_ladder_strict_witness
assert_no_sorry fst_mixJoint_const
assert_no_sorry expected_surprisal_and_expected_infoGain_rank_oppositely
assert_no_sorry known_joke_witness
assert_no_sorry retold_noisy_still_informative
assert_no_sorry zero_gains_with_hypothesis_dependent_likelihood
assert_pure_kernel predJoint
assert_pure_kernel condPast
assert_pure_kernel condInfoGain
assert_pure_kernel predAfter
assert_pure_kernel klPostTo
assert_pure_kernel totalGain
assert_pure_kernel netGain
assert_pure_kernel predictionGain
assert_pure_kernel leanZero
assert_pure_kernel swingK
assert_pure_kernel fairOrConstK
assert_pure_kernel forkK
assert_pure_kernel mul_eq_zero_of_not_evidence_pos
assert_pure_kernel condInfoGain_nonneg
assert_pure_kernel predJoint_eq_mixJoint
assert_pure_kernel fst_predJoint
assert_pure_kernel snd_predJoint
assert_pure_kernel fst_predJoint_prob
assert_pure_kernel snd_predJoint_prob
assert_pure_kernel expected_infoGain_sub_predictiveInfo
assert_pure_kernel predictiveInfo_le_expected_infoGain
assert_pure_kernel predictiveInfo_chain
assert_pure_kernel predictiveInfo_const_future
assert_pure_kernel predictiveInfo_eq_expected_logLoss_saving
assert_pure_kernel expected_logLoss_saving_bounds
assert_pure_kernel klPostTo_self_eq
assert_pure_kernel expected_klPostTo_split
assert_pure_kernel bayesUpdate_ac
assert_pure_kernel klPostTo_self_nonneg
assert_pure_kernel netGain_eq_totalGain_add
assert_pure_kernel klDivD_le_crossEntropy
assert_pure_kernel netGain_le_crossEntropy
assert_pure_kernel totalGain_nonneg
assert_pure_kernel totalGain_le_prior_entropy
assert_pure_kernel predictionGain_eq_infoGain_add_kl
assert_pure_kernel infoGain_le_predictionGain
assert_pure_kernel infoContent_sub_predictionGain
assert_pure_kernel reward_ladder
assert_pure_kernel infoContent_eq_infoGain_add_posterior_infoContent
assert_pure_kernel infoGain_eq_infoContent_of_deterministic
assert_pure_kernel infoGain_predictionGain_zero_of_const_on_support
assert_pure_kernel retold_posterior_fixed
assert_pure_kernel retold_deterministic_zero
assert_pure_kernel known_joke_not_funny
assert_pure_kernel certain_observation_zero
assert_pure_kernel uniformDist_fin_two_prob
assert_pure_kernel uniformDist_fin_three_prob
assert_pure_kernel swing_ev0
assert_pure_kernel swing_ev0_pos
assert_pure_kernel swing_post0
assert_pure_kernel swing_ev0_retold
assert_pure_kernel swing_ev1
assert_pure_kernel swing_post1
assert_pure_kernel leanZero_ne_uniform
assert_pure_kernel swingK_zero_ne_one
assert_pure_kernel negMulLog_pos_of_pos_of_lt_one
assert_pure_kernel H_skewCoin_pos
assert_pure_kernel H_skewCoin_lt_log_two
assert_pure_kernel predictiveInfo_chain_strict_witness
assert_pure_kernel infoGain_path_not_additive
assert_pure_kernel fairOrConst_ev
assert_pure_kernel fairOrConst_ev_pos
assert_pure_kernel fairOrConst_predAfter
assert_pure_kernel saving_negative_under_truth
assert_pure_kernel dirac_ev
assert_pure_kernel split_fails_without_ac
assert_pure_kernel swing_infoGain
assert_pure_kernel swing_predictionGain
assert_pure_kernel reward_ladder_strict_witness
assert_pure_kernel fst_mixJoint_const
assert_pure_kernel expected_surprisal_and_expected_infoGain_rank_oppositely
assert_pure_kernel known_joke_witness
assert_pure_kernel retold_noisy_still_informative
assert_pure_kernel zero_gains_with_hypothesis_dependent_likelihood
end PhysProof.InformationTheory.CuriosityRewards
