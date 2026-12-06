import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.JointDistribution

/-! Bayes Mixture (posterior, information gain, Lindley's zero set) — The first Bayesian layer in this tree over the in-house finite-distribution (FinDist) subtree, as infrastructure. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.Bayes

open Real Finset
open scoped BigOperators

variable {X Θ : Type*} [Fintype X] [Fintype Θ]

noncomputable def mixJoint (w : FinDist Θ) (K : Θ → FinDist X) : FinDist (X × Θ) where
  prob := fun p => w.prob p.2 * (K p.2).prob p.1
  nonneg := fun p => mul_nonneg (w.nonneg _) ((K p.2).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type_right]
    have : ∀ θ ∈ (Finset.univ : Finset Θ),
        ∑ x, w.prob θ * (K θ).prob x = w.prob θ := by
      intro θ _
      rw [← Finset.mul_sum, (K θ).sum_one, mul_one]
    rw [Finset.sum_congr rfl this]
    exact w.sum_one

noncomputable def evidence (w : FinDist Θ) (K : Θ → FinDist X) (x : X) : ℝ :=
  ∑ θ, w.prob θ * (K θ).prob x

noncomputable def bayesUpdate (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : FinDist Θ where
  prob := fun θ => w.prob θ * (K θ).prob x / evidence w K x
  nonneg := fun θ => div_nonneg (mul_nonneg (w.nonneg _) ((K θ).nonneg _)) h.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self h.ne'

noncomputable def infoGain (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : ℝ :=
  klDivD (bayesUpdate w K x h) w

theorem evidence_nonneg (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    0 ≤ evidence w K x :=
  Finset.sum_nonneg fun θ _ => mul_nonneg (w.nonneg _) ((K θ).nonneg _)

theorem evidence_le_one (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    evidence w K x ≤ 1 := by
  calc evidence w K x ≤ ∑ θ, w.prob θ * 1 :=
        Finset.sum_le_sum fun θ _ =>
          mul_le_mul_of_nonneg_left ((K θ).prob_le_one x) (w.nonneg θ)
    _ = 1 := by simp only [mul_one]; exact w.sum_one

@[simp] theorem snd_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) :
    (mixJoint w K).snd = w := by
  refine FinDist.ext fun θ => ?_
  change ∑ x, w.prob θ * (K θ).prob x = w.prob θ
  rw [← Finset.mul_sum, (K θ).sum_one, mul_one]

theorem fst_mixJoint_prob (w : FinDist Θ) (K : Θ → FinDist X) (x : X) :
    (mixJoint w K).fst.prob x = evidence w K x := rfl

theorem exists_evidence_pos (w : FinDist Θ) (K : Θ → FinDist X) :
    ∃ x, 0 < evidence w K x :=
  (mixJoint w K).fst.exists_pos

theorem pos_of_bayesUpdate_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (θ : Θ) (hpos : 0 < (bayesUpdate w K x h).prob θ) :
    0 < w.prob θ ∧ 0 < (K θ).prob x := by
  have hpdef : (bayesUpdate w K x h).prob θ = w.prob θ * (K θ).prob x / evidence w K x := rfl
  have hnum : 0 < w.prob θ * (K θ).prob x := by
    by_contra hcon
    have h0 : w.prob θ * (K θ).prob x = 0 :=
      le_antisymm (not_lt.mp hcon) (mul_nonneg (w.nonneg _) ((K θ).nonneg _))
    rw [hpdef, h0, zero_div] at hpos
    exact lt_irrefl _ hpos
  constructor
  · rcases (w.nonneg θ).eq_or_lt with h0 | hp
    · rw [← h0, zero_mul] at hnum; exact absurd hnum (lt_irrefl _)
    · exact hp
  · rcases ((K θ).nonneg x).eq_or_lt with h0 | hp
    · rw [← h0, mul_zero] at hnum; exact absurd hnum (lt_irrefl _)
    · exact hp

theorem evidence_bayesUpdate_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : 0 < evidence (bayesUpdate w K x h) K x := by
  obtain ⟨θ, -, hθ⟩ : ∃ θ ∈ (Finset.univ : Finset Θ), 0 < w.prob θ * (K θ).prob x := by
    by_contra hcon
    have hall : ∀ θ ∈ (Finset.univ : Finset Θ), w.prob θ * (K θ).prob x ≤ 0 :=
      fun θ hθ => not_lt.mp fun hlt => hcon ⟨θ, hθ, hlt⟩
    have : evidence w K x ≤ 0 := Finset.sum_nonpos hall
    linarith
  have hK : 0 < (K θ).prob x := by
    rcases ((K θ).nonneg x).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero] at hθ; exact absurd hθ (lt_irrefl _)
    · exact hpos
  have hterm : 0 < (bayesUpdate w K x h).prob θ * (K θ).prob x :=
    mul_pos (div_pos hθ h) hK
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum
      (f := fun θ' => (bayesUpdate w K x h).prob θ' * (K θ').prob x)
      (fun θ' _ => mul_nonneg ((bayesUpdate w K x h).nonneg _) ((K θ').nonneg _))
      (Finset.mem_univ θ))

theorem infoGain_nonneg (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) : 0 ≤ infoGain w K x h := by
  refine klDivD_nonneg_of_absolutelyContinuous _ _ fun θ hθ => ?_
  change w.prob θ * (K θ).prob x / evidence w K x = 0
  rw [hθ, zero_mul, zero_div]

theorem bayesUpdate_eq_prior_of_const_on_support (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) (c : ℝ) (hc : ∀ θ, 0 < w.prob θ → (K θ).prob x = c) :
    bayesUpdate w K x h = w := by
  have hev : evidence w K x = c := by
    unfold evidence
    have : ∀ θ ∈ (Finset.univ : Finset Θ), w.prob θ * (K θ).prob x = w.prob θ * c := by
      intro θ _
      rcases (w.nonneg θ).eq_or_lt with h0 | hp
      · rw [← h0, zero_mul, zero_mul]
      · rw [hc θ hp]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, w.sum_one, one_mul]
  have hcpos : 0 < c := hev ▸ h
  refine FinDist.ext fun θ => ?_
  change w.prob θ * (K θ).prob x / evidence w K x = w.prob θ
  rw [hev]
  rcases (w.nonneg θ).eq_or_lt with h0 | hp
  · rw [← h0, zero_mul, zero_div]
  · rw [hc θ hp]; exact mul_div_cancel_right₀ _ hcpos.ne'

theorem bayesUpdate_const (w : FinDist Θ) (k : FinDist X) (x : X)
    (h : 0 < evidence w (fun _ => k) x) :
    bayesUpdate w (fun _ => k) x h = w :=
  bayesUpdate_eq_prior_of_const_on_support w (fun _ => k) x h (k.prob x) (fun _ _ => rfl)

section Joint
variable {α β : Type*} [Fintype α] [Fintype β]

noncomputable def condSnd (d : FinDist (α × β)) (a : α) (h : 0 < d.fst.prob a) : FinDist β where
  prob := fun b => d.prob (a, b) / d.fst.prob a
  nonneg := fun b => div_nonneg (d.nonneg _) h.le
  sum_one := by
    rw [← Finset.sum_div]
    exact div_self h.ne'

noncomputable def bayesSurprise (d : FinDist (α × β)) (a : α) : ℝ :=
  if h : 0 < d.fst.prob a then klDivD (condSnd d a h) d.snd else 0

theorem bayesSurprise_nonneg (d : FinDist (α × β)) (a : α) : 0 ≤ bayesSurprise d a := by
  unfold bayesSurprise
  by_cases h : 0 < d.fst.prob a
  · rw [dif_pos h]
    refine klDivD_nonneg_of_absolutelyContinuous _ _ fun b hb => ?_
    have hab : d.prob (a, b) = 0 := le_antisymm (hb ▸ d.prob_le_snd a b) (d.nonneg _)
    change d.prob (a, b) / d.fst.prob a = 0
    rw [hab, zero_div]
  · rw [dif_neg h]

end Joint

theorem condSnd_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    condSnd (mixJoint w K) x ((fst_mixJoint_prob w K x).symm ▸ h) = bayesUpdate w K x h := by
  refine FinDist.ext fun θ => ?_
  rfl

theorem bayesSurprise_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    bayesSurprise (mixJoint w K) x = infoGain w K x h := by
  have hpos : 0 < (mixJoint w K).fst.prob x := (fst_mixJoint_prob w K x).symm ▸ h
  unfold bayesSurprise infoGain
  rw [dif_pos hpos, snd_mixJoint]
  exact congrArg (fun q => klDivD q w) (condSnd_mixJoint w K x h)

theorem bayesSurprise_mixJoint_of_not_pos (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : ¬ 0 < evidence w K x) : bayesSurprise (mixJoint w K) x = 0 := by
  unfold bayesSurprise
  rw [dif_neg (by rw [fst_mixJoint_prob]; exact h)]

theorem H_mixJoint (w : FinDist Θ) (K : Θ → FinDist X) :
    H (mixJoint w K) = H w + ∑ θ, w.prob θ * H (K θ) := by
  unfold H
  rw [Fintype.sum_prod_type_right]
  have h1 : ∀ θ ∈ (Finset.univ : Finset Θ),
      ∑ x, Real.negMulLog ((mixJoint w K).prob (x, θ))
        = Real.negMulLog (w.prob θ)
          + w.prob θ * ∑ x, Real.negMulLog ((K θ).prob x) := by
    intro θ _
    have hterm : ∀ x ∈ (Finset.univ : Finset X),
        Real.negMulLog ((mixJoint w K).prob (x, θ))
          = (K θ).prob x * Real.negMulLog (w.prob θ)
            + w.prob θ * Real.negMulLog ((K θ).prob x) :=
      fun x _ => Real.negMulLog_mul (w.prob θ) ((K θ).prob x)
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul,
      (K θ).sum_one, one_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]

theorem H_fst_mixJoint_eq_mutualInfo_add_condEntropy (w : FinDist Θ) (K : Θ → FinDist X) :
    H (mixJoint w K).fst = mutualInfo (mixJoint w K) + ∑ θ, w.prob θ * H (K θ) := by
  unfold mutualInfo
  rw [snd_mixJoint, H_mixJoint]
  ring

section Joint
variable {α β : Type*} [Fintype α] [Fintype β]

theorem expected_bayesSurprise_eq_mutualInfo (d : FinDist (α × β)) :
    ∑ a, d.fst.prob a * bayesSurprise d a = mutualInfo d := by
  rw [mutualInfo_eq_klDivD_prod]
  unfold klDivD
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold bayesSurprise
  by_cases h : 0 < d.fst.prob a
  · rw [dif_pos h]
    unfold klDivD
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    change d.fst.prob a * (d.prob (a, b) / d.fst.prob a
        * Real.log (d.prob (a, b) / d.fst.prob a / d.snd.prob b))
      = d.prob (a, b) * Real.log (d.prob (a, b) / (d.fst.prob a * d.snd.prob b))
    rw [div_div, ← mul_assoc, mul_div_cancel₀ _ h.ne']
  · rw [dif_neg h]
    have h0 : d.fst.prob a = 0 := le_antisymm (not_lt.mp h) (d.fst.nonneg a)
    rw [mul_zero]
    symm
    refine Finset.sum_eq_zero fun b _ => ?_
    have hb : d.prob (a, b) = 0 := le_antisymm (h0 ▸ d.prob_le_fst a b) (d.nonneg _)
    rw [hb, zero_mul]

end Joint

theorem expected_infoGain_eq_mutualInfo (w : FinDist Θ) (K : Θ → FinDist X) :
    ∑ x, evidence w K x * (if h : 0 < evidence w K x then infoGain w K x h else 0)
      = mutualInfo (mixJoint w K) := by
  rw [← expected_bayesSurprise_eq_mutualInfo]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [fst_mixJoint_prob]
  by_cases h : 0 < evidence w K x
  · rw [dif_pos h, bayesSurprise_mixJoint w K x h]
  · rw [dif_neg h, bayesSurprise_mixJoint_of_not_pos w K x h]

theorem expected_infoContent_eq_expected_bayesSurprise_add_condEntropy
    (w : FinDist Θ) (K : Θ → FinDist X) :
    ∑ x, evidence w K x * infoContent (mixJoint w K).fst x
      = ∑ x, evidence w K x * bayesSurprise (mixJoint w K) x
        + ∑ θ, w.prob θ * H (K θ) := by
  have h1 : ∑ x, evidence w K x * infoContent (mixJoint w K).fst x = H (mixJoint w K).fst :=
    (H_eq_expected_surprisal (mixJoint w K).fst).symm
  have h2 : ∑ x, evidence w K x * bayesSurprise (mixJoint w K) x = mutualInfo (mixJoint w K) :=
    expected_bayesSurprise_eq_mutualInfo (mixJoint w K)
  rw [h1, h2, H_fst_mixJoint_eq_mutualInfo_add_condEntropy]

section Joint
variable {α β : Type*} [Fintype α] [Fintype β]

theorem klDivD_eq_zero_iff_of_ac (p q : FinDist α)
    (hac : ∀ i, q.prob i = 0 → p.prob i = 0) : klDivD p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hnn : ∀ i ∈ (Finset.univ : Finset α),
        0 ≤ p.prob i * Real.log (p.prob i / q.prob i) - (p.prob i - q.prob i) := by
      intro i _
      rcases (q.nonneg i).eq_or_lt with hqi | hqi
      · rw [← hqi, hac i hqi.symm]; simp only [zero_mul, sub_self, le_refl]
      · exact sub_nonneg.mpr (sub_le_mul_log_div (p.nonneg i) hqi)
    have hslack : ∑ i, (p.prob i * Real.log (p.prob i / q.prob i)
        - (p.prob i - q.prob i)) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∑ i, (p.prob i - q.prob i) = 0 := by
        rw [Finset.sum_sub_distrib, p.sum_one, q.sum_one, sub_self]
      have h2 : ∑ i, p.prob i * Real.log (p.prob i / q.prob i) = 0 := h0
      rw [h1, h2, sub_self]
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hslack
    refine FinDist.ext fun i => ?_
    have hi := hall i (Finset.mem_univ i)
    rcases (q.nonneg i).eq_or_lt with hqi | hqi
    · rw [← hqi, hac i hqi.symm]
    · have hiq : p.prob i * Real.log (p.prob i / q.prob i) = p.prob i - q.prob i := by
        linarith [hi]
      rcases (p.nonneg i).eq_or_lt with hpi | hpi
      · exfalso
        rw [← hpi] at hiq
        simp only [zero_mul, zero_sub] at hiq
        linarith
      · by_contra hne
        exact absurd hiq (ne_of_gt (by linarith [sub_lt_mul_log_div hpi hqi hne]))
  · rintro rfl
    exact klDivD_self p

theorem bayesSurprise_eq_zero_iff (d : FinDist (α × β)) (a : α) :
    bayesSurprise d a = 0 ↔ ∀ b, d.prob (a, b) = d.fst.prob a * d.snd.prob b := by
  unfold bayesSurprise
  by_cases h : 0 < d.fst.prob a
  · rw [dif_pos h]
    have hac : ∀ b, d.snd.prob b = 0 → (condSnd d a h).prob b = 0 := by
      intro b hb
      have hab : d.prob (a, b) = 0 := le_antisymm (hb ▸ d.prob_le_snd a b) (d.nonneg _)
      change d.prob (a, b) / d.fst.prob a = 0
      rw [hab, zero_div]
    rw [klDivD_eq_zero_iff_of_ac _ _ hac]
    constructor
    · intro heq b
      have hb := congrArg (fun q => q.prob b) heq
      change d.prob (a, b) / d.fst.prob a = d.snd.prob b at hb
      rw [div_eq_iff h.ne'] at hb
      rw [hb]; ring
    · intro hrow
      refine FinDist.ext fun b => ?_
      change d.prob (a, b) / d.fst.prob a = d.snd.prob b
      rw [div_eq_iff h.ne', hrow b]; ring
  · rw [dif_neg h]
    have h0 : d.fst.prob a = 0 := le_antisymm (not_lt.mp h) (d.fst.nonneg a)
    refine ⟨fun _ b => ?_, fun _ => rfl⟩
    have hb : d.prob (a, b) = 0 := le_antisymm (h0 ▸ d.prob_le_fst a b) (d.nonneg _)
    rw [hb, h0, zero_mul]

theorem bayesSurprise_all_zero_iff_mutualInfo_zero (d : FinDist (α × β)) :
    (∀ a, bayesSurprise d a = 0) ↔ mutualInfo d = 0 := by
  rw [← expected_bayesSurprise_eq_mutualInfo]
  constructor
  · intro h
    exact Finset.sum_eq_zero fun a _ => by rw [h a, mul_zero]
  · intro h a
    have hterm : ∀ a ∈ (Finset.univ : Finset α), 0 ≤ d.fst.prob a * bayesSurprise d a :=
      fun a _ => mul_nonneg (d.fst.nonneg a) (bayesSurprise_nonneg d a)
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg hterm).mp h a (Finset.mem_univ a)
    by_cases hpa : 0 < d.fst.prob a
    · rcases mul_eq_zero.mp h0 with h1 | h1
      · exact absurd h1 hpa.ne'
      · exact h1
    · unfold bayesSurprise; rw [dif_neg hpa]

theorem bayesSurprise_all_zero_iff_indep (d : FinDist (α × β)) :
    (∀ a, bayesSurprise d a = 0) ↔ d = d.fst.prod d.snd := by
  constructor
  · intro h
    refine FinDist.ext fun x => ?_
    obtain ⟨a, b⟩ := x
    rw [FinDist.prod_prob]
    exact (bayesSurprise_eq_zero_iff d a).mp (h a) b
  · intro h a
    rw [bayesSurprise_eq_zero_iff]
    intro b
    have hb : d.prob (a, b) = (d.fst.prod d.snd).prob (a, b) :=
      congrArg (fun q => q.prob (a, b)) h
    rwa [FinDist.prod_prob] at hb

theorem mutualInfo_eq_zero_iff_indep (d : FinDist (α × β)) :
    mutualInfo d = 0 ↔ d = d.fst.prod d.snd :=
  (bayesSurprise_all_zero_iff_mutualInfo_zero d).symm.trans (bayesSurprise_all_zero_iff_indep d)

end Joint

theorem infoGain_eq_zero_iff (w : FinDist Θ) (K : Θ → FinDist X) (x : X)
    (h : 0 < evidence w K x) :
    infoGain w K x h = 0 ↔ ∀ θ, 0 < w.prob θ → (K θ).prob x = evidence w K x := by
  rw [← bayesSurprise_mixJoint w K x h, bayesSurprise_eq_zero_iff]
  constructor
  · intro hrow θ hθ
    have h1 := hrow θ
    rw [snd_mixJoint] at h1
    have h2 : w.prob θ * (K θ).prob x = evidence w K x * w.prob θ := h1
    have h3 : w.prob θ * (K θ).prob x = w.prob θ * evidence w K x := by rw [h2]; ring
    exact mul_left_cancel₀ hθ.ne' h3
  · intro hc θ
    rw [snd_mixJoint]
    change w.prob θ * (K θ).prob x = evidence w K x * w.prob θ
    rcases (w.nonneg θ).eq_or_lt with h0 | hp
    · rw [← h0]; ring
    · rw [hc θ hp]; ring

theorem boring_iff_live_hypotheses_agree (w : FinDist Θ) (K : Θ → FinDist X) :
    mutualInfo (mixJoint w K) = 0 ↔
      ∀ θ θ', 0 < w.prob θ → 0 < w.prob θ' → K θ = K θ' := by
  rw [mutualInfo_eq_zero_iff_indep]
  constructor
  · intro h θ θ' hθ hθ'
    have key : ∀ η : Θ, 0 < w.prob η → ∀ x, (K η).prob x = (mixJoint w K).fst.prob x := by
      intro η hη x
      have hx := congrArg (fun q => q.prob (x, η)) h
      simp only [FinDist.prod_prob] at hx
      rw [snd_mixJoint] at hx
      have hx' : w.prob η * (K η).prob x = (mixJoint w K).fst.prob x * w.prob η := hx
      have hx'' : w.prob η * (K η).prob x = w.prob η * (mixJoint w K).fst.prob x := by
        rw [hx']; ring
      exact mul_left_cancel₀ hη.ne' hx''
    exact FinDist.ext fun x => by rw [key θ hθ x, key θ' hθ' x]
  · intro h
    obtain ⟨θ₀, hθ₀⟩ := w.exists_pos
    have hK : ∀ θ, 0 < w.prob θ → K θ = K θ₀ := fun θ hθ => h θ θ₀ hθ hθ₀
    have hev : ∀ x, (mixJoint w K).fst.prob x = (K θ₀).prob x := by
      intro x
      rw [fst_mixJoint_prob]
      unfold evidence
      have hterm : ∀ θ ∈ (Finset.univ : Finset Θ),
          w.prob θ * (K θ).prob x = w.prob θ * (K θ₀).prob x := by
        intro θ _
        rcases (w.nonneg θ).eq_or_lt with h0 | hp
        · rw [← h0, zero_mul, zero_mul]
        · rw [hK θ hp]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, w.sum_one, one_mul]
    refine FinDist.ext fun p => ?_
    obtain ⟨x, θ⟩ := p
    rw [FinDist.prod_prob, snd_mixJoint, hev x]
    change w.prob θ * (K θ).prob x = (K θ₀).prob x * w.prob θ
    rcases (w.nonneg θ).eq_or_lt with h0 | hp
    · rw [← h0]; ring
    · rw [hK θ hp]; ring

theorem interesting_iff_live_hypotheses_disagree (w : FinDist Θ) (K : Θ → FinDist X) :
    0 < mutualInfo (mixJoint w K) ↔
      ∃ θ θ', 0 < w.prob θ ∧ 0 < w.prob θ' ∧ K θ ≠ K θ' := by
  have hnn := mutualInfo_nonneg (mixJoint w K)
  constructor
  · intro hpos
    by_contra hcon
    have hall : ∀ θ θ', 0 < w.prob θ → 0 < w.prob θ' → K θ = K θ' := by
      intro θ θ' hθ hθ'
      by_contra hne
      exact hcon ⟨θ, θ', hθ, hθ', hne⟩
    have := (boring_iff_live_hypotheses_agree w K).mpr hall
    linarith
  · rintro ⟨θ, θ', hθ, hθ', hne⟩
    rcases hnn.eq_or_lt with h0 | hpos
    · exact absurd ((boring_iff_live_hypotheses_agree w K).mp h0.symm θ θ' hθ hθ') hne
    · exact hpos

theorem mutualInfo_mixJoint_const (w : FinDist Θ) (k : FinDist X) :
    mutualInfo (mixJoint w (fun _ => k)) = 0 :=
  (boring_iff_live_hypotheses_agree w (fun _ => k)).mpr (fun _ _ _ _ => rfl)

theorem mutualInfo_mixJoint_of_one_live (w : FinDist Θ) (K : Θ → FinDist X) (θ₀ : Θ)
    (hone : ∀ θ, 0 < w.prob θ → θ = θ₀) : mutualInfo (mixJoint w K) = 0 :=
  (boring_iff_live_hypotheses_agree w K).mpr
    (fun θ θ' hθ hθ' => by rw [hone θ hθ, hone θ' hθ'])

section Reveal

noncomputable def reveal [DecidableEq X] (p : FinDist X) : FinDist (X × X) :=
  mixJoint p (fun θ => dirac θ)

theorem reveal_prob [DecidableEq X] (p : FinDist X) (x θ : X) :
    (reveal p).prob (x, θ) = if x = θ then p.prob θ else 0 := by
  change p.prob θ * (dirac θ).prob x = _
  rw [dirac_prob]
  by_cases h : x = θ
  · rw [if_pos h, if_pos h, mul_one]
  · rw [if_neg h, if_neg h, mul_zero]

theorem fst_reveal [DecidableEq X] (p : FinDist X) : (reveal p).fst = p := by
  refine FinDist.ext fun x => ?_
  change ∑ θ, p.prob θ * (dirac θ).prob x = p.prob x
  rw [Finset.sum_eq_single x]
  · rw [dirac_prob, if_pos rfl, mul_one]
  · intro θ _ hθ
    rw [dirac_prob, if_neg (Ne.symm hθ), mul_zero]
  · intro hx; exact absurd (Finset.mem_univ x) hx

theorem snd_reveal [DecidableEq X] (p : FinDist X) : (reveal p).snd = p := snd_mixJoint _ _

theorem mutualInfo_reveal [DecidableEq X] (p : FinDist X) : mutualInfo (reveal p) = H p := by
  have h := H_fst_mixJoint_eq_mutualInfo_add_condEntropy p (fun θ => dirac θ)
  have hz : ∑ θ, p.prob θ * H (dirac θ) = 0 :=
    Finset.sum_eq_zero fun θ _ => by rw [H_dirac, mul_zero]
  have hf : (mixJoint p (fun θ => dirac θ)).fst = p := fst_reveal p
  rw [hz, add_zero, hf] at h
  exact h.symm

theorem boring_for_every_observer_of_H_zero (p : FinDist X) (h : H p = 0)
    (d : FinDist (X × Θ)) (hd : d.fst = p) : mutualInfo d = 0 := by
  have h1 := mutualInfo_le_H_left d
  rw [hd, h] at h1
  exact le_antisymm h1 (mutualInfo_nonneg d)

theorem boring_for_every_observer_iff (p : FinDist X) :
    (∀ d : FinDist (X × X), d.fst = p → mutualInfo d = 0) ↔ H p = 0 := by
  classical
  constructor
  · intro h
    have h1 := h (reveal p) (fst_reveal p)
    rwa [mutualInfo_reveal] at h1
  · intro h d hd
    exact boring_for_every_observer_of_H_zero p h d hd

variable [DecidableEq X]

theorem bayesSurprise_reveal (p : FinDist X) (x : X) (hx : 0 < p.prob x) :
    bayesSurprise (reveal p) x = infoContent p x := by
  change bayesSurprise (reveal p) x = - Real.log (p.prob x)
  have hpos : 0 < (reveal p).fst.prob x := by rw [fst_reveal]; exact hx
  unfold bayesSurprise
  rw [dif_pos hpos]
  have hpost : condSnd (reveal p) x hpos = dirac x := by
    refine FinDist.ext fun θ => ?_
    change (reveal p).prob (x, θ) / (reveal p).fst.prob x = (dirac x).prob θ
    rw [reveal_prob, fst_reveal, dirac_prob]
    by_cases h : x = θ
    · subst h; rw [if_pos rfl, if_pos rfl, div_self hx.ne']
    · have h' : ¬ θ = x := fun e => h e.symm
      rw [if_neg h, if_neg h', zero_div]
  rw [hpost, snd_reveal]
  unfold klDivD
  rw [Finset.sum_eq_single x]
  · rw [dirac_prob, if_pos rfl, one_mul, one_div, Real.log_inv]
  · intro b _ hb; rw [dirac_prob, if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ x) h

theorem bayesSurprise_reveal_eq_model_cost (p : FinDist X) (x : X) (hx : 0 < p.prob x) :
    bayesSurprise (reveal p) x = infoContent (reveal p).snd x := by
  rw [bayesSurprise_reveal p x hx, snd_reveal]

theorem reveal_two_part_code_length (p : FinDist X) (x : X) :
    infoContent (reveal p).fst x
      = infoContent (reveal p).snd x + infoContent (dirac x) x := by
  rw [fst_reveal, snd_reveal]
  have h1 : infoContent (dirac x) x = 0 := by
    unfold infoContent
    rw [dirac_prob, if_pos rfl, Real.log_one, neg_zero]
  rw [h1, add_zero]

theorem reveal_surprise_minus_model_cost (p : FinDist X) (x : X) (hx : 0 < p.prob x) :
    bayesSurprise (reveal p) x - infoContent (reveal p).snd x = 0 := by
  rw [bayesSurprise_reveal_eq_model_cost p x hx]; ring

end Reveal

section Predictive
variable {α β : Type*} [Fintype α] [Fintype β]

theorem bayesSurprise_prod (p : FinDist α) (q : FinDist β) (a : α) :
    bayesSurprise (p.prod q) a = 0 := by
  rw [bayesSurprise_eq_zero_iff]
  intro b
  rw [FinDist.fst_prod, FinDist.snd_prod, FinDist.prod_prob]

theorem predictive_surprise_zero_of_product_law (p : FinDist α) (q : FinDist β)
    (D : FinDist ((α × β) × Θ)) (hD : D.fst = p.prod q) (x₁ : α) :
    bayesSurprise D.fst x₁ = 0 := by
  rw [hD]; exact bayesSurprise_prod p q x₁

theorem reveal_prod_hypothesis_info_vs_predictive_surprise [DecidableEq α] [DecidableEq β]
    (p : FinDist α) (q : FinDist β) :
    mutualInfo (reveal (p.prod q)) = H p + H q ∧
      ∀ x₁, bayesSurprise (reveal (p.prod q)).fst x₁ = 0 := by
  refine ⟨?_, fun x₁ => ?_⟩
  · rw [mutualInfo_reveal, H_prod]
  · rw [fst_reveal]; exact bayesSurprise_prod p q x₁

end Predictive

example : 0 < mutualInfo (mixJoint (uniformDist Bool) (fun b => dirac b)) := by
  refine (interesting_iff_live_hypotheses_disagree _ _).mpr ⟨false, true, ?_, ?_, ?_⟩
  · unfold uniformDist; positivity
  · unfold uniformDist; positivity
  · intro h
    have h1 := congrArg (fun q => q.prob true) h
    simp [dirac_prob] at h1

example : mutualInfo (mixJoint (uniformDist Bool) (fun _ => fairCoin)) = 0 :=
  mutualInfo_mixJoint_const _ _
example (K : Unit → FinDist Bool) (w : FinDist Unit) : mutualInfo (mixJoint w K) = 0 :=
  mutualInfo_mixJoint_of_one_live w K () (fun _ _ => rfl)

example : mutualInfo (mixJoint (dirac true) (fun b : Bool => dirac b)) = 0
    ∧ (dirac false : FinDist Bool) ≠ dirac true := by
  refine ⟨mutualInfo_mixJoint_of_one_live _ _ true fun θ hθ => ?_, fun h => ?_⟩
  · by_contra hne
    rw [dirac_prob, if_neg hne] at hθ
    exact lt_irrefl _ hθ
  · have h1 := congrArg (fun q => q.prob true) h
    simp [dirac_prob] at h1

example :
    ∑ a, (reveal (uniformDist Bool)).fst.prob a * bayesSurprise (reveal (uniformDist Bool)) a
      = Real.log 2 := by
  rw [expected_bayesSurprise_eq_mutualInfo, mutualInfo_reveal, H_uniform_eq_log_card,
    Fintype.card_bool, Nat.cast_ofNat]

example (d : FinDist (Bool × Bool)) (hd : d.fst = dirac true) : mutualInfo d = 0 :=
  (boring_for_every_observer_iff (dirac true)).mpr (H_dirac true) d hd

example : mutualInfo (reveal (uniformDist Bool)) = Real.log 2 := by
  rw [mutualInfo_reveal, H_uniform_eq_log_card, Fintype.card_bool]; norm_num
example : ¬ (∀ d : FinDist (Bool × Bool), d.fst = uniformDist Bool → mutualInfo d = 0) := by
  intro h
  have h1 := (boring_for_every_observer_iff (uniformDist Bool)).mp h
  rw [H_uniform_eq_log_card, Fintype.card_bool] at h1
  have : (0 : ℝ) < Real.log (2 : ℕ) := Real.log_pos (by norm_num)
  linarith

example :
    mutualInfo (reveal ((uniformDist Bool).prod (uniformDist Bool))) = 2 * Real.log 2 ∧
      ∀ x₁, bayesSurprise (reveal ((uniformDist Bool).prod (uniformDist Bool))).fst x₁ = 0 := by
  obtain ⟨h1, h2⟩ := reveal_prod_hypothesis_info_vs_predictive_surprise
    (uniformDist Bool) (uniformDist Bool)
  refine ⟨?_, h2⟩
  rw [h1, H_uniform_eq_log_card, Fintype.card_bool, Nat.cast_ofNat]; ring

end PhysProof.InformationTheory.Bayes

namespace PhysProof.InformationTheory.Bayes
assert_no_sorry evidence_nonneg
assert_no_sorry evidence_le_one
assert_no_sorry snd_mixJoint
assert_no_sorry fst_mixJoint_prob
assert_no_sorry exists_evidence_pos
assert_no_sorry pos_of_bayesUpdate_pos
assert_no_sorry evidence_bayesUpdate_pos
assert_no_sorry infoGain_nonneg
assert_no_sorry bayesUpdate_eq_prior_of_const_on_support
assert_no_sorry bayesUpdate_const
assert_no_sorry bayesSurprise_nonneg
assert_no_sorry condSnd_mixJoint
assert_no_sorry bayesSurprise_mixJoint
assert_no_sorry bayesSurprise_mixJoint_of_not_pos
assert_no_sorry H_mixJoint
assert_no_sorry H_fst_mixJoint_eq_mutualInfo_add_condEntropy
assert_no_sorry expected_bayesSurprise_eq_mutualInfo
assert_no_sorry expected_infoGain_eq_mutualInfo
assert_no_sorry expected_infoContent_eq_expected_bayesSurprise_add_condEntropy
assert_no_sorry klDivD_eq_zero_iff_of_ac
assert_no_sorry bayesSurprise_eq_zero_iff
assert_no_sorry bayesSurprise_all_zero_iff_mutualInfo_zero
assert_no_sorry bayesSurprise_all_zero_iff_indep
assert_no_sorry mutualInfo_eq_zero_iff_indep
assert_no_sorry infoGain_eq_zero_iff
assert_no_sorry boring_iff_live_hypotheses_agree
assert_no_sorry interesting_iff_live_hypotheses_disagree
assert_no_sorry mutualInfo_mixJoint_const
assert_no_sorry mutualInfo_mixJoint_of_one_live
assert_no_sorry reveal_prob
assert_no_sorry fst_reveal
assert_no_sorry snd_reveal
assert_no_sorry mutualInfo_reveal
assert_no_sorry boring_for_every_observer_of_H_zero
assert_no_sorry boring_for_every_observer_iff
assert_no_sorry bayesSurprise_reveal
assert_no_sorry bayesSurprise_reveal_eq_model_cost
assert_no_sorry reveal_two_part_code_length
assert_no_sorry reveal_surprise_minus_model_cost
assert_no_sorry bayesSurprise_prod
assert_no_sorry predictive_surprise_zero_of_product_law
assert_no_sorry reveal_prod_hypothesis_info_vs_predictive_surprise
assert_pure_kernel mixJoint
assert_pure_kernel evidence
assert_pure_kernel bayesUpdate
assert_pure_kernel infoGain
assert_pure_kernel condSnd
assert_pure_kernel bayesSurprise
assert_pure_kernel reveal
assert_pure_kernel evidence_nonneg
assert_pure_kernel evidence_le_one
assert_pure_kernel snd_mixJoint
assert_pure_kernel fst_mixJoint_prob
assert_pure_kernel exists_evidence_pos
assert_pure_kernel pos_of_bayesUpdate_pos
assert_pure_kernel evidence_bayesUpdate_pos
assert_pure_kernel infoGain_nonneg
assert_pure_kernel bayesUpdate_eq_prior_of_const_on_support
assert_pure_kernel bayesUpdate_const
assert_pure_kernel bayesSurprise_nonneg
assert_pure_kernel condSnd_mixJoint
assert_pure_kernel bayesSurprise_mixJoint
assert_pure_kernel bayesSurprise_mixJoint_of_not_pos
assert_pure_kernel H_mixJoint
assert_pure_kernel H_fst_mixJoint_eq_mutualInfo_add_condEntropy
assert_pure_kernel expected_bayesSurprise_eq_mutualInfo
assert_pure_kernel expected_infoGain_eq_mutualInfo
assert_pure_kernel expected_infoContent_eq_expected_bayesSurprise_add_condEntropy
assert_pure_kernel klDivD_eq_zero_iff_of_ac
assert_pure_kernel bayesSurprise_eq_zero_iff
assert_pure_kernel bayesSurprise_all_zero_iff_mutualInfo_zero
assert_pure_kernel bayesSurprise_all_zero_iff_indep
assert_pure_kernel mutualInfo_eq_zero_iff_indep
assert_pure_kernel infoGain_eq_zero_iff
assert_pure_kernel boring_iff_live_hypotheses_agree
assert_pure_kernel interesting_iff_live_hypotheses_disagree
assert_pure_kernel mutualInfo_mixJoint_const
assert_pure_kernel mutualInfo_mixJoint_of_one_live
assert_pure_kernel reveal_prob
assert_pure_kernel fst_reveal
assert_pure_kernel snd_reveal
assert_pure_kernel mutualInfo_reveal
assert_pure_kernel boring_for_every_observer_of_H_zero
assert_pure_kernel boring_for_every_observer_iff
assert_pure_kernel bayesSurprise_reveal
assert_pure_kernel bayesSurprise_reveal_eq_model_cost
assert_pure_kernel reveal_two_part_code_length
assert_pure_kernel reveal_surprise_minus_model_cost
assert_pure_kernel bayesSurprise_prod
assert_pure_kernel predictive_surprise_zero_of_product_law
assert_pure_kernel reveal_prod_hypothesis_info_vs_predictive_surprise
end PhysProof.InformationTheory.Bayes
