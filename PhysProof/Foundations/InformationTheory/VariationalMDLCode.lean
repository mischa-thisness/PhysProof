import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.EReal.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.InformationTheory.BayesMixture
import PhysProof.Foundations.InformationTheory.SourceCoding
import PhysProof.Foundations.InformationTheory.CrossEntropyKL
import PhysProof.Foundations.Interpretability.ParetoMDL

/-! Variational and Two-Part MDL Codes — Countable two-part, Bayesian, and ELBO variational codelengths with Kraft-counterexample refutation of log-marginal Jensen objectives. -/

set_option linter.style.longLine false

namespace PhysProof.InformationTheory.VariationalMDL

open Real Finset PhysProof.InformationTheory PhysProof.Interpretability
open scoped BigOperators

abbrev RationalLogitModel (X Y : Type*) : Type _ := X → Y → ℚ

noncomputable def softmaxDenom {Y : Type*} [Fintype Y] (q : Y → ℚ) : ℝ :=
  ∑ y : Y, Real.exp (q y : ℝ)

theorem softmaxDenom_pos {Y : Type*} [Fintype Y] [Nonempty Y] (q : Y → ℚ) :
    0 < softmaxDenom q :=
  Finset.sum_pos (fun y _ => Real.exp_pos (q y : ℝ)) Finset.univ_nonempty

noncomputable def softmaxProb {Y : Type*} [Fintype Y] (q : Y → ℚ) (y : Y) : ℝ :=
  Real.exp (q y : ℝ) / softmaxDenom q

theorem softmaxProb_pos {Y : Type*} [Fintype Y] [Nonempty Y] (q : Y → ℚ) (y : Y) :
    0 < softmaxProb q y :=
  div_pos (Real.exp_pos (q y : ℝ)) (softmaxDenom_pos q)

theorem softmaxProb_sum_one {Y : Type*} [Fintype Y] [Nonempty Y] (q : Y → ℚ) :
    ∑ y : Y, softmaxProb q y = 1 := by
  unfold softmaxProb
  rw [← Finset.sum_div]
  exact div_self (softmaxDenom_pos q).ne'

theorem softmaxProb_le_one {Y : Type*} [Fintype Y] [Nonempty Y] (q : Y → ℚ) (y : Y) :
    softmaxProb q y ≤ 1 := by
  have h := Finset.single_le_sum
    (f := fun y' : Y => softmaxProb q y')
    (fun y' _ => (softmaxProb_pos q y').le) (Finset.mem_univ y)
  rwa [softmaxProb_sum_one q] at h

noncomputable def softmaxDist {Y : Type*} [Fintype Y] [Nonempty Y] (q : Y → ℚ) : FinDist Y where
  prob := softmaxProb q
  nonneg := fun y => (softmaxProb_pos q y).le
  sum_one := softmaxProb_sum_one q

noncomputable def datasetProb {X Y : Type*} [Fintype Y]
    (f : RationalLogitModel X Y) : List (X × Y) → ℝ
  | [] => 1
  | p :: ps => softmaxProb (f p.1) p.2 * datasetProb f ps

theorem datasetProb_pos {X Y : Type*} [Fintype Y] [Nonempty Y]
    (f : RationalLogitModel X Y) : ∀ D : List (X × Y), 0 < datasetProb f D
  | [] => zero_lt_one
  | p :: ps => mul_pos (softmaxProb_pos (f p.1) p.2) (datasetProb_pos f ps)

theorem datasetProb_le_one {X Y : Type*} [Fintype Y] [Nonempty Y]
    (f : RationalLogitModel X Y) : ∀ D : List (X × Y), datasetProb f D ≤ 1
  | [] => le_rfl
  | p :: ps => by
    unfold datasetProb
    calc softmaxProb (f p.1) p.2 * datasetProb f ps
        ≤ 1 * 1 := mul_le_mul (softmaxProb_le_one (f p.1) p.2) (datasetProb_le_one f ps)
          (datasetProb_pos f ps).le zero_le_one
      _ = 1 := one_mul 1

noncomputable def datasetNLL {X Y : Type*} [Fintype Y]
    (f : RationalLogitModel X Y) (D : List (X × Y)) : ℝ :=
  - Real.logb 2 (datasetProb f D)

theorem datasetNLL_nonneg {X Y : Type*} [Fintype Y] [Nonempty Y]
    (f : RationalLogitModel X Y) (D : List (X × Y)) :
    0 ≤ datasetNLL f D := by
  unfold datasetNLL
  have h := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2)
    (datasetProb_pos f D).le (datasetProb_le_one f D)
  linarith

theorem datasetNLL_cons {X Y : Type*} [Fintype Y] [Nonempty Y]
    (f : RationalLogitModel X Y) (p : X × Y) (ps : List (X × Y)) :
    datasetNLL f (p :: ps) = -Real.logb 2 (softmaxProb (f p.1) p.2) + datasetNLL f ps := by
  unfold datasetNLL
  change -Real.logb 2 (softmaxProb (f p.1) p.2 * datasetProb f ps) = _
  rw [Real.logb_mul (softmaxProb_pos (f p.1) p.2).ne' (datasetProb_pos f ps).ne']
  ring

structure TwoPartCode (H F : Type*) where
  map : H → Option F
  prior : H → ℝ
  prior_nonneg : ∀ h, 0 ≤ prior h
  prior_summable : Summable prior
  prior_sum_le_one : ∑' h, prior h ≤ 1

theorem TwoPartCode.prior_le_one {H F : Type*} (M : TwoPartCode H F) (h : H) :
    M.prior h ≤ 1 := by
  calc M.prior h ≤ ∑' h', M.prior h' :=
        M.prior_summable.le_tsum h (fun h' _ => M.prior_nonneg h')
    _ ≤ 1 := M.prior_sum_le_one

noncomputable def negLog2EReal (p : ℝ) : EReal :=
  if 0 < p then ((- Real.logb 2 p : ℝ) : EReal) else ⊤

theorem negLog2EReal_nonneg_of_le_one {p : ℝ} (hp : p ≤ 1) :
    (0 : EReal) ≤ negLog2EReal p := by
  unfold negLog2EReal
  split_ifs with hpos
  · exact EReal.coe_nonneg.mpr (by
      have h := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpos.le hp
      linarith)
  · exact le_top

theorem negLog2EReal_ne_bot (p : ℝ) : negLog2EReal p ≠ ⊥ := by
  unfold negLog2EReal
  split_ifs
  · exact EReal.coe_ne_bot _
  · exact top_ne_bot

noncomputable def twoPartHypLength {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (h : H) : EReal :=
  match M.map h with
  | none => ⊤
  | some f => negLog2EReal (M.prior h) + negLog2EReal (lik f)

noncomputable def twoPartOptLength {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) : EReal :=
  ⨅ h : H, twoPartHypLength M lik h

noncomputable def funcCodeLength {H F : Type*} (M : TwoPartCode H F) (f : F) : EReal :=
  ⨅ (h : H) (_ : M.map h = some f), negLog2EReal (M.prior h)

theorem funcCodeLength_nonneg {H F : Type*} (M : TwoPartCode H F) (f : F) :
    (0 : EReal) ≤ funcCodeLength M f := by
  unfold funcCodeLength
  exact le_iInf fun h => le_iInf fun _ => negLog2EReal_nonneg_of_le_one (M.prior_le_one h)

theorem twoPart_min_eq_inf_im {H F : Type*} (M : TwoPartCode H F) (lik : F → ℝ) :
    twoPartOptLength M lik =
      ⨅ (f : F) (_ : ∃ h, M.map h = some f), (funcCodeLength M f + negLog2EReal (lik f)) := by
  apply le_antisymm
  · refine le_iInf fun f => le_iInf fun hex => ?_
    by_cases hpos : 0 < lik f
    · have hlik : negLog2EReal (lik f) = ((- Real.logb 2 (lik f) : ℝ) : EReal) := by
        simp [negLog2EReal, hpos]
      rw [hlik]
      set c : ℝ := - Real.logb 2 (lik f)
      have hsub : twoPartOptLength M lik + ((-c : ℝ) : EReal) ≤ funcCodeLength M f := by
        refine le_iInf fun h => le_iInf fun hm => ?_
        have h1 : twoPartOptLength M lik ≤ twoPartHypLength M lik h := iInf_le _ h
        have h2 : twoPartHypLength M lik h = negLog2EReal (M.prior h) + (c : EReal) := by
          simp [twoPartHypLength, hm, hlik, c]
        rw [h2] at h1
        have h3 := add_le_add h1 (le_refl ((-c : ℝ) : EReal))
        rw [add_assoc, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, add_zero] at h3
        exact h3
      have h4 := add_le_add hsub (le_refl (c : EReal))
      rw [add_assoc, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, add_zero] at h4
      exact h4
    · have htop : negLog2EReal (lik f) = ⊤ := by simp [negLog2EReal, hpos]
      have hne : funcCodeLength M f ≠ ⊥ :=
        ne_of_gt (lt_of_lt_of_le (EReal.bot_lt_coe 0) (funcCodeLength_nonneg M f))
      rw [htop, EReal.add_top_of_ne_bot hne]
      exact le_top
  · refine le_iInf fun h => ?_
    cases hm : M.map h with
    | none =>
      simp [twoPartHypLength, hm]
    | some f =>
      simp only [twoPartHypLength, hm]
      calc (⨅ (f' : F) (_ : ∃ h', M.map h' = some f'),
              (funcCodeLength M f' + negLog2EReal (lik f')))
          ≤ funcCodeLength M f + negLog2EReal (lik f) :=
            iInf₂_le f ⟨h, hm⟩
        _ ≤ negLog2EReal (M.prior h) + negLog2EReal (lik f) :=
            add_le_add (iInf₂_le h hm) le_rfl

noncomputable def bayesTerm {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (h : H) : ℝ :=
  match M.map h with
  | none => 0
  | some f => M.prior h * lik f

theorem bayesTerm_nonneg {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik : ∀ f, 0 ≤ lik f) (h : H) :
    0 ≤ bayesTerm M lik h := by
  unfold bayesTerm
  cases M.map h with
  | none => exact le_rfl
  | some f => exact mul_nonneg (M.prior_nonneg h) (hlik f)

theorem bayesTerm_le_prior {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik_le : ∀ f, lik f ≤ 1) (h : H) :
    bayesTerm M lik h ≤ M.prior h := by
  unfold bayesTerm
  cases M.map h with
  | none => exact M.prior_nonneg h
  | some f =>
    calc M.prior h * lik f ≤ M.prior h * 1 :=
          mul_le_mul_of_nonneg_left (hlik_le f) (M.prior_nonneg h)
      _ = M.prior h := mul_one _

theorem bayesTerm_summable {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1) :
    Summable (bayesTerm M lik) :=
  M.prior_summable.of_nonneg_of_le (bayesTerm_nonneg M lik hlik_nn)
    (bayesTerm_le_prior M lik hlik_le)

noncomputable def bayesMarginalProb {H F : Type*} (M : TwoPartCode H F) (lik : F → ℝ) : ℝ :=
  ∑' h : H, bayesTerm M lik h

theorem bayesMarginalProb_nonneg {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik_nn : ∀ f, 0 ≤ lik f) :
    0 ≤ bayesMarginalProb M lik :=
  tsum_nonneg (bayesTerm_nonneg M lik hlik_nn)

theorem bayesMarginalProb_le_one {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1) :
    bayesMarginalProb M lik ≤ 1 := by
  calc bayesMarginalProb M lik
      ≤ ∑' h, M.prior h :=
        (bayesTerm_summable M lik hlik_nn hlik_le).tsum_le_tsum
          (bayesTerm_le_prior M lik hlik_le) M.prior_summable
    _ ≤ 1 := M.prior_sum_le_one

noncomputable def bayesCodeLength {H F : Type*} (M : TwoPartCode H F) (lik : F → ℝ) : ℝ :=
  - Real.logb 2 (bayesMarginalProb M lik)

noncomputable def bayesPosterior {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (h : H) : ℝ :=
  bayesTerm M lik h / bayesMarginalProb M lik

theorem bayesPosterior_nonneg {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik_nn : ∀ f, 0 ≤ lik f) (h : H) :
    0 ≤ bayesPosterior M lik h :=
  div_nonneg (bayesTerm_nonneg M lik hlik_nn h) (bayesMarginalProb_nonneg M lik hlik_nn)

theorem bayesPosterior_hasSum_one {H F : Type*} (M : TwoPartCode H F)
    (lik : F → ℝ) (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hZ : 0 < bayesMarginalProb M lik) :
    HasSum (bayesPosterior M lik) 1 := by
  have hs := (bayesTerm_summable M lik hlik_nn hlik_le).hasSum
  have hdiv : HasSum (bayesPosterior M lik) (bayesMarginalProb M lik / bayesMarginalProb M lik) :=
    hs.div_const (bayesMarginalProb M lik)
  rwa [div_self hZ.ne'] at hdiv

noncomputable def klDivBits {H : Type*} (β α : H → ℝ) : ℝ :=
  ∑' h : H, if β h = 0 then 0 else β h * Real.logb 2 (β h / α h)

noncomputable def expectedNLLBits {H F : Type*} (β : H → ℝ)
    (M : TwoPartCode H F) (lik : F → ℝ) : ℝ :=
  ∑' h : H, if β h = 0 then 0 else
    match M.map h with
    | none => 0
    | some f => β h * (- Real.logb 2 (lik f))

noncomputable def variationalELBO {H F : Type*} (M : TwoPartCode H F)
    (β : H → ℝ) (lik : F → ℝ) : ℝ :=
  klDivBits β M.prior + expectedNLLBits β M lik

structure VariationalCode (H F Φ : Type*) where
  base : TwoPartCode H F
  posterior : Φ → H → ℝ
  posterior_nonneg : ∀ φ h, 0 ≤ posterior φ h
  posterior_hasSum_one : ∀ φ, HasSum (posterior φ) 1

noncomputable def VariationalCode.elbo {H F Φ : Type*} (V : VariationalCode H F Φ)
    (φ : Φ) (lik : F → ℝ) : ℝ :=
  variationalELBO V.base (V.posterior φ) lik

theorem klDivBits_nonneg_of_hasSum_one {H : Type*} (β α : H → ℝ)
    (hβ_nn : ∀ h, 0 ≤ β h) (hα_nn : ∀ h, 0 ≤ α h)
    (hβ_sum : HasSum β 1) (hα_sum : HasSum α 1)
    (hac : ∀ h, 0 < β h → 0 < α h)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / α h))) :
    0 ≤ klDivBits β α := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hpoint : ∀ h, (β h - α h) / Real.log 2 ≤
      (if β h = 0 then 0 else β h * Real.logb 2 (β h / α h)) := by
    intro h
    by_cases hb0 : β h = 0
    · simp only [hb0, ↓reduceIte, zero_sub]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hα_nn h)) hlog2.le
    · simp only [hb0, ↓reduceIte]
      have hbpos : 0 < β h := lt_of_le_of_ne (hβ_nn h) (Ne.symm hb0)
      have hapos : 0 < α h := hac h hbpos
      have hsub := sub_le_mul_log_div hbpos.le hapos
      rw [Real.logb, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hsub hlog2.le
  have hdiff_sum : HasSum (fun h => (β h - α h) / Real.log 2) 0 := by
    have h1 := (hβ_sum.sub hα_sum).div_const (Real.log 2)
    simpa using h1
  have hle := hdiff_sum.summable.tsum_le_tsum hpoint hkl_summ
  rwa [hdiff_sum.tsum_eq] at hle

theorem variational_eq_kl_posterior_add_bayes {H F : Type*}
    (M : TwoPartCode H F) (β : H → ℝ) (lik : F → ℝ)
    (hβ_nn : ∀ h, 0 ≤ β h) (hβ_sum : HasSum β 1)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < β h → 0 < M.prior h ∧ ∃ f, M.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)))
    (hnll_summ : Summable (fun h => if β h = 0 then 0 else
      match M.map h with
      | none => 0
      | some f => β h * (-Real.logb 2 (lik f)))) :
    0 < bayesMarginalProb M lik ∧
    HasSum (bayesPosterior M lik) 1 ∧
    variationalELBO M β lik = klDivBits β (bayesPosterior M lik) + bayesCodeLength M lik ∧
    0 ≤ klDivBits β (bayesPosterior M lik) ∧
    bayesCodeLength M lik ≤ variationalELBO M β lik := by
  have hex : ∃ h₀, 0 < β h₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ h, β h = 0 := fun h => le_antisymm (hall h) (hβ_nn h)
    have hts : ∑' h, β h = 0 := by simp [hzero]
    rw [hβ_sum.tsum_eq] at hts
    norm_num at hts
  obtain ⟨h₀, hh₀⟩ := hex
  obtain ⟨hα₀, f₀, hm₀, hl₀⟩ := hsupp h₀ hh₀
  have hZpos : 0 < bayesMarginalProb M lik := by
    have hterm_pos : 0 < bayesTerm M lik h₀ := by
      simp [bayesTerm, hm₀, mul_pos hα₀ hl₀]
    exact lt_of_lt_of_le hterm_pos
      ((bayesTerm_summable M lik hlik_nn hlik_le).le_tsum h₀
        (fun h' _ => bayesTerm_nonneg M lik hlik_nn h'))
  have hpost_sum : HasSum (bayesPosterior M lik) 1 :=
    bayesPosterior_hasSum_one M lik hlik_nn hlik_le hZpos
  have hterm_eq : ∀ h,
      (if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)) +
      (if β h = 0 then 0 else
        match M.map h with
        | none => 0
        | some f => β h * (- Real.logb 2 (lik f))) =
      (if β h = 0 then 0 else β h * Real.logb 2 (β h / bayesPosterior M lik h)) +
      β h * (- Real.logb 2 (bayesMarginalProb M lik)) := by
    intro h
    by_cases hb0 : β h = 0
    · simp [hb0]
    · have hbpos : 0 < β h := lt_of_le_of_ne (hβ_nn h) (Ne.symm hb0)
      obtain ⟨hα, f, hm, hl⟩ := hsupp h hbpos
      simp only [hb0, ↓reduceIte, hm]
      have hpost_eq : bayesPosterior M lik h = M.prior h * lik f / bayesMarginalProb M lik := by
        simp [bayesPosterior, bayesTerm, hm]
      rw [hpost_eq]
      have hαl_pos : 0 < M.prior h * lik f := mul_pos hα hl
      have hdiv_pos : 0 < M.prior h * lik f / bayesMarginalProb M lik := div_pos hαl_pos hZpos
      rw [Real.logb_div hbpos.ne' hα.ne',
          Real.logb_div hbpos.ne' hdiv_pos.ne',
          Real.logb_div hαl_pos.ne' hZpos.ne',
          Real.logb_mul hα.ne' hl.ne']
      ring
  have hconst_sum : HasSum (fun h => β h * (- Real.logb 2 (bayesMarginalProb M lik)))
      (- Real.logb 2 (bayesMarginalProb M lik)) := by
    simpa using hβ_sum.mul_right (- Real.logb 2 (bayesMarginalProb M lik))
  have hlhs_summ : Summable (fun h =>
      (if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)) +
      (if β h = 0 then 0 else
        match M.map h with
        | none => 0
        | some f => β h * (-Real.logb 2 (lik f)))) := hkl_summ.add hnll_summ
  have hpost_kl_summ : Summable (fun h =>
      if β h = 0 then 0 else β h * Real.logb 2 (β h / bayesPosterior M lik h)) := by
    have heq : (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / bayesPosterior M lik h)) =
        fun h =>
          ((if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)) +
            (if β h = 0 then 0 else
              match M.map h with
              | none => 0
              | some f => β h * (- Real.logb 2 (lik f)))) -
          β h * (- Real.logb 2 (bayesMarginalProb M lik)) := by
      funext h
      linarith [hterm_eq h]
    rw [heq]
    exact hlhs_summ.sub hconst_sum.summable
  have helbo_eq : variationalELBO M β lik =
      klDivBits β (bayesPosterior M lik) + bayesCodeLength M lik := by
    unfold variationalELBO klDivBits expectedNLLBits bayesCodeLength
    rw [← hkl_summ.tsum_add hnll_summ]
    simp_rw [hterm_eq]
    rw [hpost_kl_summ.tsum_add hconst_sum.summable, hconst_sum.tsum_eq]
  have hkl_nn : 0 ≤ klDivBits β (bayesPosterior M lik) := by
    refine klDivBits_nonneg_of_hasSum_one β (bayesPosterior M lik)
      hβ_nn (bayesPosterior_nonneg M lik hlik_nn) hβ_sum hpost_sum ?_ hpost_kl_summ
    intro h hbpos
    obtain ⟨hα, f, hm, hl⟩ := hsupp h hbpos
    simp only [bayesPosterior, bayesTerm, hm]
    exact div_pos (mul_pos hα hl) hZpos
  exact ⟨hZpos, hpost_sum, helbo_eq, hkl_nn, by linarith⟩

noncomputable def logMarginalVariationalCode {H : Type*} [Fintype H]
    (α β : FinDist H) (lik : H → ℝ) : ℝ :=
  klDivD β α / Real.log 2 - Real.logb 2 (∑ h : H, β.prob h * lik h)

theorem VariationalCode.elbo_ge_bayes {H F Φ : Type*} (V : VariationalCode H F Φ)
    (φ : Φ) (lik : F → ℝ)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < V.posterior φ h → 0 < V.base.prior h ∧ ∃ f, V.base.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if V.posterior φ h = 0 then 0 else
      V.posterior φ h * Real.logb 2 (V.posterior φ h / V.base.prior h)))
    (hnll_summ : Summable (fun h => if V.posterior φ h = 0 then 0 else
      match V.base.map h with
      | none => 0
      | some f => V.posterior φ h * (-Real.logb 2 (lik f)))) :
    bayesCodeLength V.base lik ≤ V.elbo φ lik := by
  have hvar := variational_eq_kl_posterior_add_bayes V.base (V.posterior φ) lik
    (V.posterior_nonneg φ) (V.posterior_hasSum_one φ) hlik_nn hlik_le hsupp hkl_summ hnll_summ
  exact hvar.2.2.2.2

theorem logMarginalVariationalCode_le_finELBO {H : Type*} [Fintype H]
    (α β : FinDist H) (lik : H → ℝ) (hlik : ∀ h, 0 < lik h) :
    logMarginalVariationalCode α β lik ≤
      klDivD β α / Real.log 2 + ∑ h : H, β.prob h * (-Real.logb 2 (lik h)) := by
  unfold logMarginalVariationalCode
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  set μ : ℝ := ∑ h : H, β.prob h * lik h
  have hex : ∃ h₀ : H, 0 < β.prob h₀ := by
    by_contra hall
    push Not at hall
    have h0 : ∑ h : H, β.prob h = 0 :=
      Finset.sum_eq_zero fun h _ => le_antisymm (hall h) (β.nonneg h)
    linarith [β.sum_one]
  obtain ⟨h₀, hh₀⟩ := hex
  have hμ : 0 < μ := lt_of_lt_of_le (mul_pos hh₀ (hlik h₀))
    (Finset.single_le_sum (f := fun h => β.prob h * lik h)
      (fun h _ => mul_nonneg (β.nonneg h) (hlik h).le) (Finset.mem_univ h₀))
  have hpoint : ∀ h ∈ (Finset.univ : Finset H),
      β.prob h * (Real.log (lik h) - Real.log μ) ≤ β.prob h * (lik h / μ - 1) := by
    intro h _
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hlik h) hμ)
    rw [Real.log_div (hlik h).ne' hμ.ne'] at h1
    exact mul_le_mul_of_nonneg_left h1 (β.nonneg h)
  have hsum_le := Finset.sum_le_sum hpoint
  have hrhs : (∑ h : H, β.prob h * (lik h / μ - 1)) = 0 := by
    have h1 : ∀ h ∈ (Finset.univ : Finset H),
        β.prob h * (lik h / μ - 1) = (β.prob h * lik h) / μ - β.prob h := fun h _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_div, β.sum_one]
    change μ / μ - 1 = 0
    rw [div_self hμ.ne', sub_self]
  have hlhs : (∑ h : H, β.prob h * (Real.log (lik h) - Real.log μ)) =
      (∑ h : H, β.prob h * Real.log (lik h)) - Real.log μ := by
    have h1 : ∀ h ∈ (Finset.univ : Finset H),
        β.prob h * (Real.log (lik h) - Real.log μ) =
          β.prob h * Real.log (lik h) - β.prob h * Real.log μ := fun h _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, ← Finset.sum_mul, β.sum_one, one_mul]
  have hjensen : (∑ h : H, β.prob h * Real.log (lik h)) ≤ Real.log μ := by linarith
  have hjensen2 : (∑ h : H, β.prob h * Real.logb 2 (lik h)) ≤ Real.logb 2 μ := by
    have hdiv := div_le_div_of_nonneg_right hjensen hlog2.le
    rw [Finset.sum_div] at hdiv
    simpa only [Real.logb, mul_div_assoc] using hdiv
  have hneg : (∑ h : H, β.prob h * (-Real.logb 2 (lik h))) =
      -(∑ h : H, β.prob h * Real.logb 2 (lik h)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun h _ => by ring
  linarith

noncomputable def finTwoBeta0 : FinDist (Fin 2) where
  prob := ![4 / 5, 1 / 5]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

noncomputable def finTwoBeta1 : FinDist (Fin 2) where
  prob := ![1 / 5, 4 / 5]
  nonneg := fun i => by fin_cases i <;> norm_num
  sum_one := by rw [Fin.sum_univ_two]; norm_num

noncomputable def finTwoDeltaLik (y h : Fin 2) : ℝ :=
  if h = y then 1 else 0

private lemma logb_two_div_five : Real.logb 2 ((2 : ℝ) / 5) = 1 - Real.logb 2 5 := by
  rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_self_eq_one (by norm_num)]

private lemma logb_four_div_five : Real.logb 2 ((4 : ℝ) / 5) = 2 - Real.logb 2 5 := by
  rw [Real.logb_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

private lemma logb_eight_div_five : Real.logb 2 ((8 : ℝ) / 5) = 3 - Real.logb 2 5 := by
  rw [Real.logb_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem jensen_log_marginal_kraft_counterexample :
    let α : FinDist (Fin 2) := uniformDist (Fin 2)
    let β : Fin 2 → FinDist (Fin 2) := ![finTwoBeta0, finTwoBeta1]
    let L : Fin 2 → ℝ := fun y => logMarginalVariationalCode α (β y) (finTwoDeltaLik y)
    L 0 = 3 / 5 ∧
    L 1 = 3 / 5 ∧
    (∑ y : Fin 2, (2 : ℝ) ^ (- L y)) = (2 : ℝ) ^ (2 / 5 : ℝ) ∧
    (1 : ℝ) < ∑ y : Fin 2, (2 : ℝ) ^ (- L y) := by
  intro α β L
  have hkl0 : klDivD finTwoBeta0 α / Real.log 2 = 13 / 5 - Real.logb 2 5 := by
    unfold klDivD finTwoBeta0 α uniformDist
    rw [Finset.sum_div, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin, Nat.cast_ofNat]
    have h0 : (4 / 5 : ℝ) / (1 / 2 : ℝ) = 8 / 5 := by norm_num
    have h1 : (1 / 5 : ℝ) / (1 / 2 : ℝ) = 2 / 5 := by norm_num
    rw [h0, h1, mul_div_assoc, mul_div_assoc, ← Real.logb, ← Real.logb,
      logb_eight_div_five, logb_two_div_five]
    ring
  have hkl1 : klDivD finTwoBeta1 α / Real.log 2 = 13 / 5 - Real.logb 2 5 := by
    unfold klDivD finTwoBeta1 α uniformDist
    rw [Finset.sum_div, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Fintype.card_fin, Nat.cast_ofNat]
    have h0 : (1 / 5 : ℝ) / (1 / 2 : ℝ) = 2 / 5 := by norm_num
    have h1 : (4 / 5 : ℝ) / (1 / 2 : ℝ) = 8 / 5 := by norm_num
    rw [h0, h1, mul_div_assoc, mul_div_assoc, ← Real.logb, ← Real.logb,
      logb_eight_div_five, logb_two_div_five]
    ring
  have hL0 : L 0 = 3 / 5 := by
    change klDivD finTwoBeta0 α / Real.log 2 -
      Real.logb 2 (∑ h : Fin 2, finTwoBeta0.prob h * finTwoDeltaLik 0 h) = 3 / 5
    have hsum : ∑ h : Fin 2, finTwoBeta0.prob h * finTwoDeltaLik 0 h = 4 / 5 := by
      rw [Fin.sum_univ_two]
      simp [finTwoBeta0, finTwoDeltaLik]
    rw [hkl0, hsum, logb_four_div_five]
    ring
  have hL1 : L 1 = 3 / 5 := by
    change klDivD finTwoBeta1 α / Real.log 2 -
      Real.logb 2 (∑ h : Fin 2, finTwoBeta1.prob h * finTwoDeltaLik 1 h) = 3 / 5
    have hsum : ∑ h : Fin 2, finTwoBeta1.prob h * finTwoDeltaLik 1 h = 4 / 5 := by
      rw [Fin.sum_univ_two]
      simp [finTwoBeta1, finTwoDeltaLik]
    rw [hkl1, hsum, logb_four_div_five]
    ring
  have hkraft : (∑ y : Fin 2, (2 : ℝ) ^ (- L y)) = (2 : ℝ) ^ (2 / 5 : ℝ) := by
    rw [Fin.sum_univ_two, hL0, hL1, ← two_mul]
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (-(3 / 5 : ℝ)) = (2 : ℝ) ^ ((1 : ℝ) + -(3 / 5 : ℝ)) := by
      rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    rw [h2]
    norm_num
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (2 / 5 : ℝ) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  exact ⟨hL0, hL1, hkraft, hkraft ▸ hgt⟩

noncomputable def diracFun {H : Type*} [DecidableEq H] (h₀ : H) (h : H) : ℝ :=
  if h = h₀ then 1 else 0

theorem diracFun_hasSum_one {H : Type*} [DecidableEq H] (h₀ : H) :
    HasSum (diracFun h₀) 1 :=
  hasSum_ite_eq h₀ (1 : ℝ)

theorem variational_dirac_equiv {H F : Type*} [DecidableEq H]
    (M : TwoPartCode H F) (lik : F → ℝ) (h₀ : H) (f₀ : F)
    (hm : M.map h₀ = some f₀) (hα : 0 < M.prior h₀) (hl : 0 < lik f₀) :
    variationalELBO M (diracFun h₀) lik =
      -Real.logb 2 (M.prior h₀) + (-Real.logb 2 (lik f₀)) ∧
    (variationalELBO M (diracFun h₀) lik : EReal) = twoPartHypLength M lik h₀ := by
  have hreal : variationalELBO M (diracFun h₀) lik =
      -Real.logb 2 (M.prior h₀) + (-Real.logb 2 (lik f₀)) := by
    unfold variationalELBO klDivBits expectedNLLBits diracFun
    have h1 : (∑' h : H, if (if h = h₀ then (1 : ℝ) else 0) = 0 then 0 else
        (if h = h₀ then (1 : ℝ) else 0) * Real.logb 2 ((if h = h₀ then (1 : ℝ) else 0) / M.prior h)) =
        -Real.logb 2 (M.prior h₀) := by
      rw [tsum_eq_single h₀]
      · simp only [↓reduceIte, one_ne_zero, one_mul, one_div, Real.logb_inv]
      · intro h hne
        simp [hne]
    have h2 : (∑' h : H, if (if h = h₀ then (1 : ℝ) else 0) = 0 then 0 else
        match M.map h with
        | none => 0
        | some f => (if h = h₀ then (1 : ℝ) else 0) * (-Real.logb 2 (lik f))) =
        -Real.logb 2 (lik f₀) := by
      rw [tsum_eq_single h₀]
      · simp [hm]
      · intro h hne
        simp [hne]
    rw [h1, h2]
  refine ⟨hreal, ?_⟩
  rw [hreal]
  unfold twoPartHypLength negLog2EReal
  simp only [hm, hα, hl, ↓reduceIte, EReal.coe_add]

theorem variational_dirac_eq_twoPartHypLength {H F : Type*} [DecidableEq H]
    (M : TwoPartCode H F) (lik : F → ℝ) (h₀ : H) (f₀ : F)
    (hm : M.map h₀ = some f₀) (hα : 0 < M.prior h₀) (hl : 0 < lik f₀) :
    (variationalELBO M (diracFun h₀) lik : EReal) = twoPartHypLength M lik h₀ :=
  (variational_dirac_equiv M lik h₀ f₀ hm hα hl).2

theorem variational_dirac_ge_bayes {H F : Type*} [DecidableEq H]
    (M : TwoPartCode H F) (lik : F → ℝ) (h₀ : H) (f₀ : F)
    (hm : M.map h₀ = some f₀) (hα : 0 < M.prior h₀)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1) (hl₀ : 0 < lik f₀) :
    bayesCodeLength M lik ≤ variationalELBO M (diracFun h₀) lik := by
  have hsum_kl : Summable (fun h => if diracFun h₀ h = 0 then 0 else
      diracFun h₀ h * Real.logb 2 (diracFun h₀ h / M.prior h)) := by
    refine summable_of_ne_finset_zero (s := {h₀}) fun h hh => ?_
    have hne : h ≠ h₀ := Finset.notMem_singleton.mp hh
    simp [diracFun, hne]
  have hsum_nll : Summable (fun h => if diracFun h₀ h = 0 then 0 else
      match M.map h with
      | none => 0
      | some f => diracFun h₀ h * (-Real.logb 2 (lik f))) := by
    refine summable_of_ne_finset_zero (s := {h₀}) fun h hh => ?_
    have hne : h ≠ h₀ := Finset.notMem_singleton.mp hh
    simp [diracFun, hne]
  have hsupp : ∀ h, 0 < diracFun h₀ h → 0 < M.prior h ∧ ∃ f, M.map h = some f ∧ 0 < lik f := by
    intro h hh
    unfold diracFun at hh
    split_ifs at hh with heq
    · subst heq
      exact ⟨hα, f₀, hm, hl₀⟩
    · linarith
  exact (variational_eq_kl_posterior_add_bayes M (diracFun h₀) lik
    (fun h => by unfold diracFun; split_ifs <;> norm_num)
    (diracFun_hasSum_one h₀) hlik_nn hlik_le hsupp hsum_kl hsum_nll).2.2.2.2

structure AdaptiveVariationalCode (Ψ H F : Type*) where
  map : H → Option F
  priorFamily : Ψ → H → ℝ
  priorFamily_nonneg : ∀ ψ h, 0 ≤ priorFamily ψ h
  priorFamily_summable : ∀ ψ, Summable (priorFamily ψ)
  priorFamily_sum_le_one : ∀ ψ, ∑' h, priorFamily ψ h ≤ 1
  hyperLen : Ψ → ℝ
  hyper_kraft_summable : Summable (fun ψ => (2 : ℝ) ^ (- hyperLen ψ))
  hyper_kraft_le_one : ∑' ψ, (2 : ℝ) ^ (- hyperLen ψ) ≤ 1

def AdaptiveVariationalCode.codeAt {Ψ H F : Type*}
    (A : AdaptiveVariationalCode Ψ H F) (ψ : Ψ) : TwoPartCode H F where
  map := A.map
  prior := A.priorFamily ψ
  prior_nonneg := A.priorFamily_nonneg ψ
  prior_summable := A.priorFamily_summable ψ
  prior_sum_le_one := A.priorFamily_sum_le_one ψ

noncomputable def AdaptiveVariationalCode.elbo {Ψ H F : Type*}
    (A : AdaptiveVariationalCode Ψ H F) (ψ : Ψ) (β : H → ℝ) (lik : F → ℝ) : ℝ :=
  A.hyperLen ψ + variationalELBO (A.codeAt ψ) β lik

theorem AdaptiveVariationalCode.hyperBayes_le_elbo {Ψ H F : Type*} [Fintype Ψ]
    (A : AdaptiveVariationalCode Ψ H F) (ψ₀ : Ψ) (β : H → ℝ) (lik : F → ℝ)
    (hβ_nn : ∀ h, 0 ≤ β h) (hβ_sum : HasSum β 1)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < β h → 0 < A.priorFamily ψ₀ h ∧ ∃ f, A.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / A.priorFamily ψ₀ h)))
    (hnll_summ : Summable (fun h => if β h = 0 then 0 else
      match A.map h with
      | none => 0
      | some f => β h * (-Real.logb 2 (lik f)))) :
    - Real.logb 2 (∑ ψ : Ψ, (2 : ℝ) ^ (- A.hyperLen ψ) * bayesMarginalProb (A.codeAt ψ) lik) ≤
      A.elbo ψ₀ β lik := by
  have hvar := variational_eq_kl_posterior_add_bayes (A.codeAt ψ₀) β lik
    hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  have hZ₀_pos : 0 < bayesMarginalProb (A.codeAt ψ₀) lik := hvar.1
  have hw₀_pos : 0 < (2 : ℝ) ^ (- A.hyperLen ψ₀) := Real.rpow_pos_of_pos (by norm_num) _
  have hterm_le : (2 : ℝ) ^ (- A.hyperLen ψ₀) * bayesMarginalProb (A.codeAt ψ₀) lik ≤
      ∑ ψ : Ψ, (2 : ℝ) ^ (- A.hyperLen ψ) * bayesMarginalProb (A.codeAt ψ) lik :=
    Finset.single_le_sum
      (f := fun ψ => (2 : ℝ) ^ (- A.hyperLen ψ) * bayesMarginalProb (A.codeAt ψ) lik)
      (fun ψ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (bayesMarginalProb_nonneg (A.codeAt ψ) lik hlik_nn))
      (Finset.mem_univ ψ₀)
  have hprod_pos : 0 < (2 : ℝ) ^ (- A.hyperLen ψ₀) * bayesMarginalProb (A.codeAt ψ₀) lik :=
    mul_pos hw₀_pos hZ₀_pos
  have hlog_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hprod_pos hterm_le
  have hlog_prod : Real.logb 2 ((2 : ℝ) ^ (- A.hyperLen ψ₀) * bayesMarginalProb (A.codeAt ψ₀) lik) =
      - A.hyperLen ψ₀ + Real.logb 2 (bayesMarginalProb (A.codeAt ψ₀) lik) := by
    rw [Real.logb_mul hw₀_pos.ne' hZ₀_pos.ne', Real.logb_rpow (by norm_num) (by norm_num)]
  unfold AdaptiveVariationalCode.elbo
  have hbayes_le : bayesCodeLength (A.codeAt ψ₀) lik ≤ variationalELBO (A.codeAt ψ₀) β lik :=
    hvar.2.2.2.2
  unfold bayesCodeLength at hbayes_le
  linarith

theorem empirical_mixture_kl_eq_mul_Hb {M : ℕ} (c : Fin M → ℕ)
    (hN : 0 < ∑ i : Fin M, c i) :
    let N : ℝ := (∑ i : Fin M, c i : ℕ)
    let p : FinDist (Fin M) :=
      { prob := fun i => (c i : ℝ) / N
        nonneg := fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        sum_one := by
          rw [← Finset.sum_div]
          have hcast : (∑ i : Fin M, (c i : ℝ)) = N := by
            simp only [N, Nat.cast_sum]
          rw [hcast]
          dsimp only [N]
          exact div_self (by exact_mod_cast hN.ne') }
    (∑ i : Fin M, (c i : ℝ) * (-Real.logb 2 (p.prob i))) = N * Hb p := by
  intro N p
  rw [Hb_eq_sum p, Finset.mul_sum]
  have hNne : N ≠ 0 := by dsimp only [N]; exact_mod_cast hN.ne'
  refine Finset.sum_congr rfl fun i _ => ?_
  change (c i : ℝ) * (-Real.logb 2 ((c i : ℝ) / N)) =
    N * (((c i : ℝ) / N) * (-Real.logb 2 ((c i : ℝ) / N)))
  rw [← mul_assoc, mul_div_cancel₀ _ hNne]

theorem empirical_mixture_crossEntropy_ge_mul_Hb {M : ℕ} (c : Fin M → ℕ)
    (hN : 0 < ∑ i : Fin M, c i) (q : FinDist (Fin M)) (hq : ∀ i, 0 < q.prob i) :
    let N : ℝ := (∑ i : Fin M, c i : ℕ)
    let p : FinDist (Fin M) :=
      { prob := fun i => (c i : ℝ) / N
        nonneg := fun i => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        sum_one := by
          rw [← Finset.sum_div]
          have hcast : (∑ i : Fin M, (c i : ℝ)) = N := by simp only [N, Nat.cast_sum]
          rw [hcast]
          dsimp only [N]
          exact div_self (by exact_mod_cast hN.ne') }
    (∑ i : Fin M, (c i : ℝ) * (-Real.logb 2 (q.prob i))) = N * crossEntropyB p q ∧
    N * Hb p ≤ ∑ i : Fin M, (c i : ℝ) * (-Real.logb 2 (q.prob i)) := by
  intro N p
  have hNpos : 0 < N := by dsimp only [N]; exact_mod_cast hN
  have heq : (∑ i : Fin M, (c i : ℝ) * (- Real.logb 2 (q.prob i))) = N * crossEntropyB p q := by
    rw [crossEntropyB_eq_sum p q, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (c i : ℝ) * (- Real.logb 2 (q.prob i)) =
      N * (((c i : ℝ) / N) * (- Real.logb 2 (q.prob i)))
    rw [← mul_assoc, mul_div_cancel₀ _ hNpos.ne']
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hgibbs : Hb p ≤ crossEntropyB p q := by
    unfold Hb crossEntropyB
    exact div_le_div_of_nonneg_right (gibbs_inequality p q hq) hlog2.le
  exact ⟨heq, by rw [heq]; exact mul_le_mul_of_nonneg_left hgibbs hNpos.le⟩

inductive Ternary where
  | neg
  | zero
  | pos
deriving DecidableEq, Repr

instance : Fintype Ternary where
  elems := {.neg, .zero, .pos}
  complete x := by cases x <;> simp

def boolToTernary : Bool → Ternary
  | false => .neg
  | true => .pos

noncomputable def rademacherTernary : FinDist Ternary where
  prob
    | .neg => 1 / 2
    | .zero => 0
    | .pos => 1 / 2
  nonneg x := by cases x <;> norm_num
  sum_one := by
    rw [show (Finset.univ : Finset Ternary) = {.neg, .zero, .pos} from rfl]
    simp
    norm_num

noncomputable def freeBitPromptCol {R_s : ℕ} (S : Finset (Fin R_s))
    (bits : Fin R_s → Bool) (i : Fin R_s) : FinDist Ternary :=
  if i ∈ S then dirac (boolToTernary (bits i)) else rademacherTernary

theorem klDivD_dirac_rademacher (b : Bool) :
    klDivD (dirac (boolToTernary b)) rademacherTernary / Real.log 2 = 1 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hkl : klDivD (dirac (boolToTernary b)) rademacherTernary = Real.log 2 := by
    unfold klDivD
    rw [Finset.sum_eq_single (boolToTernary b)]
    · cases b <;>
        simp [boolToTernary, rademacherTernary, dirac_prob]
    · intro x _ hne
      simp [dirac_prob, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [hkl, div_self hlog2.ne']

theorem rademacher_free_bit_prompt_kl (R_s : ℕ) (S : Finset (Fin R_s))
    (bits : Fin R_s → Bool) :
    (∑ i : Fin R_s, klDivD (freeBitPromptCol S bits i) rademacherTernary / Real.log 2) =
      (S.card : ℝ) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin R_s)),
      klDivD (freeBitPromptCol S bits i) rademacherTernary / Real.log 2 =
        if i ∈ S then (1 : ℝ) else 0 := by
    intro i _
    unfold freeBitPromptCol
    split_ifs with hi
    · exact klDivD_dirac_rademacher (bits i)
    · rw [klDivD_self, zero_div]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, Finset.filter_mem_eq_inter, Finset.univ_inter, nsmul_eq_mul, mul_one]

theorem twoPart_minimizer_pareto {H F : Type*} (M : TwoPartCode H F) (lik : F → ℝ)
    (h₀ : H) (f₀ : F) (hm₀ : M.map h₀ = some f₀)
    (hα₀ : 0 < M.prior h₀) (hl₀ : 0 < lik f₀)
    (hmin : ∀ h f, M.map h = some f → 0 < M.prior h → 0 < lik f →
      (-Real.logb 2 (M.prior h₀)) + (-Real.logb 2 (lik f₀)) ≤
        (-Real.logb 2 (M.prior h)) + (-Real.logb 2 (lik f))) :
    let S : Set (ℝ × ℝ) :=
      {q | ∃ h f, M.map h = some f ∧ 0 < M.prior h ∧ 0 < lik f ∧
        q = (- Real.logb 2 (M.prior h), - Real.logb 2 (lik f))}
    Minimal (· ∈ S) (- Real.logb 2 (M.prior h₀), - Real.logb 2 (lik f₀)) := by
  intro S
  refine mdl_minimizer_pareto S (- Real.logb 2 (M.prior h₀), - Real.logb 2 (lik f₀)) ?_
  refine ⟨⟨h₀, f₀, hm₀, hα₀, hl₀, rfl⟩, ?_⟩
  rintro ⟨c₁, c₂⟩ ⟨h, f, hm, hα, hl, heq⟩ _
  cases heq
  exact hmin h f hm hα hl

theorem variational_mdl_core_synthesis :
    (let α : FinDist (Fin 2) := uniformDist (Fin 2)
     let β : Fin 2 → FinDist (Fin 2) := ![finTwoBeta0, finTwoBeta1]
     let L : Fin 2 → ℝ := fun y => logMarginalVariationalCode α (β y) (finTwoDeltaLik y)
     L 0 = 3 / 5 ∧ L 1 = 3 / 5 ∧ (1 : ℝ) < ∑ y : Fin 2, (2 : ℝ) ^ (- L y)) ∧
    (∀ (R_s : ℕ) (S : Finset (Fin R_s)) (bits : Fin R_s → Bool),
      (∑ i : Fin R_s, klDivD (freeBitPromptCol S bits i) rademacherTernary / Real.log 2) =
        (S.card : ℝ)) := by
  obtain ⟨h0, h1, _, hgt⟩ := jensen_log_marginal_kraft_counterexample
  exact ⟨⟨h0, h1, hgt⟩, rademacher_free_bit_prompt_kl⟩

assert_no_sorry softmaxProb_pos
assert_no_sorry softmaxProb_sum_one
assert_no_sorry datasetProb_pos
assert_no_sorry datasetProb_le_one
assert_no_sorry datasetNLL_nonneg
assert_no_sorry twoPart_min_eq_inf_im
assert_no_sorry bayesPosterior_hasSum_one
assert_no_sorry variational_eq_kl_posterior_add_bayes
assert_no_sorry VariationalCode.elbo_ge_bayes
assert_no_sorry logMarginalVariationalCode_le_finELBO
assert_no_sorry jensen_log_marginal_kraft_counterexample
assert_no_sorry variational_dirac_equiv
assert_no_sorry variational_dirac_ge_bayes
assert_no_sorry AdaptiveVariationalCode.hyperBayes_le_elbo
assert_no_sorry empirical_mixture_kl_eq_mul_Hb
assert_no_sorry empirical_mixture_crossEntropy_ge_mul_Hb
assert_no_sorry rademacher_free_bit_prompt_kl
assert_no_sorry twoPart_minimizer_pareto
assert_no_sorry variational_mdl_core_synthesis

assert_pure_kernel softmaxProb_pos
assert_pure_kernel softmaxProb_sum_one
assert_pure_kernel datasetProb_pos
assert_pure_kernel datasetProb_le_one
assert_pure_kernel datasetNLL_nonneg
assert_pure_kernel twoPart_min_eq_inf_im
assert_pure_kernel bayesPosterior_hasSum_one
assert_pure_kernel variational_eq_kl_posterior_add_bayes
assert_pure_kernel VariationalCode.elbo_ge_bayes
assert_pure_kernel logMarginalVariationalCode_le_finELBO
assert_pure_kernel jensen_log_marginal_kraft_counterexample
assert_pure_kernel variational_dirac_equiv
assert_pure_kernel variational_dirac_ge_bayes
assert_pure_kernel AdaptiveVariationalCode.hyperBayes_le_elbo
assert_pure_kernel empirical_mixture_kl_eq_mul_Hb
assert_pure_kernel empirical_mixture_crossEntropy_ge_mul_Hb
assert_pure_kernel rademacher_free_bit_prompt_kl
assert_pure_kernel twoPart_minimizer_pareto
assert_pure_kernel variational_mdl_core_synthesis

end PhysProof.InformationTheory.VariationalMDL
