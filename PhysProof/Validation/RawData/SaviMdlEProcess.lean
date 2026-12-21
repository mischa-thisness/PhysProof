import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Validation.RawData.E4DischargeCore
import PhysProof.Foundations.InformationTheory.VariationalMDLCode
import PhysProof.Foundations.PhysicalConstants

/-! SAVI MDL E-Process & Dimensional Boost — Guarded Bayesian/hyper-Bayes redundancy e-variables, dominated two-part/ELBO/upper-bound transfer, CIC_0 DyadicLBInt block domination, and dimensional `U_Z⁻¹` wealth boost. -/

set_option linter.style.longLine false

namespace PhysProof.Validation.RawData.SaviMdlEProcess

open Real Finset
open PhysProof.InformationTheory PhysProof.InformationTheory.VariationalMDL
open PhysProof.Validation.RawData
open scoped BigOperators

theorem dyadic_dominated_block_linked (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) (f_mdl : MicroKernel.DyadicLBInt)
    (hlink : b.LinkedToNullModel m)
    (hle : MicroKernel.DyadicLBInt.le f_mdl b.factor) :
    WealthFactorBlock.LinkedToNullModel m ⟨b.outcome, f_mdl, b.count⟩ := by
  refine ⟨hlink.1, hlink.2.1, fun t h => ?_⟩
  have h1 : f_mdl.mant * MicroKernel.pow2Num f_mdl.exp * MicroKernel.pow2Den b.factor.exp ≤
      b.factor.mant * MicroKernel.pow2Num b.factor.exp * MicroKernel.pow2Den f_mdl.exp := hle
  have h2 := hlink.2.2 t h
  have h3 := Nat.mul_le_mul_right m.betDen h1
  have h4 := Nat.mul_le_mul_right (MicroKernel.pow2Den f_mdl.exp) h2
  have h5 :
      (f_mdl.mant * m.betDen * MicroKernel.pow2Num f_mdl.exp) * MicroKernel.pow2Den b.factor.exp =
      (f_mdl.mant * MicroKernel.pow2Num f_mdl.exp * MicroKernel.pow2Den b.factor.exp) * m.betDen := by
    rw [PhysProof.ZeroAxiomKit.nat_mul_assoc f_mdl.mant m.betDen,
      Nat.mul_comm m.betDen (MicroKernel.pow2Num f_mdl.exp),
      ← PhysProof.ZeroAxiomKit.nat_mul_assoc f_mdl.mant,
      PhysProof.ZeroAxiomKit.nat_mul_assoc _ m.betDen (MicroKernel.pow2Den b.factor.exp),
      Nat.mul_comm m.betDen (MicroKernel.pow2Den b.factor.exp),
      ← PhysProof.ZeroAxiomKit.nat_mul_assoc]
  have h6 :
      (b.factor.mant * MicroKernel.pow2Num b.factor.exp * MicroKernel.pow2Den f_mdl.exp) * m.betDen =
      (b.factor.mant * m.betDen * MicroKernel.pow2Num b.factor.exp) * MicroKernel.pow2Den f_mdl.exp := by
    rw [PhysProof.ZeroAxiomKit.nat_mul_assoc (b.factor.mant * MicroKernel.pow2Num b.factor.exp) (MicroKernel.pow2Den f_mdl.exp) m.betDen,
      Nat.mul_comm (MicroKernel.pow2Den f_mdl.exp) m.betDen,
      ← PhysProof.ZeroAxiomKit.nat_mul_assoc (b.factor.mant * MicroKernel.pow2Num b.factor.exp) m.betDen,
      PhysProof.ZeroAxiomKit.nat_mul_assoc b.factor.mant (MicroKernel.pow2Num b.factor.exp) m.betDen,
      Nat.mul_comm (MicroKernel.pow2Num b.factor.exp) m.betDen,
      ← PhysProof.ZeroAxiomKit.nat_mul_assoc b.factor.mant m.betDen (MicroKernel.pow2Num b.factor.exp)]
  have h7 :
      (m.betNum t h b.outcome * MicroKernel.pow2Den b.factor.exp) * MicroKernel.pow2Den f_mdl.exp =
      (m.betNum t h b.outcome * MicroKernel.pow2Den f_mdl.exp) * MicroKernel.pow2Den b.factor.exp := by
    rw [PhysProof.ZeroAxiomKit.nat_mul_assoc,
      Nat.mul_comm (MicroKernel.pow2Den b.factor.exp) (MicroKernel.pow2Den f_mdl.exp),
      ← PhysProof.ZeroAxiomKit.nat_mul_assoc]
  have hchain :
      (f_mdl.mant * m.betDen * MicroKernel.pow2Num f_mdl.exp) * MicroKernel.pow2Den b.factor.exp ≤
      (m.betNum t h b.outcome * MicroKernel.pow2Den f_mdl.exp) * MicroKernel.pow2Den b.factor.exp :=
    Nat.le_trans (Nat.le_trans (h5 ▸ h3) (h6 ▸ h4)) (Nat.le_of_eq h7)
  exact Nat.le_of_mul_le_mul_right hchain (MicroKernel.pow2Den_pos b.factor.exp)

theorem savi_mdl_block_domination_cic0_certificate (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) (f_mdl f_lb : MicroKernel.DyadicLBInt)
    (hlink : b.LinkedToNullModel m)
    (hle_mdl : MicroKernel.DyadicLBInt.le f_mdl b.factor)
    (hle_lb : MicroKernel.DyadicLBInt.le f_lb f_mdl) :
    WealthFactorBlock.LinkedToNullModel m ⟨b.outcome, f_mdl, b.count⟩ ∧
    WealthFactorBlock.LinkedToNullModel m ⟨b.outcome, f_lb, b.count⟩ :=
  ⟨dyadic_dominated_block_linked m b f_mdl hlink hle_mdl,
   dyadic_dominated_block_linked m b f_lb hlink
     (MicroKernel.DyadicLBInt.le_trans hle_lb hle_mdl)⟩

theorem savi_mdl_ville_domination_certificate (m : NullOutcomeModel Nat)
    (b : WealthFactorBlock) (f_mdl : MicroKernel.DyadicLBInt)
    (hlink : b.LinkedToNullModel m)
    (hle : MicroKernel.DyadicLBInt.le f_mdl b.factor)
    (n initW thresh : Nat) :
    let b_mdl : WealthFactorBlock := ⟨b.outcome, f_mdl, b.count⟩
    WealthFactorBlock.LinkedToNullModel m b_mdl ∧
    foldRealizedNullProbNum m [] [b_mdl] * (foldWealthExact [b_mdl]).mant *
        MicroKernel.pow2Num (foldWealthExact [b_mdl]).exp ≤
      foldNullProbDen m [b_mdl] * MicroKernel.pow2Den (foldWealthExact [b_mdl]).exp ∧
    thresh * MicroKernel.hitMass m.outcomes m.nullKernel m.nullDen
        m.betNum m.betDen n [] initW thresh ≤
      initW * m.nullDen ^ n := by
  intro b_mdl
  have hlink_mdl : WealthFactorBlock.LinkedToNullModel m b_mdl :=
    dyadic_dominated_block_linked m b f_mdl hlink hle
  have hall : ∀ x, x ∈ [b_mdl] → x.LinkedToNullModel m := by
    intro x hx
    cases hx with
    | head => exact hlink_mdl
    | tail _ htail => cases htail
  exact ⟨hlink_mdl,
    foldRealizedNullProb_mul_foldWealthExact_le m [b_mdl] [] hall,
    m.ville_bound n initW thresh⟩

open Classical in
noncomputable def bayesRedundancyE {H F : Type*} (L₀ : ℝ)
    (M : TwoPartCode H F) (lik : F → ℝ) : ℝ :=
  if 0 < bayesMarginalProb M lik then
    (2 : ℝ) ^ (L₀ - bayesCodeLength M lik)
  else
    0

open Classical in
noncomputable def twoPartRedundancyE {H F : Type*} (L₀ : ℝ)
    (M : TwoPartCode H F) (h : H) (f : F) (lik : F → ℝ) : ℝ :=
  if M.map h = some f ∧ 0 < M.prior h ∧ 0 < lik f then
    (2 : ℝ) ^ (L₀ - (-Real.logb 2 (M.prior h) + (-Real.logb 2 (lik f))))
  else
    0

open Classical in
noncomputable def elboRedundancyE {H F : Type*} (L₀ : ℝ)
    (M : TwoPartCode H F) (β : H → ℝ) (lik : F → ℝ) : ℝ :=
  if 0 < bayesMarginalProb M lik then
    (2 : ℝ) ^ (L₀ - variationalELBO M β lik)
  else
    0

noncomputable def hyperBayesMarginal {Ψ H F : Type*} [Fintype Ψ]
    (A : AdaptiveVariationalCode Ψ H F) (lik : F → ℝ) : ℝ :=
  ∑ ψ : Ψ, (2 : ℝ) ^ (-A.hyperLen ψ) * bayesMarginalProb (A.codeAt ψ) lik

open Classical in
noncomputable def hyperBayesRedundancyE {Ψ H F : Type*} [Fintype Ψ] (L₀ : ℝ)
    (A : AdaptiveVariationalCode Ψ H F) (lik : F → ℝ) : ℝ :=
  if 0 < hyperBayesMarginal A lik then
    (2 : ℝ) ^ (L₀ - (-Real.logb 2 (hyperBayesMarginal A lik)))
  else
    0

open Classical in
noncomputable def adaptiveElboRedundancyE {Ψ H F : Type*} (L₀ : ℝ)
    (A : AdaptiveVariationalCode Ψ H F) (ψ : Ψ) (β : H → ℝ) (lik : F → ℝ) : ℝ :=
  if 0 < bayesMarginalProb (A.codeAt ψ) lik then
    (2 : ℝ) ^ (L₀ - A.elbo ψ β lik)
  else
    0

theorem bayesRedundancyE_eq_ratio {H F : Type*} {p₀ : ℝ} (hp₀ : 0 < p₀)
    (M : TwoPartCode H F) (lik : F → ℝ) (hlik_nn : ∀ f, 0 ≤ lik f) :
    bayesRedundancyE (-Real.logb 2 p₀) M lik = bayesMarginalProb M lik / p₀ := by
  unfold bayesRedundancyE
  by_cases hZ : 0 < bayesMarginalProb M lik
  · simp only [hZ, ↓reduceIte]
    unfold bayesCodeLength
    have harg : -Real.logb 2 p₀ - (-Real.logb 2 (bayesMarginalProb M lik)) =
        Real.logb 2 (bayesMarginalProb M lik / p₀) := by
      rw [Real.logb_div hZ.ne' hp₀.ne']
      ring
    rw [harg, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hZ hp₀)]
  · simp only [hZ, ↓reduceIte]
    have hZ0 : bayesMarginalProb M lik = 0 :=
      le_antisymm (not_lt.mp hZ) (bayesMarginalProb_nonneg M lik hlik_nn)
    rw [hZ0, zero_div]

theorem bayesian_redundancy_e_expectation_le_one {Ω H F : Type*} [Fintype Ω]
    (P₀ : FinDist Ω) (hP₀ : ∀ ω, 0 < P₀.prob ω)
    (M : TwoPartCode H F) (lik : F → Ω → ℝ)
    (hlik_nn : ∀ f ω, 0 ≤ lik f ω) (hlik_sum : ∀ f, ∑ ω : Ω, lik f ω ≤ 1) :
    (∀ ω, 0 ≤ bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω)) ∧
    (∀ ω, bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω) =
      bayesMarginalProb M (fun f => lik f ω) / P₀.prob ω) ∧
    (∑ ω : Ω, P₀.prob ω *
      bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω)) ≤ 1 := by
  have hlik_le : ∀ f ω, lik f ω ≤ 1 := fun f ω =>
    le_trans (Finset.single_le_sum (fun ω' _ => hlik_nn f ω') (Finset.mem_univ ω)) (hlik_sum f)
  have hratio : ∀ ω, bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω) =
      bayesMarginalProb M (fun f => lik f ω) / P₀.prob ω := fun ω =>
    bayesRedundancyE_eq_ratio (hP₀ ω) M (fun f => lik f ω) (fun f => hlik_nn f ω)
  have hnn : ∀ ω, 0 ≤ bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω) := fun ω => by
    rw [hratio ω]
    exact div_nonneg (bayesMarginalProb_nonneg M _ (fun f => hlik_nn f ω)) (hP₀ ω).le
  have hexp : (∑ ω : Ω, P₀.prob ω *
      bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω)) ≤ 1 := by
    have hsimp : ∀ ω ∈ (Finset.univ : Finset Ω),
        P₀.prob ω * bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) M (fun f => lik f ω) =
          bayesMarginalProb M (fun f => lik f ω) := fun ω _ => by
      rw [hratio ω, mul_div_cancel₀ _ (hP₀ ω).ne']
    rw [Finset.sum_congr rfl hsimp]
    unfold bayesMarginalProb
    have htsum_eq : (∑ ω : Ω, ∑' h : H, bayesTerm M (fun f => lik f ω) h) =
        ∑' h : H, ∑ ω : Ω, bayesTerm M (fun f => lik f ω) h := by
      symm
      exact Summable.tsum_finsetSum fun ω _ =>
        bayesTerm_summable M (fun f => lik f ω) (fun f => hlik_nn f ω) (fun f => hlik_le f ω)
    rw [htsum_eq]
    have hle_prior : ∀ h : H, (∑ ω : Ω, bayesTerm M (fun f => lik f ω) h) ≤ M.prior h := by
      intro h
      unfold bayesTerm
      cases hm : M.map h with
      | none =>
        simp [M.prior_nonneg h]
      | some f =>
        rw [← Finset.mul_sum]
        calc M.prior h * (∑ ω : Ω, lik f ω)
            ≤ M.prior h * 1 := mul_le_mul_of_nonneg_left (hlik_sum f) (M.prior_nonneg h)
          _ = M.prior h := mul_one _
    have hsum_summ : Summable (fun h : H => ∑ ω : Ω, bayesTerm M (fun f => lik f ω) h) :=
      M.prior_summable.of_nonneg_of_le
        (fun h => Finset.sum_nonneg fun ω _ => bayesTerm_nonneg M _ (fun f => hlik_nn f ω) h)
        hle_prior
    calc (∑' h : H, ∑ ω : Ω, bayesTerm M (fun f => lik f ω) h)
        ≤ ∑' h : H, M.prior h := hsum_summ.tsum_le_tsum hle_prior M.prior_summable
      _ ≤ 1 := M.prior_sum_le_one
  exact ⟨hnn, hratio, hexp⟩

theorem hyperBayes_redundancy_e_expectation_le_one {Ω Ψ H F : Type*} [Fintype Ω] [Fintype Ψ]
    (P₀ : FinDist Ω) (hP₀ : ∀ ω, 0 < P₀.prob ω)
    (A : AdaptiveVariationalCode Ψ H F) (lik : F → Ω → ℝ)
    (hlik_nn : ∀ f ω, 0 ≤ lik f ω) (hlik_sum : ∀ f, ∑ ω : Ω, lik f ω ≤ 1) :
    (∀ ω, 0 ≤ hyperBayesRedundancyE (-Real.logb 2 (P₀.prob ω)) A (fun f => lik f ω)) ∧
    (∑ ω : Ω, P₀.prob ω *
      hyperBayesRedundancyE (-Real.logb 2 (P₀.prob ω)) A (fun f => lik f ω)) ≤ 1 := by
  have hratio : ∀ ω, hyperBayesRedundancyE (-Real.logb 2 (P₀.prob ω)) A (fun f => lik f ω) =
      hyperBayesMarginal A (fun f => lik f ω) / P₀.prob ω := by
    intro ω
    unfold hyperBayesRedundancyE
    have hM_nn : 0 ≤ hyperBayesMarginal A (fun f => lik f ω) :=
      Finset.sum_nonneg fun ψ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (bayesMarginalProb_nonneg (A.codeAt ψ) _ (fun f => hlik_nn f ω))
    by_cases hM : 0 < hyperBayesMarginal A (fun f => lik f ω)
    · simp only [hM, ↓reduceIte]
      have harg : -Real.logb 2 (P₀.prob ω) - (-Real.logb 2 (hyperBayesMarginal A (fun f => lik f ω))) =
          Real.logb 2 (hyperBayesMarginal A (fun f => lik f ω) / P₀.prob ω) := by
        rw [Real.logb_div hM.ne' (hP₀ ω).ne']
        ring
      rw [harg, Real.rpow_logb (by norm_num) (by norm_num) (div_pos hM (hP₀ ω))]
    · simp only [hM, ↓reduceIte]
      have hM0 : hyperBayesMarginal A (fun f => lik f ω) = 0 := le_antisymm (not_lt.mp hM) hM_nn
      rw [hM0, zero_div]
  have hnn : ∀ ω, 0 ≤ hyperBayesRedundancyE (-Real.logb 2 (P₀.prob ω)) A (fun f => lik f ω) := by
    intro ω
    rw [hratio ω]
    refine div_nonneg ?_ (hP₀ ω).le
    exact Finset.sum_nonneg fun ψ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (bayesMarginalProb_nonneg (A.codeAt ψ) _ (fun f => hlik_nn f ω))
  have hexp : (∑ ω : Ω, P₀.prob ω *
      hyperBayesRedundancyE (-Real.logb 2 (P₀.prob ω)) A (fun f => lik f ω)) ≤ 1 := by
    have hsimp : ∀ ω ∈ (Finset.univ : Finset Ω),
        P₀.prob ω * hyperBayesRedundancyE (-Real.logb 2 (P₀.prob ω)) A (fun f => lik f ω) =
          hyperBayesMarginal A (fun f => lik f ω) := fun ω _ => by
      rw [hratio ω, mul_div_cancel₀ _ (hP₀ ω).ne']
    rw [Finset.sum_congr rfl hsimp]
    unfold hyperBayesMarginal
    rw [Finset.sum_comm]
    have hper : ∀ ψ ∈ (Finset.univ : Finset Ψ),
        (∑ ω : Ω, (2 : ℝ) ^ (-A.hyperLen ψ) * bayesMarginalProb (A.codeAt ψ) (fun f => lik f ω)) ≤
          (2 : ℝ) ^ (-A.hyperLen ψ) := by
      intro ψ _
      rw [← Finset.mul_sum]
      have hpsi := (bayesian_redundancy_e_expectation_le_one P₀ hP₀ (A.codeAt ψ) lik hlik_nn hlik_sum)
      have hsum_eq : (∑ ω : Ω, bayesMarginalProb (A.codeAt ψ) (fun f => lik f ω)) =
          ∑ ω : Ω, P₀.prob ω *
            bayesRedundancyE (-Real.logb 2 (P₀.prob ω)) (A.codeAt ψ) (fun f => lik f ω) := by
        refine Finset.sum_congr rfl fun ω _ => ?_
        rw [hpsi.2.1 ω, mul_div_cancel₀ _ (hP₀ ω).ne']
      calc (2 : ℝ) ^ (-A.hyperLen ψ) * (∑ ω : Ω, bayesMarginalProb (A.codeAt ψ) (fun f => lik f ω))
          ≤ (2 : ℝ) ^ (-A.hyperLen ψ) * 1 :=
            mul_le_mul_of_nonneg_left (hsum_eq ▸ hpsi.2.2) (Real.rpow_nonneg (by norm_num) _)
        _ = (2 : ℝ) ^ (-A.hyperLen ψ) := mul_one _
    calc (∑ ψ : Ψ, ∑ ω : Ω, (2 : ℝ) ^ (-A.hyperLen ψ) *
            bayesMarginalProb (A.codeAt ψ) (fun f => lik f ω))
        ≤ ∑ ψ : Ψ, (2 : ℝ) ^ (-A.hyperLen ψ) := Finset.sum_le_sum hper
      _ = ∑' ψ : Ψ, (2 : ℝ) ^ (-A.hyperLen ψ) := (tsum_fintype _).symm
      _ ≤ 1 := A.hyper_kraft_le_one
  exact ⟨hnn, hexp⟩

theorem twoPart_redundancy_dominated_by_bayes {H F : Type*} [DecidableEq H]
    (L₀ : ℝ) (M : TwoPartCode H F) (lik : F → ℝ) (h₀ : H) (f₀ : F)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1) :
    0 ≤ twoPartRedundancyE L₀ M h₀ f₀ lik ∧
    twoPartRedundancyE L₀ M h₀ f₀ lik ≤ bayesRedundancyE L₀ M lik := by
  unfold twoPartRedundancyE bayesRedundancyE
  by_cases hcond : M.map h₀ = some f₀ ∧ 0 < M.prior h₀ ∧ 0 < lik f₀
  · obtain ⟨hm, hα, hl₀⟩ := hcond
    have hZpos : 0 < bayesMarginalProb M lik := by
      have hterm : 0 < bayesTerm M lik h₀ := by simp [bayesTerm, hm, mul_pos hα hl₀]
      exact lt_of_lt_of_le hterm
        ((bayesTerm_summable M lik hlik_nn hlik_le).le_tsum h₀
          (fun h' _ => bayesTerm_nonneg M lik hlik_nn h'))
    simp only [hm, hα, hl₀, and_self, hZpos, ↓reduceIte]
    have hge := variational_dirac_ge_bayes M lik h₀ f₀ hm hα hlik_nn hlik_le hl₀
    rw [(variational_dirac_equiv M lik h₀ f₀ hm hα hl₀).1] at hge
    exact ⟨Real.rpow_nonneg (by norm_num) _,
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩
  · simp only [hcond, ↓reduceIte]
    refine ⟨le_rfl, ?_⟩
    split_ifs
    · exact Real.rpow_nonneg (by norm_num) _
    · exact le_rfl

theorem elbo_redundancy_dominated_by_bayes {H F : Type*}
    (L₀ : ℝ) (M : TwoPartCode H F) (β : H → ℝ) (lik : F → ℝ)
    (hβ_nn : ∀ h, 0 ≤ β h) (hβ_sum : HasSum β 1)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < β h → 0 < M.prior h ∧ ∃ f, M.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)))
    (hnll_summ : Summable (fun h => if β h = 0 then 0 else
      match M.map h with
      | none => 0
      | some f => β h * (-Real.logb 2 (lik f)))) :
    0 ≤ elboRedundancyE L₀ M β lik ∧
    elboRedundancyE L₀ M β lik ≤ bayesRedundancyE L₀ M lik := by
  have hvar := variational_eq_kl_posterior_add_bayes M β lik
    hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  have hZpos : 0 < bayesMarginalProb M lik := hvar.1
  have hle : bayesCodeLength M lik ≤ variationalELBO M β lik := hvar.2.2.2.2
  unfold elboRedundancyE bayesRedundancyE
  simp only [hZpos, ↓reduceIte]
  exact ⟨Real.rpow_nonneg (by norm_num) _,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)⟩

theorem adaptiveElbo_redundancy_dominated_by_hyperBayes {Ψ H F : Type*} [Fintype Ψ]
    (L₀ : ℝ) (A : AdaptiveVariationalCode Ψ H F) (ψ₀ : Ψ) (β : H → ℝ) (lik : F → ℝ)
    (hβ_nn : ∀ h, 0 ≤ β h) (hβ_sum : HasSum β 1)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < β h → 0 < A.priorFamily ψ₀ h ∧ ∃ f, A.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / A.priorFamily ψ₀ h)))
    (hnll_summ : Summable (fun h => if β h = 0 then 0 else
      match A.map h with
      | none => 0
      | some f => β h * (-Real.logb 2 (lik f)))) :
    0 ≤ adaptiveElboRedundancyE L₀ A ψ₀ β lik ∧
    adaptiveElboRedundancyE L₀ A ψ₀ β lik ≤ hyperBayesRedundancyE L₀ A lik := by
  have hvar := variational_eq_kl_posterior_add_bayes (A.codeAt ψ₀) β lik
    hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  have hZ₀ : 0 < bayesMarginalProb (A.codeAt ψ₀) lik := hvar.1
  have hM_pos : 0 < hyperBayesMarginal A lik := by
    have hterm : 0 < (2 : ℝ) ^ (-A.hyperLen ψ₀) * bayesMarginalProb (A.codeAt ψ₀) lik :=
      mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hZ₀
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (f := fun ψ => (2 : ℝ) ^ (-A.hyperLen ψ) * bayesMarginalProb (A.codeAt ψ) lik)
      (fun ψ _ => mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (bayesMarginalProb_nonneg (A.codeAt ψ) lik hlik_nn))
      (Finset.mem_univ ψ₀))
  have hle := A.hyperBayes_le_elbo ψ₀ β lik hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  unfold adaptiveElboRedundancyE hyperBayesRedundancyE
  simp only [hZ₀, hM_pos, ↓reduceIte]
  exact ⟨Real.rpow_nonneg (by norm_num) _,
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by unfold hyperBayesMarginal; linarith)⟩

theorem upper_bound_elbo_redundancy_dominated_by_bayes {H F : Type*}
    (L₀ L_ub : ℝ) (M : TwoPartCode H F) (β : H → ℝ) (lik : F → ℝ)
    (hβ_nn : ∀ h, 0 ≤ β h) (hβ_sum : HasSum β 1)
    (hlik_nn : ∀ f, 0 ≤ lik f) (hlik_le : ∀ f, lik f ≤ 1)
    (hsupp : ∀ h, 0 < β h → 0 < M.prior h ∧ ∃ f, M.map h = some f ∧ 0 < lik f)
    (hkl_summ : Summable (fun h => if β h = 0 then 0 else β h * Real.logb 2 (β h / M.prior h)))
    (hnll_summ : Summable (fun h => if β h = 0 then 0 else
      match M.map h with
      | none => 0
      | some f => β h * (-Real.logb 2 (lik f))))
    (hub : variationalELBO M β lik ≤ L_ub) :
    0 ≤ (2 : ℝ) ^ (L₀ - L_ub) ∧
    (2 : ℝ) ^ (L₀ - L_ub) ≤ elboRedundancyE L₀ M β lik ∧
    elboRedundancyE L₀ M β lik ≤ bayesRedundancyE L₀ M lik := by
  have hvar := variational_eq_kl_posterior_add_bayes M β lik
    hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  have hdom := elbo_redundancy_dominated_by_bayes L₀ M β lik
    hβ_nn hβ_sum hlik_nn hlik_le hsupp hkl_summ hnll_summ
  refine ⟨Real.rpow_nonneg (by norm_num) _, ?_, hdom.2⟩
  unfold elboRedundancyE
  simp only [hvar.1, ↓reduceIte]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem dominated_evalue_markov_typeI_control {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (P₀ : FinDist Ω) (E_dom E_mdl : Ω → ℝ)
    (hE_exp : ∑ ω : Ω, P₀.prob ω * E_dom ω ≤ 1)
    (hdom : ∀ ω, 0 ≤ E_mdl ω ∧ E_mdl ω ≤ E_dom ω)
    (δ : ℝ) (hδ : 0 < δ) :
    (∑ ω ∈ Finset.univ.filter (fun ω : Ω => (1 / δ : ℝ) ≤ E_mdl ω), P₀.prob ω) ≤ δ := by
  set S : Finset Ω := Finset.univ.filter (fun ω : Ω => (1 / δ : ℝ) ≤ E_mdl ω)
  have h1 : (1 / δ : ℝ) * (∑ ω ∈ S, P₀.prob ω) ≤ ∑ ω ∈ S, P₀.prob ω * E_dom ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ω hω => ?_
    have hthr : (1 / δ : ℝ) ≤ E_mdl ω := (Finset.mem_filter.mp hω).2
    have hle : (1 / δ : ℝ) ≤ E_dom ω := le_trans hthr (hdom ω).2
    calc (1 / δ : ℝ) * P₀.prob ω
        = P₀.prob ω * (1 / δ : ℝ) := mul_comm _ _
      _ ≤ P₀.prob ω * E_dom ω := mul_le_mul_of_nonneg_left hle (P₀.nonneg ω)
  have h2 : (∑ ω ∈ S, P₀.prob ω * E_dom ω) ≤ ∑ ω : Ω, P₀.prob ω * E_dom ω :=
    Finset.sum_le_univ_sum_of_nonneg fun ω =>
      mul_nonneg (P₀.nonneg ω) (le_trans (hdom ω).1 (hdom ω).2)
  have h3 : (1 / δ : ℝ) * (∑ ω ∈ S, P₀.prob ω) ≤ 1 := le_trans (le_trans h1 h2) hE_exp
  have h4 := mul_le_mul_of_nonneg_left h3 hδ.le
  rw [← mul_assoc, one_div, mul_inv_cancel₀ hδ.ne', one_mul, mul_one] at h4
  exact h4

theorem jensen_eq10_breaks_savi_supermartingale :
    let α : FinDist (Fin 2) := uniformDist (Fin 2)
    let β : Fin 2 → FinDist (Fin 2) := ![finTwoBeta0, finTwoBeta1]
    let L : Fin 2 → ℝ := fun y => logMarginalVariationalCode α (β y) (finTwoDeltaLik y)
    (1 : ℝ) < ∑ y : Fin 2, (uniformDist (Fin 2)).prob y * (2 : ℝ) ^ ((1 : ℝ) - L y) := by
  intro α β L
  obtain ⟨_, _, _, hgt⟩ := jensen_log_marginal_kraft_counterexample
  have heq : (∑ y : Fin 2, (uniformDist (Fin 2)).prob y * (2 : ℝ) ^ ((1 : ℝ) - L y)) =
      ∑ y : Fin 2, (2 : ℝ) ^ (-L y) := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have hprob : (uniformDist (Fin 2)).prob y = 1 / 2 := by
      simp [uniformDist]
    rw [hprob, sub_eq_add_neg, Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]
    ring
  rw [heq]
  exact hgt

noncomputable def unitChartConditionedPrior {H : Type*} [DecidableEq H]
    (α : H → ℝ) (dimOf : H → Dimension) (d_target : Dimension)
    (U_Z : ℝ) (h : H) : ℝ :=
  if dimOf h = d_target then α h / U_Z else 0

theorem dimensional_prior_conditioning_wealth_boost {H F : Type*} [DecidableEq H]
    (d_target : Dimension) (dimOf : H → Dimension)
    (M : TwoPartCode H F) (F_excl : Finset H) (hF_ne : F_excl.Nonempty)
    (hF_ill : ∀ h ∈ F_excl, dimOf h ≠ d_target ∧ 0 < M.prior h)
    (hUZ_pos : 0 < 1 - ∑ h ∈ F_excl, M.prior h)
    (h_good : ∃ h₀ f₀, dimOf h₀ = d_target ∧ M.map h₀ = some f₀ ∧ 0 < M.prior h₀) :
    let U_Z : ℝ := 1 - ∑ h ∈ F_excl, M.prior h
    U_Z < 1 ∧
    (1 : ℝ) < U_Z⁻¹ ∧
    (0 : ℝ) < -Real.logb 2 U_Z ∧
    (∃ M_cond M_restr : TwoPartCode H F,
      (∃ h₀ f₀, 0 < M_cond.prior h₀ ∧ M_cond.map h₀ = some f₀) ∧
      (∀ h, M_cond.prior h = unitChartConditionedPrior M.prior dimOf d_target U_Z h) ∧
      (∀ h, M_restr.prior h = if dimOf h = d_target then M.prior h else 0) ∧
      (∀ L₀ lik, (∀ f, 0 ≤ lik f) → (∀ f, lik f ≤ 1) →
        bayesMarginalProb M_cond lik = U_Z⁻¹ * bayesMarginalProb M_restr lik ∧
        bayesRedundancyE L₀ M_cond lik = U_Z⁻¹ * bayesRedundancyE L₀ M_restr lik)) ∧
    (∀ h : H, dimOf h = d_target → 0 < M.prior h →
      -Real.logb 2 (unitChartConditionedPrior M.prior dimOf d_target U_Z h) =
        -Real.logb 2 (M.prior h) - (-Real.logb 2 U_Z)) := by
  intro U_Z
  have hexcl_pos : 0 < ∑ h ∈ F_excl, M.prior h :=
    Finset.sum_pos (fun h hh => (hF_ill h hh).2) hF_ne
  have hUZ_lt1 : U_Z < 1 := by linarith
  have hinv_gt1 : (1 : ℝ) < U_Z⁻¹ := one_lt_inv_iff₀.mpr ⟨hUZ_pos, hUZ_lt1⟩
  have hbits_pos : (0 : ℝ) < -Real.logb 2 U_Z := by
    have hlog := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hUZ_pos hUZ_lt1
    linarith
  have hdim_summ : Summable (fun h : H => if dimOf h = d_target then M.prior h else 0) :=
    M.prior_summable.of_nonneg_of_le
      (fun h => by split_ifs <;> [exact M.prior_nonneg h; exact le_rfl])
      (fun h => by split_ifs <;> [exact le_rfl; exact M.prior_nonneg h])
  have hZdim_le : (∑' h : H, if dimOf h = d_target then M.prior h else 0) ≤ U_Z := by
    have hsplit : ∀ h : H,
        (if dimOf h = d_target then M.prior h else 0) +
          (if h ∈ F_excl then M.prior h else 0) ≤ M.prior h := by
      intro h
      by_cases hd : dimOf h = d_target
      · have hnot : h ∉ F_excl := fun hf => (hF_ill h hf).1 hd
        simp [hd, hnot]
      · by_cases hf : h ∈ F_excl
        · simp [hd, hf]
        · simp [hd, hf, M.prior_nonneg h]
    have hexcl_summ : Summable (fun h : H => if h ∈ F_excl then M.prior h else 0) :=
      summable_of_ne_finset_zero (s := F_excl) fun h hh => by simp only [hh, ↓reduceIte]
    have hsum_le := (hdim_summ.add hexcl_summ).tsum_le_tsum hsplit M.prior_summable
    rw [hdim_summ.tsum_add hexcl_summ] at hsum_le
    have hexcl_tsum : (∑' h : H, if h ∈ F_excl then M.prior h else 0) =
        ∑ h ∈ F_excl, M.prior h := by
      rw [tsum_eq_sum (s := F_excl) (fun h hh => by simp only [hh, ↓reduceIte])]
      refine Finset.sum_congr rfl fun h hh => by simp only [hh, ↓reduceIte]
    rw [hexcl_tsum] at hsum_le
    linarith [M.prior_sum_le_one]
  have hcond_eq : unitChartConditionedPrior M.prior dimOf d_target U_Z =
      fun h => (if dimOf h = d_target then M.prior h else 0) / U_Z := by
    funext h
    unfold unitChartConditionedPrior
    split_ifs <;> simp
  have hcond_summ : Summable (unitChartConditionedPrior M.prior dimOf d_target U_Z) := by
    rw [hcond_eq]
    exact hdim_summ.div_const U_Z
  have hkraft_dim : (∑' h : H, unitChartConditionedPrior M.prior dimOf d_target U_Z h) ≤ 1 := by
    have hpt : ∀ h, unitChartConditionedPrior M.prior dimOf d_target U_Z h =
        (if dimOf h = d_target then M.prior h else 0) / U_Z := fun h => congrFun hcond_eq h
    simp_rw [hpt, tsum_div_const]
    exact (div_le_one hUZ_pos).mpr hZdim_le
  let M_cond : TwoPartCode H F :=
    { map := M.map
      prior := unitChartConditionedPrior M.prior dimOf d_target U_Z
      prior_nonneg := fun h => by
        unfold unitChartConditionedPrior
        split_ifs
        · exact div_nonneg (M.prior_nonneg h) hUZ_pos.le
        · exact le_rfl
      prior_summable := hcond_summ
      prior_sum_le_one := hkraft_dim }
  let M_restr : TwoPartCode H F :=
    { map := M.map
      prior := fun h => if dimOf h = d_target then M.prior h else 0
      prior_nonneg := fun h => by split_ifs <;> [exact M.prior_nonneg h; exact le_rfl]
      prior_summable := hdim_summ
      prior_sum_le_one := le_trans hZdim_le hUZ_lt1.le }
  obtain ⟨h₀, f₀, hd₀, hm₀, hα₀⟩ := h_good
  have hnonvac : ∃ h f, 0 < M_cond.prior h ∧ M_cond.map h = some f := by
    refine ⟨h₀, f₀, ?_, hm₀⟩
    show 0 < unitChartConditionedPrior M.prior dimOf d_target U_Z h₀
    unfold unitChartConditionedPrior
    simp only [hd₀, ↓reduceIte]
    exact div_pos hα₀ hUZ_pos
  refine ⟨hUZ_lt1, hinv_gt1, hbits_pos,
    ⟨M_cond, M_restr, hnonvac, fun _ => rfl, fun _ => rfl, ?_⟩, ?_⟩
  · intro L₀ lik hlik_nn _
    have hZ_scale : bayesMarginalProb M_cond lik = U_Z⁻¹ * bayesMarginalProb M_restr lik := by
      unfold bayesMarginalProb bayesTerm
      have hterm : ∀ h : H,
          (match M_cond.map h with
            | none => 0
            | some f => M_cond.prior h * lik f) =
          U_Z⁻¹ * (match M_restr.map h with
            | none => 0
            | some f => M_restr.prior h * lik f) := by
        intro h
        change (match M.map h with
          | none => 0
          | some f => unitChartConditionedPrior M.prior dimOf d_target U_Z h * lik f) =
          U_Z⁻¹ * (match M.map h with
            | none => 0
            | some f => (if dimOf h = d_target then M.prior h else 0) * lik f)
        cases M.map h with
        | none => simp
        | some f =>
          unfold unitChartConditionedPrior
          split_ifs
          · ring
          · simp
      exact (tsum_congr hterm).trans tsum_mul_left
    refine ⟨hZ_scale, ?_⟩
    unfold bayesRedundancyE
    by_cases hZr : 0 < bayesMarginalProb M_restr lik
    · have hZc : 0 < bayesMarginalProb M_cond lik := by
        rw [hZ_scale]
        exact mul_pos (inv_pos.mpr hUZ_pos) hZr
      simp only [hZc, hZr, ↓reduceIte]
      unfold bayesCodeLength
      rw [hZ_scale, Real.logb_mul (inv_pos.mpr hUZ_pos).ne' hZr.ne']
      have hexp : L₀ - -(Real.logb 2 U_Z⁻¹ + Real.logb 2 (bayesMarginalProb M_restr lik)) =
          Real.logb 2 U_Z⁻¹ + (L₀ - -Real.logb 2 (bayesMarginalProb M_restr lik)) := by ring
      rw [hexp, Real.rpow_add (by norm_num : (0 : ℝ) < 2),
        Real.rpow_logb (by norm_num) (by norm_num) (inv_pos.mpr hUZ_pos)]
    · have hZr0 : bayesMarginalProb M_restr lik = 0 :=
        le_antisymm (not_lt.mp hZr) (bayesMarginalProb_nonneg M_restr lik hlik_nn)
      have hZc0 : ¬ (0 < bayesMarginalProb M_cond lik) := by
        rw [hZ_scale, hZr0, mul_zero]
        exact lt_irrefl 0
      simp only [hZc0, hZr, ↓reduceIte, mul_zero]
  · intro h hd hαh
    have hval : unitChartConditionedPrior M.prior dimOf d_target U_Z h = M.prior h / U_Z := by
      unfold unitChartConditionedPrior
      simp only [hd, ↓reduceIte]
    rw [hval, Real.logb_div hαh.ne' hUZ_pos.ne']
    ring

assert_no_sorry dyadic_dominated_block_linked
assert_no_sorry savi_mdl_block_domination_cic0_certificate
assert_no_sorry savi_mdl_ville_domination_certificate
assert_no_sorry bayesRedundancyE_eq_ratio
assert_no_sorry bayesian_redundancy_e_expectation_le_one
assert_no_sorry hyperBayes_redundancy_e_expectation_le_one
assert_no_sorry twoPart_redundancy_dominated_by_bayes
assert_no_sorry elbo_redundancy_dominated_by_bayes
assert_no_sorry adaptiveElbo_redundancy_dominated_by_hyperBayes
assert_no_sorry upper_bound_elbo_redundancy_dominated_by_bayes
assert_no_sorry dominated_evalue_markov_typeI_control
assert_no_sorry jensen_eq10_breaks_savi_supermartingale
assert_no_sorry dimensional_prior_conditioning_wealth_boost

assert_zero_axioms dyadic_dominated_block_linked
assert_zero_axioms savi_mdl_block_domination_cic0_certificate

assert_pure_kernel savi_mdl_ville_domination_certificate
assert_pure_kernel bayesRedundancyE_eq_ratio
assert_pure_kernel bayesian_redundancy_e_expectation_le_one
assert_pure_kernel hyperBayes_redundancy_e_expectation_le_one
assert_pure_kernel twoPart_redundancy_dominated_by_bayes
assert_pure_kernel elbo_redundancy_dominated_by_bayes
assert_pure_kernel adaptiveElbo_redundancy_dominated_by_hyperBayes
assert_pure_kernel upper_bound_elbo_redundancy_dominated_by_bayes
assert_pure_kernel dominated_evalue_markov_typeI_control
assert_pure_kernel jensen_eq10_breaks_savi_supermartingale
assert_pure_kernel dimensional_prior_conditioning_wealth_boost

end PhysProof.Validation.RawData.SaviMdlEProcess
