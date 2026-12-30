import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import PhysProof.Physics.CondensedMatter.TightBinding
import PhysProof.Foundations.Metatheory.StatementCoupling
import PhysProof.Util.AssertPureKernel

/-! Gapped Free-Fermion Area Law for Tr h(P_A) — Bilateral cut bounds, uniform Combes-Thomas decay, and model-dependent Tr h(P_A) <= C*|dA| (no universal 1/4; Tr h(P_A) functional only; fails without gap). -/

noncomputable section

open scoped BigOperators Matrix ComplexConjugate

namespace PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw

section BinaryLogFunctional

def binaryLogFun (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

theorem binaryLogFun_symm (x : ℝ) : binaryLogFun (1 - x) = binaryLogFun x := by
  unfold binaryLogFun
  rw [sub_sub_cancel, add_comm]

theorem binaryLogFun_zero : binaryLogFun 0 = 0 := by
  simp [binaryLogFun]

theorem binaryLogFun_one : binaryLogFun 1 = 0 := by
  simp [binaryLogFun]

theorem binaryLogFun_half : binaryLogFun (1 / 2) = Real.log 2 := by
  unfold binaryLogFun Real.negMulLog
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, one_div, Real.log_inv]
  ring

theorem binaryLogFun_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ binaryLogFun x := by
  unfold binaryLogFun
  exact add_nonneg (Real.negMulLog_nonneg hx0 hx1)
    (Real.negMulLog_nonneg (by linarith) (by linarith))

private lemma nonneg_on_Icc_of_deriv2_mono {F F' F'' : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hcont : ContinuousOn F (Set.Icc 0 c))
    (hF0 : F 0 = 0) (hFc : F c = 0)
    (hderiv1 : ∀ x ∈ Set.Ioc 0 c, HasDerivAt F (F' x) x)
    (hderiv2 : ∀ x ∈ Set.Ioc 0 c, HasDerivAt F' (F'' x) x)
    (hF'c : F' c = 0) (hF''c : 0 < F'' c)
    (hmono : MonotoneOn F'' (Set.Ioc 0 c)) :
    ∀ x ∈ Set.Icc 0 c, 0 ≤ F x := by
  by_contra hnot
  push_neg at hnot
  obtain ⟨x₀, hx₀_mem, hx₀_neg⟩ := hnot
  obtain ⟨a, ha_mem, ha_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hc.le⟩ hcont
  have hFa_neg : F a < 0 := lt_of_le_of_lt (ha_min hx₀_mem) hx₀_neg
  have ha_pos : 0 < a := lt_of_le_of_ne ha_mem.1 (fun h => by rw [← h, hF0] at hFa_neg; linarith)
  have ha_lt : a < c := lt_of_le_of_ne ha_mem.2 (fun h => by rw [h, hFc] at hFa_neg; linarith)
  have hF'a : F' a = 0 :=
    (ha_min.isLocalMin (Icc_mem_nhds ha_pos ha_lt)).hasDerivAt_eq_zero
      (hderiv1 a ⟨ha_pos, ha_lt.le⟩)
  have hcont_0a : ContinuousOn F (Set.Icc 0 a) :=
    hcont.mono (Set.Icc_subset_Icc_right ha_lt.le)
  have hdiff_0a : ∀ x ∈ Set.Ioo 0 a, HasDerivAt F (F' x) x := fun x hx =>
    hderiv1 x ⟨hx.1, hx.2.le.trans ha_lt.le⟩
  obtain ⟨b₁, hb₁, hb₁_eq⟩ := exists_hasDerivAt_eq_slope F F' ha_pos hcont_0a hdiff_0a
  have hF'b₁ : F' b₁ < 0 := by
    rw [hb₁_eq, hF0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hFa_neg ha_pos
  have hcont_ac : ContinuousOn F (Set.Icc a c) :=
    hcont.mono (Set.Icc_subset_Icc_left ha_pos.le)
  have hdiff_ac : ∀ x ∈ Set.Ioo a c, HasDerivAt F (F' x) x := fun x hx =>
    hderiv1 x ⟨ha_pos.trans hx.1, hx.2.le⟩
  obtain ⟨b₂, hb₂, hb₂_eq⟩ := exists_hasDerivAt_eq_slope F F' ha_lt hcont_ac hdiff_ac
  have hF'b₂ : 0 < F' b₂ := by
    rw [hb₂_eq, hFc, zero_sub]
    exact div_pos (neg_pos.mpr hFa_neg) (sub_pos.mpr ha_lt)
  have hslope := (hasDerivAt_iff_tendsto_slope.mp (hderiv2 c ⟨hc, le_rfl⟩)).eventually
    (Ioi_mem_nhds hF''c)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hslope
  obtain ⟨δ, hδ_pos, hδ⟩ := hslope
  set t : ℝ := max ((b₂ + c) / 2) (c - δ / 2)
  have hb₂_lt_t : b₂ < t := lt_of_lt_of_le (by linarith [hb₂.2]) (le_max_left _ _)
  have ht_lt_c : t < c := max_lt (by linarith [hb₂.2]) (by linarith)
  have ht_dist : dist t c < δ := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht_lt_c)]
    have : c - δ / 2 ≤ t := le_max_right _ _
    linarith
  have ht_slope : 0 < slope F' c t :=
    hδ ht_dist (Set.mem_compl_singleton_iff.mpr (ne_of_lt ht_lt_c))
  have hF't : F' t < 0 := by
    rw [slope_def_field, hF'c, sub_zero] at ht_slope
    have hneg : t - c < 0 := sub_neg.mpr ht_lt_c
    by_contra hge
    push_neg at hge
    have : F' t / (t - c) ≤ 0 := div_nonpos_of_nonneg_of_nonpos hge hneg.le
    linarith
  have hF'_cont : ContinuousOn F' (Set.Ioc 0 c) := fun x hx =>
    (hderiv2 x hx).continuousAt.continuousWithinAt
  have hb₁_lt_b₂ : b₁ < b₂ := hb₁.2.trans hb₂.1
  have hsub1 : Set.Icc b₁ b₂ ⊆ Set.Ioc 0 c := fun x hx =>
    ⟨hb₁.1.trans_le hx.1, hx.2.trans hb₂.2.le⟩
  obtain ⟨ξ₁, hξ₁, hξ₁_eq⟩ := exists_hasDerivAt_eq_slope F' F'' hb₁_lt_b₂
    (hF'_cont.mono hsub1) (fun x hx => hderiv2 x (hsub1 ⟨hx.1.le, hx.2.le⟩))
  have hF''ξ₁ : 0 < F'' ξ₁ := by
    rw [hξ₁_eq]
    exact div_pos (by linarith) (sub_pos.mpr hb₁_lt_b₂)
  have hsub2 : Set.Icc b₂ t ⊆ Set.Ioc 0 c := fun x hx =>
    ⟨(ha_pos.trans hb₂.1).trans_le hx.1, hx.2.trans ht_lt_c.le⟩
  obtain ⟨ξ₂, hξ₂, hξ₂_eq⟩ := exists_hasDerivAt_eq_slope F' F'' hb₂_lt_t
    (hF'_cont.mono hsub2) (fun x hx => hderiv2 x (hsub2 ⟨hx.1.le, hx.2.le⟩))
  have hF''ξ₂ : F'' ξ₂ < 0 := by
    rw [hξ₂_eq]
    exact div_neg_of_neg_of_pos (by linarith) (sub_pos.mpr hb₂_lt_t)
  have hle : F'' ξ₁ ≤ F'' ξ₂ :=
    hmono (hsub1 ⟨hξ₁.1.le, hξ₁.2.le⟩) (hsub2 ⟨hξ₂.1.le, hξ₂.2.le⟩) (hξ₁.2.trans hξ₂.1).le
  linarith

private lemma hasDerivAt_binaryLogFun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt binaryLogFun (Real.log (1 - x) - Real.log x) x := by
  have h1 : HasDerivAt (fun t : ℝ => Real.negMulLog t) (-(Real.log x + 1)) x := by
    have hd := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')).neg
    simp only [id_eq] at hd
    have heq : -(1 * Real.log x + x * x⁻¹) = -(Real.log x + 1) := by
      rw [one_mul, mul_inv_cancel₀ hx0.ne']
    rw [heq] at hd
    exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [Real.negMulLog, Pi.neg_apply, Pi.mul_apply, id_eq]; ring)
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have h2 : HasDerivAt (fun t : ℝ => Real.negMulLog (1 - t)) (Real.log (1 - x) + 1) x := by
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub (1 : ℝ)
    have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - x)⁻¹ * (-1)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_log h1x.ne') hsub
    have hneg := (hsub.mul hlog).neg
    have hval : -((-1) * Real.log (1 - x) + (1 - x) * ((1 - x)⁻¹ * (-1))) =
        Real.log (1 - x) + 1 := by
      field_simp [h1x.ne']; ring
    rw [hval] at hneg
    exact hneg.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [Real.negMulLog, Pi.neg_apply, Pi.mul_apply]; ring)
  have hadd := h1.add h2
  have hval : -(Real.log x + 1) + (Real.log (1 - x) + 1) = Real.log (1 - x) - Real.log x := by ring
  rw [hval] at hadd
  exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    simp only [binaryLogFun, Pi.add_apply])

theorem four_mul_log_two_mul_le_binaryLogFun {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    4 * Real.log 2 * (x * (1 - x)) ≤ binaryLogFun x := by
  suffices hhalf : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      0 ≤ binaryLogFun y - 4 * Real.log 2 * (y * (1 - y)) by
    by_cases hle : x ≤ 1 / 2
    · linarith [hhalf x ⟨hx0, hle⟩]
    · have h1 : 1 - x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hres := hhalf (1 - x) h1
      rw [binaryLogFun_symm] at hres
      have hmul : (1 - x) * (1 - (1 - x)) = x * (1 - x) := by ring
      rw [hmul] at hres
      linarith
  let F : ℝ → ℝ := fun y => binaryLogFun y - 4 * Real.log 2 * (y * (1 - y))
  let F' : ℝ → ℝ := fun y => Real.log (1 - y) - Real.log y - 4 * Real.log 2 * (1 - 2 * y)
  let F'' : ℝ → ℝ := fun y => 8 * Real.log 2 - 1 / (y * (1 - y))
  refine nonneg_on_Icc_of_deriv2_mono (F := F) (F' := F') (F'' := F'') (by norm_num : (0 : ℝ) < 1 / 2)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have hcont_bin : Continuous binaryLogFun :=
      Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
    exact (hcont_bin.sub (continuous_const.mul (continuous_id.mul (continuous_const.sub continuous_id)))).continuousOn
  · simp [F, binaryLogFun_zero]
  · simp only [F, binaryLogFun_half]; ring
  · intro y hy
    have hy1 : y < 1 := lt_of_le_of_lt hy.2 (by norm_num)
    have hbin := hasDerivAt_binaryLogFun hy.1 hy1
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id y).const_sub (1 : ℝ)
    have hq0 := (hasDerivAt_id y).mul hsub
    simp only [id_eq] at hq0
    have hq1 : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 - 2 * y) y := by
      have hv : (1 : ℝ) * (1 - y) + y * (-1) = 1 - 2 * y := by ring
      rw [hv] at hq0
      exact hq0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [Pi.mul_apply, id_eq])
    exact (hbin.sub (hq1.const_mul (4 * Real.log 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by simp only [F, Pi.sub_apply])
  · intro y hy
    have hy1 : 0 < 1 - y := by linarith [hy.2]
    have hsub : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id y).const_sub (1 : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) ((1 - y)⁻¹ * (-1)) y :=
      HasDerivAt.comp y (Real.hasDerivAt_log hy1.ne') hsub
    have h2 : HasDerivAt Real.log y⁻¹ y := Real.hasDerivAt_log hy.1.ne'
    have hlin : HasDerivAt (fun t : ℝ => 1 - 2 * t) (-2) y := by
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 y := by
        simpa using (hasDerivAt_id y).const_mul (2 : ℝ)
      exact h2t.const_sub (1 : ℝ)
    have h3 : HasDerivAt (fun t : ℝ => 4 * Real.log 2 * (1 - 2 * t)) (4 * Real.log 2 * (-2)) y :=
      hlin.const_mul (4 * Real.log 2)
    have htot := (h1.sub h2).sub h3
    have hval : (1 - y)⁻¹ * (-1) - y⁻¹ - 4 * Real.log 2 * (-2) = F'' y := by
      simp only [F'']; field_simp [hy.1.ne', hy1.ne']; ring
    rw [hval] at htot
    exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
      simp only [F', Pi.sub_apply])
  · change Real.log (1 - (1 / 2 : ℝ)) - Real.log (1 / 2) - 4 * Real.log 2 * (1 - 2 * (1 / 2)) = 0
    have hsub : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [hsub]; ring
  · have hexp_neg : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
      have := Real.add_one_lt_exp (by norm_num : (-1 / 2 : ℝ) ≠ 0)
      linarith
    have hexp_half : Real.exp (1 / 2) < 2 := by
      have hprod : Real.exp (1 / 2) * Real.exp (-1 / 2) = 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos (1 / 2 : ℝ)]
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
      rw [← Real.log_exp (1 / 2 : ℝ)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_half
    change 0 < 8 * Real.log 2 - 1 / ((1 / 2 : ℝ) * (1 - 1 / 2))
    linarith
  · intro a ha b hb hab
    simp only [F'']
    have ha1 : 0 < 1 - a := by linarith [ha.2]
    have hprod_pos : 0 < a * (1 - a) := mul_pos ha.1 ha1
    have hprod_le : a * (1 - a) ≤ b * (1 - b) := by
      nlinarith [ha.2, hb.2]
    have hinv : 1 / (b * (1 - b)) ≤ 1 / (a * (1 - a)) :=
      one_div_le_one_div_of_le hprod_pos hprod_le
    linarith

theorem binaryLogFun_le_two_mul_log_two_mul_sqrt {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binaryLogFun x ≤ 2 * Real.log 2 * Real.sqrt (x * (1 - x)) := by
  suffices hhalf : ∀ y ∈ Set.Icc (0 : ℝ) (1 / 2),
      binaryLogFun y ≤ 2 * Real.log 2 * Real.sqrt (y * (1 - y)) by
    by_cases hle : x ≤ 1 / 2
    · exact hhalf x ⟨hx0, hle⟩
    · have h1 : 1 - x ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by linarith, by linarith⟩
      have hres := hhalf (1 - x) h1
      rw [binaryLogFun_symm] at hres
      have hmul : (1 - x) * (1 - (1 - x)) = x * (1 - x) := by ring
      rwa [hmul] at hres
  have hG_nonneg : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      0 ≤ 2 * Real.log 2 * u - (1 + u ^ 2) * Real.log (1 + u ^ 2) - 2 * u * Real.negMulLog u := by
    let G : ℝ → ℝ := fun u =>
      2 * Real.log 2 * u - (1 + u ^ 2) * Real.log (1 + u ^ 2) - 2 * u * Real.negMulLog u
    let G' : ℝ → ℝ := fun u =>
      2 * Real.log 2 - 2 * u * Real.log (1 + u ^ 2) + 4 * u * Real.log u
    let G'' : ℝ → ℝ := fun u =>
      -2 * Real.log (1 + u ^ 2) + 4 * Real.log u + 4 / (1 + u ^ 2)
    have hpoly_deriv : ∀ u : ℝ, HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * u) u := fun u => by
      have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact hp.const_add (1 : ℝ)
    refine nonneg_on_Icc_of_deriv2_mono (F := G) (F' := G') (F'' := G'') zero_lt_one
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · have h1 : Continuous (fun u : ℝ => 1 + u ^ 2) := continuous_const.add (continuous_pow 2)
      have hlog : Continuous (fun u : ℝ => Real.log (1 + u ^ 2)) :=
        Continuous.log h1 fun u => by positivity
      exact (((continuous_const.mul continuous_id).sub (h1.mul hlog)).sub
        ((continuous_const.mul continuous_id).mul Real.continuous_negMulLog)).continuousOn
    · simp [G]
    · simp only [G, Real.negMulLog_one]; norm_num
    · intro u hu
      have h1u : 0 < 1 + u ^ 2 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ => 2 * Real.log 2 * t) (2 * Real.log 2) u := by
        simpa using (hasDerivAt_id u).const_mul (2 * Real.log 2)
      have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) ((1 + u ^ 2)⁻¹ * (2 * u)) u :=
        HasDerivAt.comp u (Real.hasDerivAt_log h1u.ne') (hpoly_deriv u)
      have hd2 : HasDerivAt (fun t : ℝ => (1 + t ^ 2) * Real.log (1 + t ^ 2))
          (2 * u * Real.log (1 + u ^ 2) + 2 * u) u := by
        have h := (hpoly_deriv u).mul hlog1
        have hv : 2 * u * Real.log (1 + u ^ 2) + (1 + u ^ 2) * ((1 + u ^ 2)⁻¹ * (2 * u)) =
            2 * u * Real.log (1 + u ^ 2) + 2 * u := by
          field_simp [h1u.ne']
        rw [hv] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          simp only [Pi.mul_apply])
      have hd3 : HasDerivAt (fun t : ℝ => 2 * t * Real.negMulLog t)
          (-4 * u * Real.log u - 2 * u) u := by
        have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * u) u := by
          simpa using hasDerivAt_pow 2 u
        have hsq : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * u) u := by
          have h := hp.const_mul (2 : ℝ)
          have hv : (2 : ℝ) * (2 * u) = 4 * u := by ring
          rwa [hv] at h
        have h := (hsq.mul (Real.hasDerivAt_log hu.1.ne')).neg
        have hv : -(4 * u * Real.log u + 2 * u ^ 2 * u⁻¹) = -4 * u * Real.log u - 2 * u := by
          field_simp [hu.1.ne']; ring
        rw [hv] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          simp only [Real.negMulLog, Pi.neg_apply, Pi.mul_apply]; ring)
      have htot := (hd1.sub hd2).sub hd3
      have hv : 2 * Real.log 2 - (2 * u * Real.log (1 + u ^ 2) + 2 * u) -
          (-4 * u * Real.log u - 2 * u) = G' u := by
        simp only [G']; ring
      rw [hv] at htot
      exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [G, Pi.sub_apply])
    · intro u hu
      have h1u : 0 < 1 + u ^ 2 := by positivity
      have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) ((1 + u ^ 2)⁻¹ * (2 * u)) u :=
        HasDerivAt.comp u (Real.hasDerivAt_log h1u.ne') (hpoly_deriv u)
      have h2t : HasDerivAt (fun t : ℝ => 2 * t) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      have hd1 : HasDerivAt (fun t : ℝ => 2 * t * Real.log (1 + t ^ 2))
          (2 * Real.log (1 + u ^ 2) + 4 * u ^ 2 / (1 + u ^ 2)) u := by
        have h := h2t.mul hlog1
        have hv : 2 * Real.log (1 + u ^ 2) + 2 * u * ((1 + u ^ 2)⁻¹ * (2 * u)) =
            2 * Real.log (1 + u ^ 2) + 4 * u ^ 2 / (1 + u ^ 2) := by
          field_simp [h1u.ne']; ring
        rw [hv] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          simp only [Pi.mul_apply])
      have h4t : HasDerivAt (fun t : ℝ => 4 * t) 4 u := by
        simpa using (hasDerivAt_id u).const_mul (4 : ℝ)
      have hd2 : HasDerivAt (fun t : ℝ => 4 * t * Real.log t) (4 * Real.log u + 4) u := by
        have h := h4t.mul (Real.hasDerivAt_log hu.1.ne')
        have hv : 4 * Real.log u + 4 * u * u⁻¹ = 4 * Real.log u + 4 := by
          field_simp [hu.1.ne']
        rw [hv] at h
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
          simp only [Pi.mul_apply])
      have htot := (hd1.const_sub (2 * Real.log 2)).add hd2
      have hv : -(2 * Real.log (1 + u ^ 2) + 4 * u ^ 2 / (1 + u ^ 2)) +
          (4 * Real.log u + 4) = G'' u := by
        simp only [G'']; field_simp [h1u.ne']; ring
      rw [hv] at htot
      exact htot.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
        simp only [G', Pi.add_apply])
    · change 2 * Real.log 2 - 2 * (1 : ℝ) * Real.log (1 + 1 ^ 2) + 4 * 1 * Real.log 1 = 0
      norm_num
    · have hexp : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
        linarith
      have hlog2 : Real.log 2 < 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_lt_log (by norm_num) hexp
      change 0 < -2 * Real.log (1 + (1 : ℝ) ^ 2) + 4 * Real.log 1 + 4 / (1 + 1 ^ 2)
      norm_num
      linarith
    · refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
      · have h1 : ContinuousOn (fun u : ℝ => 1 + u ^ 2) (Set.Ioc 0 1) :=
          (continuous_const.add (continuous_pow 2)).continuousOn
        have hlog1 : ContinuousOn (fun u : ℝ => Real.log (1 + u ^ 2)) (Set.Ioc 0 1) :=
          h1.log fun u _ => (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
        have hlog2 : ContinuousOn Real.log (Set.Ioc 0 1) :=
          continuousOn_id.log fun u hu => hu.1.ne'
        have hdiv : ContinuousOn (fun u : ℝ => 4 / (1 + u ^ 2)) (Set.Ioc 0 1) :=
          continuousOn_const.div h1 fun u _ => (by positivity : (1 + u ^ 2 : ℝ) ≠ 0)
        exact ((continuousOn_const.mul hlog1).add (continuousOn_const.mul hlog2)).add hdiv
      · intro u hu
        have hu_pos : 0 < u := (interior_subset hu).1
        have h1u : 0 < 1 + u ^ 2 := by positivity
        have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) ((1 + u ^ 2)⁻¹ * (2 * u)) u :=
          HasDerivAt.comp u (Real.hasDerivAt_log h1u.ne') (hpoly_deriv u)
        have hd1 := hlog1.const_mul (-2 : ℝ)
        have hd2 := (Real.hasDerivAt_log hu_pos.ne').const_mul (4 : ℝ)
        have hd3 := (hasDerivAt_const u (4 : ℝ)).div (hpoly_deriv u) h1u.ne'
        have htot : HasDerivAt G'' ((-2 : ℝ) * ((1 + u ^ 2)⁻¹ * (2 * u)) + 4 * u⁻¹ +
            (0 * (1 + u ^ 2) - 4 * (2 * u)) / (1 + u ^ 2) ^ 2) u :=
          ((hd1.add hd2).add hd3).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => by simp only [G'', Pi.add_apply, Pi.div_apply])
        exact htot.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ioc] at hu
        have hu_pos : 0 < u := hu.1
        have h1u : 0 < 1 + u ^ 2 := by positivity
        have hlog1 : HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) ((1 + u ^ 2)⁻¹ * (2 * u)) u :=
          HasDerivAt.comp u (Real.hasDerivAt_log h1u.ne') (hpoly_deriv u)
        have hd1 := hlog1.const_mul (-2 : ℝ)
        have hd2 := (Real.hasDerivAt_log hu_pos.ne').const_mul (4 : ℝ)
        have hd3 := (hasDerivAt_const u (4 : ℝ)).div (hpoly_deriv u) h1u.ne'
        have htot : HasDerivAt G'' ((-2 : ℝ) * ((1 + u ^ 2)⁻¹ * (2 * u)) + 4 * u⁻¹ +
            (0 * (1 + u ^ 2) - 4 * (2 * u)) / (1 + u ^ 2) ^ 2) u :=
          ((hd1.add hd2).add hd3).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun t => by simp only [G'', Pi.add_apply, Pi.div_apply])
        have hv : (-2 : ℝ) * ((1 + u ^ 2)⁻¹ * (2 * u)) + 4 * u⁻¹ +
            (0 * (1 + u ^ 2) - 4 * (2 * u)) / (1 + u ^ 2) ^ 2 =
            4 * (1 - u ^ 2) / (u * (1 + u ^ 2) ^ 2) := by
          field_simp [hu_pos.ne', h1u.ne']; ring
        rw [hv] at htot
        rw [htot.deriv]
        have hnum : 0 ≤ 4 * (1 - u ^ 2) := by nlinarith [hu.1, hu.2]
        exact div_nonneg hnum (by positivity)
  intro y hy
  by_cases hy0 : y = 0
  · subst hy0; simp [binaryLogFun_zero]
  · have hy_pos : 0 < y := lt_of_le_of_ne hy.1 (Ne.symm hy0)
    have h1y_pos : 0 < 1 - y := by linarith [hy.2]
    set u : ℝ := Real.sqrt (y / (1 - y))
    have hu_pos : 0 < u := Real.sqrt_pos.mpr (div_pos hy_pos h1y_pos)
    have hu_sq : u ^ 2 = y / (1 - y) := Real.sq_sqrt (div_nonneg hy.1 h1y_pos.le)
    have hu_le1 : u ≤ 1 := by
      have : y / (1 - y) ≤ 1 := (div_le_one h1y_pos).mpr (by linarith [hy.2])
      exact Real.sqrt_le_one.mpr this
    have h1u_eq : 1 + u ^ 2 = 1 / (1 - y) := by
      rw [hu_sq]; field_simp [h1y_pos.ne']; ring
    have h1u_pos : 0 < 1 + u ^ 2 := by positivity
    have hy_eq : y = u ^ 2 / (1 + u ^ 2) := by
      rw [h1u_eq, hu_sq]; field_simp [h1y_pos.ne']
    have h1y_eq : 1 - y = 1 / (1 + u ^ 2) := by
      rw [h1u_eq]; field_simp [h1y_pos.ne']
    have hsqrt_eq : Real.sqrt (y * (1 - y)) = u / (1 + u ^ 2) := by
      rw [h1y_eq, hy_eq]
      have harg : u ^ 2 / (1 + u ^ 2) * (1 / (1 + u ^ 2)) = (u / (1 + u ^ 2)) ^ 2 := by ring
      rw [harg, Real.sqrt_sq (div_nonneg hu_pos.le h1u_pos.le)]
    have hbin_eq : (1 + u ^ 2) * binaryLogFun y =
        (1 + u ^ 2) * Real.log (1 + u ^ 2) + 2 * u * Real.negMulLog u := by
      unfold binaryLogFun Real.negMulLog
      rw [h1y_eq, hy_eq, Real.log_div (pow_ne_zero 2 hu_pos.ne') h1u_pos.ne',
        Real.log_pow, Real.log_div one_ne_zero h1u_pos.ne', Real.log_one]
      push_cast
      field_simp [h1u_pos.ne']
      ring
    have hG := hG_nonneg u ⟨hu_pos.le, hu_le1⟩
    rw [hsqrt_eq]
    have hmul : (1 + u ^ 2) * binaryLogFun y ≤ (1 + u ^ 2) * (2 * Real.log 2 * (u / (1 + u ^ 2))) := by
      rw [hbin_eq]
      have hrhs : (1 + u ^ 2) * (2 * Real.log 2 * (u / (1 + u ^ 2))) = 2 * Real.log 2 * u := by
        field_simp [h1u_pos.ne']
      rw [hrhs]
      linarith
    exact le_of_mul_le_mul_left hmul h1u_pos

def IsOrthogonalProj {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

def principalBlock {V : Type*} (P : Matrix V V ℂ) (A : Finset V) :
    Matrix A A ℂ :=
  P.submatrix Subtype.val Subtype.val

theorem principalBlock_isHermitian {V : Type*} {P : Matrix V V ℂ}
    (hP : P.IsHermitian) (A : Finset V) :
    (principalBlock P A).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, principalBlock, Matrix.submatrix_apply]
  exact congrFun₂ hP i.val j.val

def fermiTraceFunctional {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (A : Finset V) : ℝ :=
  (Matrix.trace (cfc binaryLogFun (principalBlock P A))).re

theorem fermiTraceFunctional_eq_sum_eigenvalues
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : P.IsHermitian) (A : Finset V) :
    fermiTraceFunctional P A =
      ∑ i : A, binaryLogFun ((principalBlock_isHermitian hP A).eigenvalues i) := by
  unfold fermiTraceFunctional
  rw [(principalBlock_isHermitian hP A).trace_cfc binaryLogFun, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _

private def cutBlock {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (A : Finset V) : Matrix A (Aᶜ : Finset V) ℂ :=
  P.submatrix Subtype.val Subtype.val

private lemma principalBlock_sub_sq_eq_cutBlock_mul_conjTranspose
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    principalBlock P A - principalBlock P A * principalBlock P A =
      cutBlock P A * (cutBlock P A)ᴴ := by
  ext x x'
  simp only [Matrix.sub_apply, principalBlock, cutBlock, Matrix.mul_apply,
    Matrix.submatrix_apply, Matrix.conjTranspose_apply]
  have hsq : P x.val x'.val = ∑ z : V, P x.val z * P z x'.val := by
    have := congrFun₂ hP.2 x.val x'.val
    simpa [Matrix.mul_apply] using this.symm
  rw [hsq, ← Finset.sum_add_sum_compl A (fun z => P x.val z * P z x'.val)]
  have hA_sum : ∑ z ∈ A, P x.val z * P z x'.val =
      ∑ z : A, P x.val z.val * P z.val x'.val :=
    (Finset.sum_coe_sort A (fun z => P x.val z * P z x'.val)).symm
  have hAc_sum : ∑ y ∈ Aᶜ, P x.val y * P y x'.val =
      ∑ y : (Aᶜ : Finset V), P x.val y.val * star (P x'.val y.val) := by
    rw [← Finset.sum_coe_sort (Aᶜ) (fun y => P x.val y * P y x'.val)]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hconj : P y.val x'.val = star (P x'.val y.val) := by
      have := congrFun₂ hP.1 y.val x'.val
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [hconj]
  rw [hA_sum, hAc_sum]
  ring

private lemma ofLp_toEuclideanLin {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x : EuclideanSpace ℂ κ) :
    (Matrix.toEuclideanLin M x).ofLp = M *ᵥ x.ofLp := rfl

private lemma inner_toEuclideanLin_conjTranspose {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (M : Matrix ι κ ℂ) (x : EuclideanSpace ℂ ι) (y : EuclideanSpace ℂ κ) :
    inner ℂ (Matrix.toEuclideanLin Mᴴ x) y = inner ℂ x (Matrix.toEuclideanLin M y) := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct,
    Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply, star_sum, star_mul',
    star_star, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma principalBlock_eigenvector_cut_norm_sq
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) (i : A) :
    let hPA := principalBlock_isHermitian hP.1 A
    let u := hPA.eigenvectorBasis i
    ‖Matrix.toEuclideanLin (cutBlock P A)ᴴ u‖ ^ 2 =
      hPA.eigenvalues i * (1 - hPA.eigenvalues i) := by
  intro hPA u
  set B := cutBlock P A
  set PA := principalBlock P A
  have hu_eig : PA *ᵥ u.ofLp = (hPA.eigenvalues i : ℂ) • u.ofLp := by
    simpa [u, Complex.real_smul] using hPA.mulVec_eigenvectorBasis i
  have hnorm_u : ‖u‖ = 1 := hPA.eigenvectorBasis.norm_eq_one i
  have hinner_u : inner ℂ u u = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm_u]; norm_num
  have hlhs : inner ℂ (Matrix.toEuclideanLin Bᴴ u) (Matrix.toEuclideanLin Bᴴ u) =
      inner ℂ u (Matrix.toEuclideanLin (B * Bᴴ) u) := by
    rw [inner_toEuclideanLin_conjTranspose B u (Matrix.toEuclideanLin Bᴴ u)]
    congr 1
    apply WithLp.ofLp_injective 2
    simp only [ofLp_toEuclideanLin, Matrix.mulVec_mulVec]
  have hPA_sub : (PA - PA * PA) *ᵥ u.ofLp =
      ((hPA.eigenvalues i * (1 - hPA.eigenvalues i) : ℝ) : ℂ) • u.ofLp := by
    rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hu_eig, Matrix.mulVec_smul, hu_eig,
      smul_smul, ← sub_smul]
    congr 1
    push_cast
    ring
  have hinner_eq : inner ℂ u (Matrix.toEuclideanLin (B * Bᴴ) u) =
      ((hPA.eigenvalues i * (1 - hPA.eigenvalues i) : ℝ) : ℂ) := by
    rw [← principalBlock_sub_sq_eq_cutBlock_mul_conjTranspose P hP A]
    have hto : Matrix.toEuclideanLin (PA - PA * PA) u =
        ((hPA.eigenvalues i * (1 - hPA.eigenvalues i) : ℝ) : ℂ) • u := by
      apply WithLp.ofLp_injective 2
      simpa only [ofLp_toEuclideanLin, WithLp.ofLp_smul] using hPA_sub
    rw [hto, inner_smul_right, hinner_u, mul_one]
  have hre := congrArg Complex.re (hlhs.trans hinner_eq)
  rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre
  simpa [← Complex.ofReal_pow] using hre

theorem principalBlock_eigenvalues_mem_Icc
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) (i : A) :
    0 ≤ (principalBlock_isHermitian hP.1 A).eigenvalues i ∧
    (principalBlock_isHermitian hP.1 A).eigenvalues i ≤ 1 := by
  have h := principalBlock_eigenvector_cut_norm_sq P hP A i
  have hnn : 0 ≤ (principalBlock_isHermitian hP.1 A).eigenvalues i *
      (1 - (principalBlock_isHermitian hP.1 A).eigenvalues i) := by
    rw [← h]; exact sq_nonneg _
  constructor <;> nlinarith

theorem fermiTraceFunctional_nonneg
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    0 ≤ fermiTraceFunctional P A := by
  rw [fermiTraceFunctional_eq_sum_eigenvalues P hP.1 A]
  exact Finset.sum_nonneg fun i _ =>
    binaryLogFun_nonneg (principalBlock_eigenvalues_mem_Icc P hP A i).1
      (principalBlock_eigenvalues_mem_Icc P hP A i).2

private lemma sum_coord_norm_sq_le_one_of_orthonormal
    {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (I : Finset ι) (v : ι → EuclideanSpace ℂ κ)
    (hortho : ∀ i ∈ I, ∀ j ∈ I, inner ℂ (v i) (v j) = if i = j then (1 : ℂ) else 0)
    (y : κ) :
    ∑ i ∈ I, ‖(v i).ofLp y‖ ^ 2 ≤ 1 := by
  classical
  set e : EuclideanSpace ℂ κ := EuclideanSpace.single y (1 : ℂ)
  set w : EuclideanSpace ℂ κ := ∑ i ∈ I, inner ℂ (v i) e • v i
  have hnorm_e : ‖e‖ = 1 := by
    simp [e, PiLp.norm_single]
  have hinner_ee : inner ℂ e e = (1 : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hnorm_e]; norm_num
  have hinner_ew : inner ℂ e w = ∑ i ∈ I, ((‖inner ℂ (v i) e‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, inner_sum, inner_smul_right]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_conj_symm (v i) e, Complex.conj_mul', Complex.norm_conj, Complex.ofReal_pow]
  have hinner_ww : inner ℂ w w = ∑ i ∈ I, ((‖inner ℂ (v i) e‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hinner_j : ∀ j ∈ I,
        (starRingEnd ℂ) (inner ℂ (v j) e) * inner ℂ (v j) (v i) =
        if j = i then (starRingEnd ℂ) (inner ℂ (v i) e) else 0 := fun j hj => by
      rw [hortho j hj i hi]
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    rw [Finset.sum_congr rfl hinner_j, Finset.sum_ite_eq' I i,
      ite_eq_left_iff.mpr fun h => absurd hi h, Complex.mul_conj', Complex.ofReal_pow]
  have hsub_nn : (0 : ℝ) ≤ (inner ℂ (e - w) (e - w)).re := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    simp [← Complex.ofReal_pow]
  have hexp : (inner ℂ (e - w) (e - w)).re = 1 - ∑ i ∈ I, ‖inner ℂ (v i) e‖ ^ 2 := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hinner_ee,
      ← inner_conj_symm w e, hinner_ew, hinner_ww]
    simp only [map_sum, Complex.conj_ofReal, Complex.sub_re, Complex.one_re,
      Complex.re_sum, Complex.ofReal_re]
    ring
  rw [hexp] at hsub_nn
  have hcoord : ∀ i : ι, ‖inner ℂ (v i) e‖ = ‖(v i).ofLp y‖ := fun i => by
    have : inner ℂ (v i) e = star ((v i).ofLp y) := by
      simp [e, EuclideanSpace.inner_single_right]
    rw [this, norm_star]
  simp_rw [hcoord] at hsub_nn
  linarith

theorem fermiTraceFunctional_bilateral_bounds
    {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V) :
    4 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ ^ 2 ≤ fermiTraceFunctional P A ∧
    fermiTraceFunctional P A ≤ 2 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ := by
  set hPA := principalBlock_isHermitian hP.1 A
  set B := cutBlock P A
  set PA := principalBlock P A
  have heig : ∀ i : A, 0 ≤ hPA.eigenvalues i ∧ hPA.eigenvalues i ≤ 1 :=
    fun i => principalBlock_eigenvalues_mem_Icc P hP A i
  constructor
  · rw [fermiTraceFunctional_eq_sum_eigenvalues P hP.1 A]
    have hsum_lo : 4 * Real.log 2 * ∑ i : A, hPA.eigenvalues i * (1 - hPA.eigenvalues i) ≤
        ∑ i : A, binaryLogFun (hPA.eigenvalues i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        four_mul_log_two_mul_le_binaryLogFun (heig i).1 (heig i).2
    have htr_eq : ∑ i : A, hPA.eigenvalues i * (1 - hPA.eigenvalues i) =
        ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ ^ 2 := by
      have h1 : (Matrix.trace (PA - PA * PA)).re =
          ∑ i : A, hPA.eigenvalues i * (1 - hPA.eigenvalues i) := by
        have hpa1 : cfc (fun t : ℝ => t) PA = PA := by
          simpa using cfc_id' ℝ PA
        have hpa2 : cfc (fun t : ℝ => t ^ 2) PA = PA * PA := by
          rw [cfc_pow_id (R := ℝ) PA 2, sq]
        have hdiff : PA - PA * PA = cfc (fun t : ℝ => t * (1 - t)) PA := by
          have hcont1 : ContinuousOn (fun t : ℝ => t) (spectrum ℝ PA) :=
            PA.finite_real_spectrum.continuousOn _
          have hcont2 : ContinuousOn (fun t : ℝ => t ^ 2) (spectrum ℝ PA) :=
            PA.finite_real_spectrum.continuousOn _
          calc PA - PA * PA
              = cfc (fun t : ℝ => t) PA - cfc (fun t : ℝ => t ^ 2) PA := by
                rw [hpa1, hpa2]
            _ = cfc (fun t : ℝ => t - t ^ 2) PA :=
                (cfc_sub (fun t : ℝ => t) (fun t : ℝ => t ^ 2) PA hcont1 hcont2).symm
            _ = cfc (fun t : ℝ => t * (1 - t)) PA := by
                congr 1; ext t; ring
        rw [hdiff, hPA.trace_cfc, Complex.re_sum]
        exact Finset.sum_congr rfl fun i _ => Complex.ofReal_re _
      have h2 : (Matrix.trace (B * Bᴴ)).re = ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
          B, cutBlock, Matrix.submatrix_apply, Complex.re_sum]
        have hterm : ∀ (x : A) (y : (Aᶜ : Finset V)),
            (P x.val y.val * star (P x.val y.val)).re = ‖P x.val y.val‖ ^ 2 := fun x y => by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
        simp_rw [hterm]
        rw [Finset.sum_coe_sort A (fun x => ∑ y : (Aᶜ : Finset V), ‖P x y.val‖ ^ 2)]
        exact Finset.sum_congr rfl fun x _ =>
          Finset.sum_coe_sort (Aᶜ) (fun y => ‖P x y‖ ^ 2)
      rw [← h1, principalBlock_sub_sq_eq_cutBlock_mul_conjTranspose P hP A, h2]
    rw [← htr_eq]
    exact hsum_lo
  · rw [fermiTraceFunctional_eq_sum_eigenvalues P hP.1 A]
    have hsum_hi : ∑ i : A, binaryLogFun (hPA.eigenvalues i) ≤
        2 * Real.log 2 * ∑ i : A, Real.sqrt (hPA.eigenvalues i * (1 - hPA.eigenvalues i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        binaryLogFun_le_two_mul_log_two_mul_sqrt (heig i).1 (heig i).2
    set s : A → ℝ := fun i => Real.sqrt (hPA.eigenvalues i * (1 - hPA.eigenvalues i))
    set I : Finset A := Finset.univ.filter fun i => s i ≠ 0
    set u : A → EuclideanSpace ℂ A := fun i => hPA.eigenvectorBasis i
    set v : A → EuclideanSpace ℂ (Aᶜ : Finset V) := fun i =>
      if s i = 0 then 0 else ((s i)⁻¹ : ℂ) • (Matrix.toEuclideanLin Bᴴ (u i))
    have hs_nonneg : ∀ i : A, 0 ≤ s i := fun i => Real.sqrt_nonneg _
    have hs_sq : ∀ i : A, s i ^ 2 = hPA.eigenvalues i * (1 - hPA.eigenvalues i) := fun i =>
      Real.sq_sqrt (mul_nonneg (heig i).1 (sub_nonneg.mpr (heig i).2))
    have hu_ortho : ∀ i ∈ I, ∀ j ∈ I, inner ℂ (u i) (u j) = if i = j then (1 : ℂ) else 0 :=
      fun i _ j _ => orthonormal_iff_ite.mp hPA.eigenvectorBasis.orthonormal i j
    have hBB_inner : ∀ i j : A,
        inner ℂ (Matrix.toEuclideanLin Bᴴ (u i)) (Matrix.toEuclideanLin Bᴴ (u j)) =
          if i = j then ((s i ^ 2 : ℝ) : ℂ) else 0 := fun i j => by
      have hadj : inner ℂ (Matrix.toEuclideanLin Bᴴ (u i)) (Matrix.toEuclideanLin Bᴴ (u j)) =
          inner ℂ (u i) (Matrix.toEuclideanLin (B * Bᴴ) (u j)) := by
        rw [inner_toEuclideanLin_conjTranspose B (u i) (Matrix.toEuclideanLin Bᴴ (u j))]
        congr 1
        apply WithLp.ofLp_injective 2
        simp only [ofLp_toEuclideanLin, Matrix.mulVec_mulVec]
      rw [hadj, ← principalBlock_sub_sq_eq_cutBlock_mul_conjTranspose P hP A]
      have huj : PA *ᵥ (u j).ofLp = (hPA.eigenvalues j : ℂ) • (u j).ofLp := by
        simpa [u, Complex.real_smul] using hPA.mulVec_eigenvectorBasis j
      have hsub : Matrix.toEuclideanLin (PA - PA * PA) (u j) =
          ((hPA.eigenvalues j * (1 - hPA.eigenvalues j) : ℝ) : ℂ) • u j := by
        apply WithLp.ofLp_injective 2
        simp only [ofLp_toEuclideanLin, WithLp.ofLp_smul]
        rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, huj, Matrix.mulVec_smul, huj,
          smul_smul, ← sub_smul]
        congr 1; push_cast; ring
      rw [hsub, inner_smul_right, orthonormal_iff_ite.mp hPA.eigenvectorBasis.orthonormal i j]
      by_cases hij : i = j
      · subst hij; simp [hs_sq i]
      · simp [hij]
    have hv_ortho : ∀ i ∈ I, ∀ j ∈ I, inner ℂ (v i) (v j) = if i = j then (1 : ℂ) else 0 := by
      intro i hi j hj
      have hsi : s i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hsj : s j ≠ 0 := (Finset.mem_filter.mp hj).2
      simp only [v, ite_eq_right_iff.mpr (fun h => absurd h hsi),
        ite_eq_right_iff.mpr (fun h => absurd h hsj), inner_smul_left, inner_smul_right, hBB_inner]
      by_cases hij : i = j
      · subst hij
        simp only [ite_true, map_inv₀, Complex.conj_ofReal, Complex.ofReal_pow]
        have hsiC : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi
        field_simp [hsiC]
      · simp [hij]
    have hsi_inner : ∀ i ∈ I, ((s i : ℝ) : ℂ) = inner ℂ (u i) (Matrix.toEuclideanLin B (v i)) := by
      intro i hi
      have hsi : s i ≠ 0 := (Finset.mem_filter.mp hi).2
      have hsiC : (s i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsi
      have h1 : inner ℂ (u i) (Matrix.toEuclideanLin B (v i)) =
          ((s i)⁻¹ : ℂ) * inner ℂ (Matrix.toEuclideanLin Bᴴ (u i)) (Matrix.toEuclideanLin Bᴴ (u i)) := by
        simp only [v, ite_eq_right_iff.mpr (fun h => absurd h hsi), map_smul, inner_smul_right]
        rw [← inner_toEuclideanLin_conjTranspose]
      rw [h1, hBB_inner i i, ite_eq_left_iff.mpr (fun h => absurd rfl h), Complex.ofReal_pow]
      field_simp [hsiC]
    have hsum_s_eq : ((∑ i : A, s i : ℝ) : ℂ) =
        ∑ x : A, ∑ y : (Aᶜ : Finset V),
          B x y * ∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y := by
      have hfilt : ∑ i : A, s i = ∑ i ∈ I, s i := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : A => s i ≠ 0)]
        have hzero : ∑ i ∈ Finset.univ.filter (fun i : A => ¬ s i ≠ 0), s i = 0 :=
          Finset.sum_eq_zero fun i hi => not_not.mp (Finset.mem_filter.mp hi).2
        rw [hzero, add_zero]
      rw [hfilt, Complex.ofReal_sum]
      calc ∑ i ∈ I, ((s i : ℝ) : ℂ)
          = ∑ i ∈ I, inner ℂ (u i) (Matrix.toEuclideanLin B (v i)) :=
            Finset.sum_congr rfl fun i hi => hsi_inner i hi
        _ = ∑ i ∈ I, ∑ x : A, ∑ y : (Aᶜ : Finset V),
              B x y * (star ((u i).ofLp x) * (v i).ofLp y) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, Pi.star_apply]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, Finset.sum_mul]
            exact Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ x : A, ∑ y : (Aᶜ : Finset V),
              ∑ i ∈ I, B x y * (star ((u i).ofLp x) * (v i).ofLp y) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
        _ = ∑ x : A, ∑ y : (Aᶜ : Finset V),
              B x y * ∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y := by
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_congr rfl fun y _ => (Finset.mul_sum _ _ _).symm
    have hsum_s_le : ∑ i : A, s i ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ := by
      have hnn : 0 ≤ ∑ i : A, s i := Finset.sum_nonneg fun i _ => hs_nonneg i
      have hnorm : ∑ i : A, s i = ‖((∑ i : A, s i : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      rw [hnorm, hsum_s_eq]
      calc ‖∑ x : A, ∑ y : (Aᶜ : Finset V),
              B x y * ∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y‖
          ≤ ∑ x : A, ‖∑ y : (Aᶜ : Finset V),
              B x y * ∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y‖ := norm_sum_le _ _
        _ ≤ ∑ x : A, ∑ y : (Aᶜ : Finset V),
              ‖B x y * ∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y‖ :=
            Finset.sum_le_sum fun x _ => norm_sum_le _ _
        _ ≤ ∑ x : A, ∑ y : (Aᶜ : Finset V), ‖B x y‖ := by
            refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
            rw [norm_mul]
            have hcs_sq : (∑ i ∈ I, ‖(u i).ofLp x‖ * ‖(v i).ofLp y‖) ^ 2 ≤
                (∑ i ∈ I, ‖(u i).ofLp x‖ ^ 2) * (∑ i ∈ I, ‖(v i).ofLp y‖ ^ 2) :=
              Finset.sum_mul_sq_le_sq_mul_sq I (fun i => ‖(u i).ofLp x‖) (fun i => ‖(v i).ofLp y‖)
            have hu_bessel := sum_coord_norm_sq_le_one_of_orthonormal I u hu_ortho x
            have hv_bessel := sum_coord_norm_sq_le_one_of_orthonormal I v hv_ortho y
            have hprod_le1 : (∑ i ∈ I, ‖(u i).ofLp x‖ * ‖(v i).ofLp y‖) ^ 2 ≤ 1 := by
              have h1 := mul_le_mul hu_bessel hv_bessel
                (Finset.sum_nonneg fun i _ => sq_nonneg _) zero_le_one
              linarith
            have hsum_le1 : ∑ i ∈ I, ‖(u i).ofLp x‖ * ‖(v i).ofLp y‖ ≤ 1 := by
              nlinarith [Finset.sum_nonneg fun i (_ : i ∈ I) =>
                mul_nonneg (norm_nonneg ((u i).ofLp x)) (norm_nonneg ((v i).ofLp y))]
            have hcoeff_le1 : ‖∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y‖ ≤ 1 := by
              calc ‖∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y‖
                  ≤ ∑ i ∈ I, ‖star ((u i).ofLp x) * (v i).ofLp y‖ := norm_sum_le _ _
                _ = ∑ i ∈ I, ‖(u i).ofLp x‖ * ‖(v i).ofLp y‖ := by
                    refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
                _ ≤ 1 := hsum_le1
            calc ‖B x y‖ * ‖∑ i ∈ I, star ((u i).ofLp x) * (v i).ofLp y‖
                ≤ ‖B x y‖ * 1 := mul_le_mul_of_nonneg_left hcoeff_le1 (norm_nonneg _)
              _ = ‖B x y‖ := mul_one _
        _ = ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ := by
            simp only [B, cutBlock, Matrix.submatrix_apply]
            rw [Finset.sum_coe_sort A (fun x => ∑ y : (Aᶜ : Finset V), ‖P x y.val‖)]
            exact Finset.sum_congr rfl fun x _ =>
              Finset.sum_coe_sort (Aᶜ) (fun y => ‖P x y‖)
    have hlog2 : 0 ≤ 2 * Real.log 2 := by positivity
    exact hsum_hi.trans (mul_le_mul_of_nonneg_left hsum_s_le hlog2)

def halfProj2 : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ => (1 / 2 : ℂ)

theorem bilateral_bounds_sharp_witness :
    IsOrthogonalProj halfProj2 ∧
    let A : Finset (Fin 2) := {0}
    4 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖halfProj2 x y‖ ^ 2 = Real.log 2 ∧
    fermiTraceFunctional halfProj2 A = Real.log 2 ∧
    2 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖halfProj2 x y‖ = Real.log 2 := by
  have hP : IsOrthogonalProj halfProj2 := by
    refine ⟨?_, ?_⟩
    · ext i j
      simp [halfProj2]
    · ext i j
      simp only [Matrix.mul_apply, halfProj2, Matrix.of_apply, Fin.sum_univ_two]
      norm_num
  refine ⟨hP, ?_⟩
  dsimp only
  have hcompl : ({0} : Finset (Fin 2))ᶜ = {1} := by decide
  have hnorm : ‖halfProj2 0 1‖ = (1 / 2 : ℝ) := by
    simp [halfProj2]
  have hlo : 4 * Real.log 2 * ∑ x ∈ ({0} : Finset (Fin 2)), ∑ y ∈ ({0} : Finset (Fin 2))ᶜ,
      ‖halfProj2 x y‖ ^ 2 = Real.log 2 := by
    rw [hcompl, Finset.sum_singleton, Finset.sum_singleton, hnorm]
    ring
  have hhi : 2 * Real.log 2 * ∑ x ∈ ({0} : Finset (Fin 2)), ∑ y ∈ ({0} : Finset (Fin 2))ᶜ,
      ‖halfProj2 x y‖ = Real.log 2 := by
    rw [hcompl, Finset.sum_singleton, Finset.sum_singleton, hnorm]
    ring
  have hmid : fermiTraceFunctional halfProj2 ({0} : Finset (Fin 2)) = Real.log 2 := by
    have hbilat := fermiTraceFunctional_bilateral_bounds halfProj2 hP ({0} : Finset (Fin 2))
    rw [hlo, hhi] at hbilat
    linarith
  exact ⟨hlo, hmid, hhi⟩

end BinaryLogFunctional

section CombesThomasDecay

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure SiteMetric (V : Type*) where
  dist : V → V → ℝ
  nonneg : ∀ x y : V, 0 ≤ dist x y
  self_eq_zero : ∀ x : V, dist x x = 0
  symm : ∀ x y : V, dist x y = dist y x
  triangle : ∀ x y z : V, dist x z ≤ dist x y + dist y z

def fermiProj {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (μ : ℝ) : Matrix V V ℂ :=
  cfc ((Set.Iic μ).indicator (1 : ℝ → ℝ)) H

theorem fermiProj_isOrthogonalProj
    {V : Type*} [Fintype V] [DecidableEq V]
    (H : Matrix V V ℂ) (hH : H.IsHermitian) (μ : ℝ) :
    IsOrthogonalProj (fermiProj H μ) := by
  let U : Matrix V V ℂ := hH.eigenvectorUnitary
  let D : Matrix V V ℂ :=
    Matrix.diagonal fun k => (((Set.Iic μ).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ)
  have hspec : fermiProj H μ = U * D * star U := by
    ext x y
    rw [fermiProj, hH.cfc_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal]
    rfl
  have hD_star : star D = D := by
    ext i j
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij; simp only [ite_true]; rw [Complex.star_def, Complex.conj_ofReal]
    · simp [hij, Ne.symm hij]
  have hD_sq : D * D = D := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    by_cases hk : hH.eigenvalues k ≤ μ <;> simp [Set.indicator, Set.mem_Iic, hk]
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, hspec, ← Matrix.star_eq_conjTranspose, star_mul, star_mul, star_star,
      hD_star, Matrix.mul_assoc]
  · rw [hspec]
    have hUU : star U * U = 1 := by
      simpa [U, Unitary.coe_star] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
    calc U * D * star U * (U * D * star U)
        = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * star U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = U * D * star U := by rw [hD_sq]

def combesThomasDecayRate (R M_hop g : ℝ) : ℝ :=
  Real.log (1 + g / (4 * M_hop)) / R

theorem combesThomasDecayRate_pos {R M_hop g : ℝ}
    (hR : 0 < R) (hM : 0 < M_hop) (hg : 0 < g) :
    0 < combesThomasDecayRate R M_hop g := by
  unfold combesThomasDecayRate
  exact div_pos (Real.log_pos (lt_add_of_pos_right 1 (by positivity))) hR

private lemma abs_exp_sub_one_le {t a : ℝ} (h : |t| ≤ a) :
    |Real.exp t - 1| ≤ Real.exp a - 1 := by
  by_cases ht : 0 ≤ t
  · have hta : t ≤ a := (le_abs_self t).trans h
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht))]
    linarith [Real.exp_le_exp.mpr hta]
  · push_neg at ht
    have hneg : -t ≤ a := (neg_le_abs t).trans h
    have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht.le
    rw [abs_of_nonpos (sub_nonpos.mpr hexp_le1)]
    have h1 : -(Real.exp t - 1) = Real.exp t * (Real.exp (-t) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]; ring
    rw [h1]
    have hnn : 0 ≤ Real.exp (-t) - 1 := sub_nonneg.mpr (Real.one_le_exp (neg_pos.mpr ht).le)
    have hle : Real.exp (-t) - 1 ≤ Real.exp a - 1 := by linarith [Real.exp_le_exp.mpr hneg]
    calc Real.exp t * (Real.exp (-t) - 1)
        ≤ 1 * (Real.exp (-t) - 1) := mul_le_mul_of_nonneg_right hexp_le1 hnn
      _ = Real.exp (-t) - 1 := one_mul _
      _ ≤ Real.exp a - 1 := hle

open scoped Matrix.Norms.L2Operator in
private lemma norm_entry_le_l2_opNorm {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℂ) (x y : V) :
    ‖M x y‖ ≤ ‖M‖ := by
  let ex : V → ℂ := (EuclideanSpace.single x (1 : ℂ)).ofLp
  let ey : V → ℂ := (EuclideanSpace.single y (1 : ℂ)).ofLp
  have h := Matrix.norm_star_dotProduct_mulVec_le_l2_opNorm M ex ey
  have hex_apply : ∀ z : V, ex z = if z = x then 1 else 0 := fun z => by
    simp [ex, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  have hey_apply : ∀ z : V, ey z = if z = y then 1 else 0 := fun z => by
    simp [ey, EuclideanSpace.single, PiLp.ofLp_single, Pi.single_apply]
  have hlhs : star ex ⬝ᵥ (M *ᵥ ey) = M x y := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hex_apply, hey_apply]
    simp
  have hnx : ‖WithLp.toLp 2 ex‖ = 1 := by
    change ‖(EuclideanSpace.single x (1 : ℂ) : EuclideanSpace ℂ V)‖ = 1
    simp [PiLp.norm_single]
  have hny : ‖WithLp.toLp 2 ey‖ = 1 := by
    change ‖(EuclideanSpace.single y (1 : ℂ) : EuclideanSpace ℂ V)‖ = 1
    simp [PiLp.norm_single]
  rw [hlhs, hnx, hny, one_mul, mul_one] at h
  exact h

private def shiftedResolvent {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (μ s η : ℝ) : Matrix V V ℂ :=
  (hH.eigenvectorUnitary : Matrix V V ℂ) *
    Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) *
    star (hH.eigenvectorUnitary : Matrix V V ℂ)

private lemma shiftedResolvent_mul_left_and_right {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (μ g s η : ℝ)
    (hg : 0 < g) (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|) :
    let A : Matrix V V ℂ :=
      H - (μ : ℂ) • 1 + (((s * η : ℝ) : ℂ) * Complex.I) • (1 : Matrix V V ℂ)
    A * shiftedResolvent hH μ s η = 1 ∧ shiftedResolvent hH μ s η * A = 1 := by
  intro A
  set U : Matrix V V ℂ := (hH.eigenvectorUnitary : Matrix V V ℂ)
  have hUU : U * star U = 1 := by
    simpa [U, Unitary.coe_star] using Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hUstarU : star U * U = 1 := by
    simpa [U, Unitary.coe_star] using Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hH_spec : H = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * star U := by
    have hs := hH.spectral_theorem
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hs
  have hA : A = U * Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
        ((s * η : ℝ) : ℂ) * Complex.I) * star U := by
    have h1 : (1 : Matrix V V ℂ) = U * Matrix.diagonal (fun _ : V => (1 : ℂ)) * star U := by
      rw [Matrix.diagonal_one, Matrix.mul_one, hUU]
    have hμ : (μ : ℂ) • (1 : Matrix V V ℂ) =
        U * Matrix.diagonal (fun _ : V => (μ : ℂ)) * star U := by
      have hd : Matrix.diagonal (fun _ : V => (μ : ℂ)) = (μ : ℂ) • (1 : Matrix V V ℂ) := by
        ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hi : (((s * η : ℝ) : ℂ) * Complex.I) • (1 : Matrix V V ℂ) =
        U * Matrix.diagonal (fun _ : V => ((s * η : ℝ) : ℂ) * Complex.I) * star U := by
      have hd : Matrix.diagonal (fun _ : V => ((s * η : ℝ) : ℂ) * Complex.I) =
          (((s * η : ℝ) : ℂ) * Complex.I) • (1 : Matrix V V ℂ) := by
        ext i j; simp [Matrix.diagonal, Matrix.one_apply]
      rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
    have hA_eq : A = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * star U -
        U * Matrix.diagonal (fun _ : V => (μ : ℂ)) * star U +
        U * Matrix.diagonal (fun _ : V => ((s * η : ℝ) : ℂ) * Complex.I) * star U := by
      show H - (μ : ℂ) • 1 + (((s * η : ℝ) : ℂ) * Complex.I) • 1 = _
      conv_lhs => rw [hH_spec, hμ, hi]
    calc A = U * Matrix.diagonal (fun k => (hH.eigenvalues k : ℂ)) * star U -
          U * Matrix.diagonal (fun _ : V => (μ : ℂ)) * star U +
          U * Matrix.diagonal (fun _ : V => ((s * η : ℝ) : ℂ) * Complex.I) * star U := hA_eq
      _ = U * Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I) * star U := by
          simp only [← Matrix.mul_sub, ← Matrix.sub_mul, ← Matrix.mul_add, ← Matrix.add_mul,
            ← Matrix.diagonal_sub, ← Matrix.diagonal_add]
          congr 2; ext k; simp [Pi.add_apply, Pi.sub_apply, Complex.ofReal_sub]
  have hne : ∀ k : V, ((hH.eigenvalues k - μ : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I ≠ 0 := by
    intro k h0
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at hre
    have := hgap k
    rw [hre, abs_zero] at this
    linarith
  rw [hA, shiftedResolvent]
  constructor
  · calc (U * Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I) * star U) *
          (U * Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) * star U)
        = U * (Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I) * (star U * U) *
            Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)⁻¹)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I) *
            Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)⁻¹)) * star U := by
          rw [hUstarU, Matrix.mul_one]
      _ = U * (1 : Matrix V V ℂ) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1; ext k; exact mul_inv_cancel₀ (hne k)
      _ = 1 := by rw [Matrix.mul_one, hUU]
  · calc (U * Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) * star U) *
          (U * Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I) * star U)
        = U * (Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) * (star U * U) *
            Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)) * star U := by
          simp only [Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun k => (((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)⁻¹) *
            Matrix.diagonal (fun k => ((hH.eigenvalues k - μ : ℝ) : ℂ) +
            ((s * η : ℝ) : ℂ) * Complex.I)) * star U := by
          rw [hUstarU, Matrix.mul_one]
      _ = U * (1 : Matrix V V ℂ) * star U := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          rw [← Matrix.diagonal_one]
          congr 1; ext k; exact inv_mul_cancel₀ (hne k)
      _ = 1 := by rw [Matrix.mul_one, hUU]

private def resolventNormBound (g η : ℝ) : ℝ :=
  (Real.sqrt ((g / 2) ^ 2 + η ^ 2))⁻¹

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_shiftedResolvent_le {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (μ g s η : ℝ)
    (hg : 0 < g) (hs : s ^ 2 = 1) (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|) :
    ‖shiftedResolvent hH μ s η‖ ≤ resolventNormBound g η := by
  unfold shiftedResolvent resolventNormBound
  rw [← Unitary.coe_star, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  refine Matrix.l2_opNorm_diagonal_le (by positivity) fun k => ?_
  rw [norm_inv]
  have hden_pos : 0 < Real.sqrt ((g / 2) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnorm_sq : ‖((hH.eigenvalues k - μ : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I‖ ^ 2 =
      (hH.eigenvalues k - μ) ^ 2 + η ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
      Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.add_im, Complex.mul_im, mul_one,
      zero_add]
    calc (hH.eigenvalues k - μ) * (hH.eigenvalues k - μ) + (s * η) * (s * η)
        = (hH.eigenvalues k - μ) ^ 2 + s ^ 2 * η ^ 2 := by ring
      _ = (hH.eigenvalues k - μ) ^ 2 + η ^ 2 := by rw [hs, one_mul]
  have hge_sq : (g / 2) ^ 2 + η ^ 2 ≤
      ‖((hH.eigenvalues k - μ : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I‖ ^ 2 := by
    rw [hnorm_sq]
    have hgk := hgap k
    have hsq : (g / 2) ^ 2 ≤ (hH.eigenvalues k - μ) ^ 2 := by
      rw [← sq_abs (hH.eigenvalues k - μ)]
      exact pow_le_pow_left₀ (by positivity) hgk 2
    linarith
  have hge : Real.sqrt ((g / 2) ^ 2 + η ^ 2) ≤
      ‖((hH.eigenvalues k - μ : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I‖ := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt hge_sq
  exact inv_anti₀ hden_pos hge

private def cauchyKernel (a η : ℝ) : ℝ :=
  a / (a ^ 2 + η ^ 2)

private def scaledArctan (a T : ℝ) : ℝ :=
  Real.arctan (T / a)

private lemma integral_div_sq_add_sq (a T : ℝ) (ha : a ≠ 0) :
    ∫ η in (0 : ℝ)..T, cauchyKernel a η = scaledArctan a T := by
  unfold cauchyKernel scaledArctan
  have hderiv : ∀ η ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun t : ℝ => Real.arctan (t / a)) (a / (a ^ 2 + η ^ 2)) η := by
    intro η _
    have hlin : HasDerivAt (fun t : ℝ => t / a) (1 / a) η :=
      (hasDerivAt_id η).div_const a
    have hcomp : HasDerivAt (fun t : ℝ => Real.arctan (t / a))
        (1 / (1 + (η / a) ^ 2) * (1 / a)) η := by
      have h0 := (Real.hasDerivAt_arctan (η / a)).comp η hlin
      exact h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)
    have hval : 1 / (1 + (η / a) ^ 2) * (1 / a) = a / (a ^ 2 + η ^ 2) := by
      have ha2 : 0 < a ^ 2 + η ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg η)
      field_simp [ha, ha2.ne']
    rwa [hval] at hcomp
  have hint : IntervalIntegrable (fun η : ℝ => a / (a ^ 2 + η ^ 2)) MeasureTheory.volume 0 T := by
    refine ContinuousOn.intervalIntegrable ?_
    refine continuousOn_const.div (continuous_const.add (continuous_pow 2)).continuousOn fun η _ => ?_
    exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg η)).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_div, Real.arctan_zero, sub_zero]

private lemma intervalIntegral_finset_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  have hsum_int : ∀ t : Finset ι,
      (∀ i ∈ t, IntervalIntegrable (f i) MeasureTheory.volume a b) →
      IntervalIntegrable (fun x => ∑ i ∈ t, f i x) MeasureTheory.volume a b := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert j u hj ih =>
      intro htu
      simp_rw [Finset.sum_insert hj]
      exact (htu j (Finset.mem_insert_self j u)).add
        (ih fun k hk => htu k (Finset.mem_insert_of_mem hk))
  induction s using Finset.induction_on with
  | empty => simp
  | insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hfi : IntervalIntegrable (f i) MeasureTheory.volume a b :=
      hf i (Finset.mem_insert_self i t)
    have hft : IntervalIntegrable (fun x => ∑ j ∈ t, f j x) MeasureTheory.volume a b :=
      hsum_int t fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add hfi hft, ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

open scoped Matrix.Norms.L2Operator in
private lemma combesThomas_fermiProj_decay_aux
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (H : Matrix V V ℂ) (hH : H.IsHermitian)
    (μ g R M_hop α : ℝ)
    (hg : 0 < g) (hα : 0 ≤ α)
    (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : V, R < dm.dist x y → H x y = 0)
    (hhop : ∀ x : V, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (hα_small : (Real.exp (α * R) - 1) * M_hop ≤ g / 4)
    (x y : V) :
    ‖fermiProj H μ x y‖ ≤ (3 / 2 : ℝ) * Real.exp (-α * dm.dist x y) := by
  set φ : V → ℝ := fun w => dm.dist w y
  set D : Matrix V V ℂ := Matrix.diagonal fun w => (Real.exp (α * φ w) : ℂ)
  set Dinv : Matrix V V ℂ := Matrix.diagonal fun w => (Real.exp (-α * φ w) : ℂ)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext w
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  have hDinvD : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext w
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    simp
  set W : Matrix V V ℂ := D * H * Dinv - H
  have hW_apply : ∀ u v : V,
      W u v = ((Real.exp (α * (φ u - φ v)) - 1 : ℝ) : ℂ) * H u v := fun u v => by
    simp only [W, Matrix.sub_apply, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal]
    have hexp : (Real.exp (α * φ u) : ℂ) * H u v * (Real.exp (-α * φ v) : ℂ) =
        ((Real.exp (α * (φ u - φ v)) : ℝ) : ℂ) * H u v := by
      have : Real.exp (α * φ u) * Real.exp (-α * φ v) = Real.exp (α * (φ u - φ v)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [← this, Complex.ofReal_mul]; ring
    rw [hexp, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hW_norm : ‖W‖ ≤ g / 4 := by
    by_cases hR0 : R < 0
    · have hW0 : W = 0 := by
        ext u v
        rw [hW_apply, hrange u v (lt_of_lt_of_le hR0 (dm.nonneg u v)), mul_zero, Matrix.zero_apply]
      rw [hW0, norm_zero]
      positivity
    · push Not at hR0
      have hαR_nn : 0 ≤ α * R := mul_nonneg hα hR0
      have hfac_nn : 0 ≤ Real.exp (α * R) - 1 := sub_nonneg.mpr (Real.one_le_exp hαR_nn)
      have hW_entry : ∀ u v : V, ‖W u v‖ ≤ if u = v then 0 else (Real.exp (α * R) - 1) * ‖H u v‖ := by
        intro u v
        by_cases huv : u = v
        · subst huv; simp [hW_apply]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h huv)]
          by_cases hdist : R < dm.dist u v
          · rw [hW_apply, hrange u v hdist]
            simp
          · push Not at hdist
            rw [hW_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hlip : |φ u - φ v| ≤ dm.dist u v := by
              rw [abs_le]
              constructor
              · linarith [dm.triangle v u y, dm.symm v u]
              · linarith [dm.triangle u v y]
            have harg : |α * (φ u - φ v)| ≤ α * R := by
              rw [abs_mul, abs_of_nonneg hα]
              exact mul_le_mul_of_nonneg_left (hlip.trans hdist) hα
            exact mul_le_mul_of_nonneg_right (abs_exp_sub_one_le harg) (norm_nonneg _)
      have hrow : ∀ u : V, ∑ v : V, ‖W u v‖ ≤ g / 4 := fun u => by
        calc ∑ v : V, ‖W u v‖
            ≤ ∑ v : V, if u = v then 0 else (Real.exp (α * R) - 1) * ‖H u v‖ :=
              Finset.sum_le_sum fun v _ => hW_entry u v
          _ = ∑ v ∈ Finset.univ.erase u, (Real.exp (α * R) - 1) * ‖H u v‖ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), if_pos rfl, zero_add]
              exact Finset.sum_congr rfl fun v hv =>
                ite_eq_right_iff.mpr fun h => absurd h.symm (Finset.ne_of_mem_erase hv)
          _ = (Real.exp (α * R) - 1) * ∑ v ∈ Finset.univ.erase u, ‖H u v‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (Real.exp (α * R) - 1) * M_hop := mul_le_mul_of_nonneg_left (hhop u) hfac_nn
          _ ≤ g / 4 := hα_small
      have hcol : ∀ v : V, ∑ u : V, ‖W u v‖ ≤ g / 4 := fun v => by
        calc ∑ u : V, ‖W u v‖
            ≤ ∑ u : V, if u = v then 0 else (Real.exp (α * R) - 1) * ‖H u v‖ :=
              Finset.sum_le_sum fun u _ => hW_entry u v
          _ = ∑ u ∈ Finset.univ.erase v, (Real.exp (α * R) - 1) * ‖H v u‖ := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), if_pos rfl, zero_add]
              refine Finset.sum_congr rfl fun u hu => ?_
              rw [ite_eq_right_iff.mpr fun h => absurd h (Finset.ne_of_mem_erase hu)]
              have hconj : H u v = star (H v u) := by
                have := congrFun₂ hH u v
                simpa [Matrix.conjTranspose_apply] using this.symm
              rw [hconj, norm_star]
          _ = (Real.exp (α * R) - 1) * ∑ u ∈ Finset.univ.erase v, ‖H v u‖ :=
              (Finset.mul_sum _ _ _).symm
          _ ≤ (Real.exp (α * R) - 1) * M_hop := mul_le_mul_of_nonneg_left (hhop v) hfac_nn
          _ ≤ g / 4 := hα_small
      have hschur := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le W hrow hcol
      have hsq : Real.sqrt ((g / 4) * (g / 4)) = g / 4 := by
        rw [← sq, Real.sqrt_sq (by positivity)]
      rwa [hsq] at hschur
  have hdiff_bound : ∀ (s η : ℝ), s ^ 2 = 1 →
      ‖(D * shiftedResolvent hH μ s η * Dinv - shiftedResolvent hH μ s η) x y‖ ≤
        (g / 2) / ((g / 2) ^ 2 + η ^ 2) := by
    intro s η hs
    set Rη := shiftedResolvent hH μ s η
    set Rα := D * Rη * Dinv
    set Aη : Matrix V V ℂ :=
      H - (μ : ℂ) • 1 + (((s * η : ℝ) : ℂ) * Complex.I) • (1 : Matrix V V ℂ)
    have hAR_both := shiftedResolvent_mul_left_and_right hH μ g s η hg hgap
    have hAR : Aη * Rη = 1 := hAR_both.1
    have hRA : Rη * Aη = 1 := hAR_both.2
    have hDA : D * Aη * Dinv = Aη + W := by
      simp only [Aη, W, Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hDDinv]
      abel
    have hrel : Rα - Rη = -(Rη * W * Rα) := by
      have h1 : (Aη + W) * Rα = 1 := by
        calc (Aη + W) * Rα = (D * Aη * Dinv) * (D * Rη * Dinv) := by rw [hDA]
          _ = D * Aη * (Dinv * D) * Rη * Dinv := by simp only [Matrix.mul_assoc]
          _ = D * (Aη * Rη) * Dinv := by rw [hDinvD, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hAR, Matrix.mul_one, hDDinv]
      have h2 : Rη * ((Aη + W) * Rα) = Rη := by rw [h1, Matrix.mul_one]
      have h3 : Rα + Rη * W * Rα = Rη := by
        calc Rα + Rη * W * Rα = (Rη * Aη) * Rα + Rη * W * Rα := by rw [hRA, Matrix.one_mul]
          _ = Rη * ((Aη + W) * Rα) := by simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
          _ = Rη := h2
      calc Rα - Rη = Rα - (Rα + Rη * W * Rα) := by rw [h3]
        _ = -(Rη * W * Rα) := by abel
    have hRη_le : ‖Rη‖ ≤ (Real.sqrt ((g / 2) ^ 2 + η ^ 2))⁻¹ :=
      l2_opNorm_shiftedResolvent_le hH μ g s η hg hs hgap
    have hRη_le2g : ‖Rη‖ ≤ 2 / g := by
      have hsq0 : Real.sqrt ((g / 2) ^ 2) ≤ Real.sqrt ((g / 2) ^ 2 + η ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
      have hsq : g / 2 ≤ Real.sqrt ((g / 2) ^ 2 + η ^ 2) := by
        rwa [Real.sqrt_sq (by positivity : 0 ≤ g / 2)] at hsq0
      calc ‖Rη‖ ≤ (Real.sqrt ((g / 2) ^ 2 + η ^ 2))⁻¹ := hRη_le
        _ ≤ (g / 2)⁻¹ := inv_anti₀ (by positivity) hsq
        _ = 2 / g := by rw [inv_div]
    have hRα_le : ‖Rα‖ ≤ 2 * ‖Rη‖ := by
      have htri : ‖Rα‖ ≤ ‖Rη‖ + ‖Rη‖ * ‖W‖ * ‖Rα‖ := by
        have heq : Rα = Rη - Rη * W * Rα := by rw [sub_eq_add_neg, ← hrel]; abel
        calc ‖Rα‖ = ‖Rη - Rη * W * Rα‖ := congrArg norm heq
          _ ≤ ‖Rη‖ + ‖Rη * W * Rα‖ := norm_sub_le _ _
          _ ≤ ‖Rη‖ + ‖Rη * W‖ * ‖Rα‖ := by gcongr; exact norm_mul_le _ _
          _ ≤ ‖Rη‖ + (‖Rη‖ * ‖W‖) * ‖Rα‖ := by
              gcongr; exact norm_mul_le _ _
      have hprod : ‖Rη‖ * ‖W‖ ≤ 1 / 2 := by
        calc ‖Rη‖ * ‖W‖ ≤ (2 / g) * (g / 4) :=
              mul_le_mul hRη_le2g hW_norm (norm_nonneg _) (by positivity)
          _ = 1 / 2 := by field_simp [hg.ne']; ring
      nlinarith [norm_nonneg Rα]
    have hnorm_diff : ‖Rα - Rη‖ ≤ (g / 2) / ((g / 2) ^ 2 + η ^ 2) := by
      calc ‖Rα - Rη‖ = ‖-(Rη * W * Rα)‖ := congrArg norm hrel
        _ = ‖Rη * W * Rα‖ := norm_neg _
        _ ≤ ‖Rη * W‖ * ‖Rα‖ := norm_mul_le _ _
        _ ≤ (‖Rη‖ * ‖W‖) * (2 * ‖Rη‖) :=
            mul_le_mul (norm_mul_le _ _) hRα_le (norm_nonneg _) (by positivity)
        _ = (2 * ‖W‖) * ‖Rη‖ ^ 2 := by ring
        _ ≤ (2 * (g / 4)) * ((Real.sqrt ((g / 2) ^ 2 + η ^ 2))⁻¹) ^ 2 :=
            mul_le_mul (by linarith) (pow_le_pow_left₀ (norm_nonneg _) hRη_le 2)
              (sq_nonneg _) (by positivity)
        _ = (g / 2) / ((g / 2) ^ 2 + η ^ 2) := by
            rw [inv_pow, Real.sq_sqrt (by positivity : 0 ≤ (g / 2) ^ 2 + η ^ 2)]
            ring
    exact (norm_entry_le_l2_opNorm (Rα - Rη) x y).trans hnorm_diff
  set U : Matrix V V ℂ := (hH.eigenvectorUnitary : Matrix V V ℂ)
  set f_int : ℝ → ℂ := fun η =>
    (shiftedResolvent hH μ (-1) η + shiftedResolvent hH μ 1 η) x y
  set P_approx : ℝ → ℂ := fun T =>
    (1 / 2 : ℂ) * (if x = y then 1 else 0) -
      (1 / (2 * Real.pi) : ℂ) * ∫ η in (0 : ℝ)..T, f_int η
  have hf_expand : ∀ η : ℝ,
      f_int η = ∑ k : V, (U x k * star (U y k)) *
        (((2 * (hH.eigenvalues k - μ) / ((hH.eigenvalues k - μ) ^ 2 + η ^ 2) : ℝ) : ℂ)) := by
    intro η
    have hres_entry : ∀ s : ℝ, shiftedResolvent hH μ s η x y =
        ∑ k : V, U x k *
          (((hH.eigenvalues k - μ : ℝ) : ℂ) + ((s * η : ℝ) : ℂ) * Complex.I)⁻¹ *
          star (U y k) := fun s => by
      simp only [shiftedResolvent, U]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_diagonal]
      rfl
    change shiftedResolvent hH μ (-1) η x y + shiftedResolvent hH μ 1 η x y = _
    rw [hres_entry (-1), hres_entry 1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    set a : ℝ := hH.eigenvalues k - μ with ha_def
    have ha_ne : a ≠ 0 := by
      have hgk := hgap k
      rw [← ha_def] at hgk
      intro h0; rw [h0, abs_zero] at hgk; linarith
    have ha2 : 0 < a ^ 2 + η ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha_ne) (sq_nonneg η)
    have hm_ne : ((a : ℂ) + ((-1 * η : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
      exact ha_ne this
    have hp_ne : ((a : ℂ) + ((1 * η : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.ofReal_im,
        Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, Complex.zero_re] at this
      exact ha_ne this
    have hsum_inv :
        (((a : ℂ) + ((-1 * η : ℝ) : ℂ) * Complex.I)⁻¹ +
          ((a : ℂ) + ((1 * η : ℝ) : ℂ) * Complex.I)⁻¹) =
        ((2 * a / (a ^ 2 + η ^ 2) : ℝ) : ℂ) := by
      have hprod : ((a : ℂ) + ((-1 * η : ℝ) : ℂ) * Complex.I) *
          ((a : ℂ) + ((1 * η : ℝ) : ℂ) * Complex.I) = ((a ^ 2 + η ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination -(η : ℂ) ^ 2 * Complex.I_sq
      rw [inv_add_inv hm_ne hp_ne, hprod]
      push_cast
      have hden : ((a : ℂ) ^ 2 + (η : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast ha2.ne'
      field_simp [hden]
      ring
    have h1 : U x k * (((a : ℂ) + ((-1 * η : ℝ) : ℂ) * Complex.I)⁻¹) * star (U y k) +
        U x k * (((a : ℂ) + ((1 * η : ℝ) : ℂ) * Complex.I)⁻¹) * star (U y k) =
        (U x k * star (U y k)) *
          ((((a : ℂ) + ((-1 * η : ℝ) : ℂ) * Complex.I)⁻¹ +
            ((a : ℂ) + ((1 * η : ℝ) : ℂ) * Complex.I)⁻¹)) := by ring
    exact h1.trans (congrArg (U x k * star (U y k) * ·) hsum_inv)
  have hP_approx_eq : ∀ T : ℝ,
      P_approx T = ∑ k : V, U x k *
        (((1 / 2 - Real.arctan (T / (hH.eigenvalues k - μ)) / Real.pi : ℝ) : ℂ)) *
        star (U y k) := by
    intro T
    have hhint : ∀ k : V, IntervalIntegrable
        (fun η : ℝ => (U x k * star (U y k)) *
          ((2 * (hH.eigenvalues k - μ) / ((hH.eigenvalues k - μ) ^ 2 + η ^ 2) : ℝ) : ℂ))
        MeasureTheory.volume 0 T := fun k => by
      have ha_ne : hH.eigenvalues k - μ ≠ 0 := by
        have := hgap k; intro h0; rw [h0, abs_zero] at this; linarith
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _))
      exact continuousOn_const.div (continuous_const.add (continuous_pow 2)).continuousOn fun η _ =>
        (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha_ne) (sq_nonneg η)).ne'
    have hint_eq : ∫ η in (0 : ℝ)..T, f_int η =
        ∑ k : V, (U x k * star (U y k)) *
          ((2 * Real.arctan (T / (hH.eigenvalues k - μ)) : ℝ) : ℂ) := by
      simp_rw [hf_expand]
      rw [intervalIntegral_finset_sum Finset.univ _ 0 T fun k _ => hhint k]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      congr 1
      have ha_ne : hH.eigenvalues k - μ ≠ 0 := by
        have := hgap k; intro h0; rw [h0, abs_zero] at this; linarith
      have h2 : (fun η : ℝ => 2 * (hH.eigenvalues k - μ) / ((hH.eigenvalues k - μ) ^ 2 + η ^ 2)) =
          fun η : ℝ => 2 * cauchyKernel (hH.eigenvalues k - μ) η := by
        ext η; unfold cauchyKernel; ring
      rw [h2, intervalIntegral.integral_const_mul, integral_div_sq_add_sq _ T ha_ne]
      rfl
    have hdelta : (if x = y then (1 : ℂ) else 0) = ∑ k : V, U x k * star (U y k) := by
      have hUU : U * star U = (1 : Matrix V V ℂ) := by
        simp [U]
      have hxy := congrFun₂ hUU x y
      simpa [Matrix.mul_apply, Matrix.one_apply] using hxy.symm
    simp only [P_approx, hint_eq, hdelta, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast
    field_simp [hpi]
  have hP_tendsto : Filter.Tendsto P_approx Filter.atTop (nhds (fermiProj H μ x y)) := by
    have htarget : fermiProj H μ x y = ∑ k : V, U x k *
        ((((Set.Iic μ).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ)) * star (U y k) := by
      have h := hH.cfc_apply ((Set.Iic μ).indicator (1 : ℝ → ℝ)) x y
      exact h
    rw [htarget, show P_approx = fun T => ∑ k : V, U x k *
        (((1 / 2 - Real.arctan (T / (hH.eigenvalues k - μ)) / Real.pi : ℝ) : ℂ)) *
        star (U y k) from funext hP_approx_eq]
    have hterm_tend : ∀ k : V, Filter.Tendsto
        (fun T : ℝ => U x k *
          (((1 / 2 - Real.arctan (T / (hH.eigenvalues k - μ)) / Real.pi : ℝ) : ℂ)) *
          star (U y k)) Filter.atTop
        (nhds (U x k * ((((Set.Iic μ).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ)) *
          star (U y k))) := fun k => by
      refine (tendsto_const_nhds.mul ?_).mul tendsto_const_nhds
      refine Complex.continuous_ofReal.continuousAt.tendsto.comp ?_
      set a : ℝ := hH.eigenvalues k - μ with ha_def
      have ha_ne : a ≠ 0 := by
        have hgk := hgap k
        rw [← ha_def] at hgk
        intro h0; rw [h0, abs_zero] at hgk; linarith
      by_cases hk : hH.eigenvalues k ≤ μ
      · have ha_neg : a < 0 := lt_of_le_of_ne (sub_nonpos.mpr hk) ha_ne
        have hdiv : Filter.Tendsto (fun T : ℝ => T / a) Filter.atTop Filter.atBot := by
          simpa [div_eq_mul_inv] using
            Filter.Tendsto.atTop_mul_const_of_neg (inv_neg''.mpr ha_neg) Filter.tendsto_id
        have harctan : Filter.Tendsto (fun T : ℝ => Real.arctan (T / a)) Filter.atTop
            (nhds (-(Real.pi / 2))) :=
          (Real.tendsto_arctan_atBot.comp hdiv).mono_right nhdsWithin_le_nhds
        have hlim : Filter.Tendsto (fun T : ℝ => (1 / 2 : ℝ) - Real.arctan (T / a) / Real.pi)
            Filter.atTop (nhds ((1 / 2 : ℝ) - -(Real.pi / 2) / Real.pi)) :=
          tendsto_const_nhds.sub (harctan.div_const Real.pi)
        have hval : (1 / 2 : ℝ) - -(Real.pi / 2) / Real.pi =
            (Set.Iic μ).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) := by
          simp only [Set.indicator, Set.mem_Iic, hk, ite_true, Pi.one_apply]
          field_simp [Real.pi_ne_zero]; ring
        rwa [hval] at hlim
      · have ha_pos : 0 < a := sub_pos.mpr (lt_of_not_ge hk)
        have hdiv : Filter.Tendsto (fun T : ℝ => T / a) Filter.atTop Filter.atTop := by
          simpa [div_eq_mul_inv] using
            Filter.Tendsto.atTop_mul_const (inv_pos.mpr ha_pos) Filter.tendsto_id
        have harctan : Filter.Tendsto (fun T : ℝ => Real.arctan (T / a)) Filter.atTop
            (nhds (Real.pi / 2)) :=
          (Real.tendsto_arctan_atTop.comp hdiv).mono_right nhdsWithin_le_nhds
        have hlim : Filter.Tendsto (fun T : ℝ => (1 / 2 : ℝ) - Real.arctan (T / a) / Real.pi)
            Filter.atTop (nhds ((1 / 2 : ℝ) - (Real.pi / 2) / Real.pi)) :=
          tendsto_const_nhds.sub (harctan.div_const Real.pi)
        have hval : (1 / 2 : ℝ) - (Real.pi / 2) / Real.pi =
            (Set.Iic μ).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) := by
          simp only [Set.indicator, Set.mem_Iic, hk, ite_false]
          field_simp [Real.pi_ne_zero]; ring
        rwa [hval] at hlim
    have hsum_tend : ∀ s : Finset V, Filter.Tendsto
        (fun T : ℝ => ∑ k ∈ s, U x k *
          (((1 / 2 - Real.arctan (T / (hH.eigenvalues k - μ)) / Real.pi : ℝ) : ℂ)) *
          star (U y k)) Filter.atTop
        (nhds (∑ k ∈ s, U x k * ((((Set.Iic μ).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) : ℝ) : ℂ)) *
          star (U y k))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [tendsto_const_nhds]
      | insert k t hk ih =>
        simp_rw [Finset.sum_insert hk]
        exact (hterm_tend k).add ih
    exact hsum_tend Finset.univ
  set c : ℝ := Real.exp (α * dm.dist x y) - 1
  have hc_bound : ∀ T : ℝ, 0 ≤ T → ‖(c : ℂ) * P_approx T‖ ≤ 1 / 2 := by
    intro T hT
    have hdiag_zero : (c : ℂ) * ((1 / 2 : ℂ) * (if x = y then 1 else 0)) = 0 := by
      by_cases hxy : x = y
      · subst hxy; simp [c, dm.self_eq_zero]
      · simp [hxy]
    have hmul_eq : (c : ℂ) * P_approx T =
        -(1 / (2 * Real.pi) : ℂ) * ∫ η in (0 : ℝ)..T, ((c : ℂ) * f_int η) := by
      simp only [P_approx, mul_sub, hdiag_zero, zero_sub]
      rw [intervalIntegral.integral_const_mul]
      ring
    have hcf_eq : ∀ η : ℝ, (c : ℂ) * f_int η =
        (D * shiftedResolvent hH μ (-1) η * Dinv - shiftedResolvent hH μ (-1) η) x y +
        (D * shiftedResolvent hH μ 1 η * Dinv - shiftedResolvent hH μ 1 η) x y := fun η => by
      have hDM : ∀ M : Matrix V V ℂ, (D * M * Dinv - M) x y = (c : ℂ) * M x y := fun M => by
        simp only [Matrix.sub_apply, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal, φ,
          dm.self_eq_zero, mul_zero, Real.exp_zero, Complex.ofReal_one, mul_one, c,
          Complex.ofReal_sub]
        ring
      rw [hDM, hDM, ← mul_add]; rfl
    have hcf_norm : ∀ η ∈ Set.Ioc (0 : ℝ) T,
        ‖(c : ℂ) * f_int η‖ ≤ g / ((g / 2) ^ 2 + η ^ 2) := fun η _ => by
      rw [hcf_eq]
      have h1 := hdiff_bound (-1) η (by norm_num)
      have h2 := hdiff_bound 1 η (by norm_num)
      calc ‖(D * shiftedResolvent hH μ (-1) η * Dinv - shiftedResolvent hH μ (-1) η) x y +
            (D * shiftedResolvent hH μ 1 η * Dinv - shiftedResolvent hH μ 1 η) x y‖
          ≤ ‖(D * shiftedResolvent hH μ (-1) η * Dinv - shiftedResolvent hH μ (-1) η) x y‖ +
            ‖(D * shiftedResolvent hH μ 1 η * Dinv - shiftedResolvent hH μ 1 η) x y‖ :=
            norm_add_le _ _
        _ ≤ (g / 2) / ((g / 2) ^ 2 + η ^ 2) + (g / 2) / ((g / 2) ^ 2 + η ^ 2) := add_le_add h1 h2
        _ = g / ((g / 2) ^ 2 + η ^ 2) := by ring
    have hg_int : IntervalIntegrable (fun η : ℝ => g / ((g / 2) ^ 2 + η ^ 2))
        MeasureTheory.volume 0 T := by
      refine ContinuousOn.intervalIntegrable ?_
      refine continuousOn_const.div (continuous_const.add (continuous_pow 2)).continuousOn fun η _ => ?_
      have hg2 : 0 < (g / 2) ^ 2 := by positivity
      exact (add_pos_of_pos_of_nonneg hg2 (sq_nonneg η)).ne'
    have hint_norm : ‖∫ η in (0 : ℝ)..T, ((c : ℂ) * f_int η)‖ ≤
        ∫ η in (0 : ℝ)..T, g / ((g / 2) ^ 2 + η ^ 2) :=
      intervalIntegral.norm_integral_le_of_norm_le hT
        (Filter.Eventually.of_forall hcf_norm) hg_int
    have hrhs_int : ∫ η in (0 : ℝ)..T, g / ((g / 2) ^ 2 + η ^ 2) =
        2 * Real.arctan (T / (g / 2)) := by
      have h2 : (fun η : ℝ => g / ((g / 2) ^ 2 + η ^ 2)) =
          fun η : ℝ => 2 * cauchyKernel (g / 2) η := by
        ext η; unfold cauchyKernel; ring
      rw [h2, intervalIntegral.integral_const_mul, integral_div_sq_add_sq (g / 2) T (by positivity)]
      rfl
    have hcoeff_norm : ‖-(1 / (2 * Real.pi) : ℂ)‖ = 1 / (2 * Real.pi) := by
      rw [norm_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_one,
        ← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hmul_eq, norm_mul, hcoeff_norm]
    calc (1 / (2 * Real.pi)) * ‖∫ η in (0 : ℝ)..T, ((c : ℂ) * f_int η)‖
        ≤ (1 / (2 * Real.pi)) * (2 * Real.arctan (T / (g / 2))) := by
          rw [← hrhs_int]
          exact mul_le_mul_of_nonneg_left hint_norm (by positivity)
      _ = Real.arctan (T / (g / 2)) / Real.pi := by field_simp [Real.pi_ne_zero]
      _ ≤ (Real.pi / 2) / Real.pi :=
          div_le_div_of_nonneg_right (Real.arctan_lt_pi_div_two _).le Real.pi_pos.le
      _ = 1 / 2 := by field_simp [Real.pi_ne_zero]
  have hcP_le : ‖(c : ℂ) * fermiProj H μ x y‖ ≤ 1 / 2 := by
    have htend : Filter.Tendsto (fun T : ℝ => ‖(c : ℂ) * P_approx T‖) Filter.atTop
        (nhds ‖(c : ℂ) * fermiProj H μ x y‖) :=
      (tendsto_const_nhds.mul hP_tendsto).norm
    exact le_of_tendsto htend (Filter.eventually_ge_atTop (0 : ℝ) |>.mono hc_bound)
  have hP_entry_le1 : ‖fermiProj H μ x y‖ ≤ 1 := by
    have hP_norm : ‖fermiProj H μ‖ ≤ 1 := by
      have hPh := (fermiProj_isOrthogonalProj H hH μ).1
      rw [hPh.l2_opNorm_eq_norm_eigenvalues]
      refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
      have hP2 : fermiProj H μ * fermiProj H μ = fermiProj H μ :=
        (fermiProj_isOrthogonalProj H hH μ).2
      have hv : fermiProj H μ *ᵥ (hPh.eigenvectorBasis i).ofLp =
          (hPh.eigenvalues i : ℂ) • (hPh.eigenvectorBasis i).ofLp := by
        simpa [Complex.real_smul] using hPh.mulVec_eigenvectorBasis i
      have hv_ne : (hPh.eigenvectorBasis i).ofLp ≠ 0 := fun h0 => by
        have := hPh.eigenvectorBasis.norm_eq_one i
        rw [show hPh.eigenvectorBasis i = 0 from WithLp.ofLp_injective 2 h0, norm_zero] at this
        exact zero_ne_one this
      have hv2 : (fermiProj H μ * fermiProj H μ) *ᵥ (hPh.eigenvectorBasis i).ofLp =
          ((hPh.eigenvalues i ^ 2 : ℝ) : ℂ) • (hPh.eigenvectorBasis i).ofLp := by
        rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul,
          ← Complex.ofReal_mul, ← sq]
      rw [hP2, hv] at hv2
      have hlam_eq : (hPh.eigenvalues i : ℂ) = ((hPh.eigenvalues i ^ 2 : ℝ) : ℂ) := by
        have hsub : ((hPh.eigenvalues i : ℂ) - ((hPh.eigenvalues i ^ 2 : ℝ) : ℂ)) •
            (hPh.eigenvectorBasis i).ofLp = 0 := by
          rw [sub_smul, sub_eq_zero]
          exact hv2
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)
      have hlam_sq : hPh.eigenvalues i = hPh.eigenvalues i ^ 2 := by exact_mod_cast hlam_eq
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    exact (norm_entry_le_l2_opNorm (fermiProj H μ) x y).trans hP_norm
  have hexp_mul : Real.exp (α * dm.dist x y) * ‖fermiProj H μ x y‖ ≤ 3 / 2 := by
    have hsplit : ((Real.exp (α * dm.dist x y) : ℝ) : ℂ) * fermiProj H μ x y =
        (c : ℂ) * fermiProj H μ x y + fermiProj H μ x y := by
      simp only [c, Complex.ofReal_sub, Complex.ofReal_one]; ring
    have hnorm : Real.exp (α * dm.dist x y) * ‖fermiProj H μ x y‖ =
        ‖((Real.exp (α * dm.dist x y) : ℝ) : ℂ) * fermiProj H μ x y‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [hnorm, hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hexp_pos : 0 < Real.exp (-α * dm.dist x y) := Real.exp_pos _
  have hcancel : Real.exp (-α * dm.dist x y) * (Real.exp (α * dm.dist x y) * ‖fermiProj H μ x y‖) =
      ‖fermiProj H μ x y‖ := by
    rw [← mul_assoc, ← Real.exp_add]
    have : -α * dm.dist x y + α * dm.dist x y = 0 := by ring
    rw [this, Real.exp_zero, one_mul]
  calc ‖fermiProj H μ x y‖
      = Real.exp (-α * dm.dist x y) * (Real.exp (α * dm.dist x y) * ‖fermiProj H μ x y‖) :=
        hcancel.symm
    _ ≤ Real.exp (-α * dm.dist x y) * (3 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hexp_mul hexp_pos.le
    _ = (3 / 2 : ℝ) * Real.exp (-α * dm.dist x y) := mul_comm _ _

theorem combesThomas_fermiProj_decay
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (H : Matrix V V ℂ) (hH : H.IsHermitian)
    (μ g R M_hop α : ℝ)
    (hg : 0 < g) (hα : 0 ≤ α)
    (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : V, R < dm.dist x y → H x y = 0)
    (hhop : ∀ x : V, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (hα_small : (Real.exp (α * R) - 1) * M_hop ≤ g / 4)
    (x y : V) :
    ‖fermiProj H μ x y‖ ≤ (3 / 2 : ℝ) * Real.exp (-α * dm.dist x y) :=
  combesThomas_fermiProj_decay_aux dm H hH μ g R M_hop α hg hα hgap hrange hhop hα_small x y

theorem combesThomas_fermiProj_decay_explicit
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (H : Matrix V V ℂ) (hH : H.IsHermitian)
    (μ g R M_hop : ℝ)
    (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop)
    (hgap : ∀ i : V, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : V, R < dm.dist x y → H x y = 0)
    (hhop : ∀ x : V, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop) :
    0 < combesThomasDecayRate R M_hop g ∧
    ∀ x y : V,
      ‖fermiProj H μ x y‖ ≤
        (3 / 2 : ℝ) * Real.exp (-(combesThomasDecayRate R M_hop g) * dm.dist x y) := by
  have hα_pos : 0 < combesThomasDecayRate R M_hop g := combesThomasDecayRate_pos hR hM hg
  refine ⟨hα_pos, fun x y => ?_⟩
  have hα_small : (Real.exp (combesThomasDecayRate R M_hop g * R) - 1) * M_hop ≤ g / 4 := by
    unfold combesThomasDecayRate
    rw [div_mul_cancel₀ _ hR.ne', Real.exp_log (by positivity)]
    have heq : (1 + g / (4 * M_hop) - 1) * M_hop = g / 4 := by
      field_simp [hM.ne']; ring
    linarith
  exact combesThomas_fermiProj_decay dm H hH μ g R M_hop (combesThomasDecayRate R M_hop g)
    hg hα_pos.le hgap hrange hhop hα_small x y

end CombesThomasDecay

section BoxAreaLaw

def innerBoundary {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (A : Finset V) : Finset V := by
  classical
  exact A.filter fun u => ∃ v ∈ Aᶜ, adj u v

theorem fermiTraceFunctional_area_law_of_decay
    {V : Type*} [Fintype V] [DecidableEq V]
    (dm : SiteMetric V) (adj : V → V → Prop)
    (P : Matrix V V ℂ) (hP : IsOrthogonalProj P) (A : Finset V)
    (C₀ α K : ℝ) (hC₀ : 0 ≤ C₀) (hα : 0 ≤ α)
    (hdecay : ∀ x y : V, ‖P x y‖ ≤ C₀ * Real.exp (-α * dm.dist x y))
    (hcross : ∀ x ∈ A, ∀ y ∈ Aᶜ,
      ∃ u ∈ innerBoundary adj A, dm.dist x u + dm.dist u y ≤ dm.dist x y)
    (hsum : ∀ u : V, ∑ z : V, Real.exp (-α * dm.dist u z) ≤ K) :
    fermiTraceFunctional P A ≤
      2 * Real.log 2 * C₀ * K ^ 2 * ((innerBoundary adj A).card : ℝ) := by
  have hbilat := (fermiTraceFunctional_bilateral_bounds P hP A).2
  have hlog2_nn : 0 ≤ 2 * Real.log 2 := by positivity
  have hK_nn : ∀ u : V, 0 ≤ K := fun u =>
    le_trans (Finset.sum_nonneg fun z _ => (Real.exp_pos _).le) (hsum u)
  have hpair : ∀ x ∈ A, ∀ y ∈ Aᶜ,
      Real.exp (-α * dm.dist x y) ≤
        ∑ u ∈ innerBoundary adj A,
          Real.exp (-α * dm.dist u x) * Real.exp (-α * dm.dist u y) := by
    intro x hx y hy
    obtain ⟨u, hu, htri⟩ := hcross x hx y hy
    have hexp_le : Real.exp (-α * dm.dist x y) ≤
        Real.exp (-α * dm.dist u x) * Real.exp (-α * dm.dist u y) := by
      rw [← Real.exp_add, dm.symm u x]
      apply Real.exp_le_exp.mpr
      have : -α * dm.dist x u + -α * dm.dist u y = -α * (dm.dist x u + dm.dist u y) := by ring
      rw [this]
      nlinarith
    exact hexp_le.trans (Finset.single_le_sum
      (fun w _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hu)
  have hsum_cut : ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ ≤
      C₀ * K ^ 2 * ((innerBoundary adj A).card : ℝ) := by
    calc ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖
        ≤ ∑ x ∈ A, ∑ y ∈ Aᶜ, C₀ * Real.exp (-α * dm.dist x y) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hdecay x y
      _ = C₀ * ∑ x ∈ A, ∑ y ∈ Aᶜ, Real.exp (-α * dm.dist x y) := by
          simp_rw [← Finset.mul_sum]
      _ ≤ C₀ * ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ u ∈ innerBoundary adj A,
            Real.exp (-α * dm.dist u x) * Real.exp (-α * dm.dist u y) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => hpair x hx y hy) hC₀
      _ = C₀ * ∑ u ∈ innerBoundary adj A,
            (∑ x ∈ A, Real.exp (-α * dm.dist u x)) *
            (∑ y ∈ Aᶜ, Real.exp (-α * dm.dist u y)) := by
          congr 1
          calc ∑ x ∈ A, ∑ y ∈ Aᶜ, ∑ u ∈ innerBoundary adj A,
                  Real.exp (-α * dm.dist u x) * Real.exp (-α * dm.dist u y)
              = ∑ x ∈ A, ∑ u ∈ innerBoundary adj A, ∑ y ∈ Aᶜ,
                  Real.exp (-α * dm.dist u x) * Real.exp (-α * dm.dist u y) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
            _ = ∑ u ∈ innerBoundary adj A, ∑ x ∈ A, ∑ y ∈ Aᶜ,
                  Real.exp (-α * dm.dist u x) * Real.exp (-α * dm.dist u y) :=
                Finset.sum_comm
            _ = ∑ u ∈ innerBoundary adj A,
                  (∑ x ∈ A, Real.exp (-α * dm.dist u x)) *
                  (∑ y ∈ Aᶜ, Real.exp (-α * dm.dist u y)) := by
                refine Finset.sum_congr rfl fun u _ => ?_
                simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ C₀ * ∑ u ∈ innerBoundary adj A, K ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun u _ => ?_) hC₀
          have hA : ∑ x ∈ A, Real.exp (-α * dm.dist u x) ≤ K :=
            (Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le).trans (hsum u)
          have hAc : ∑ y ∈ Aᶜ, Real.exp (-α * dm.dist u y) ≤ K :=
            (Finset.sum_le_univ_sum_of_nonneg fun z => (Real.exp_pos _).le).trans (hsum u)
          rw [sq]
          exact mul_le_mul hA hAc
            (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le) (hK_nn u)
      _ = C₀ * K ^ 2 * ((innerBoundary adj A).card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  calc fermiTraceFunctional P A
      ≤ 2 * Real.log 2 * ∑ x ∈ A, ∑ y ∈ Aᶜ, ‖P x y‖ := hbilat
    _ ≤ 2 * Real.log 2 * (C₀ * K ^ 2 * ((innerBoundary adj A).card : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_cut hlog2_nn
    _ = 2 * Real.log 2 * C₀ * K ^ 2 * ((innerBoundary adj A).card : ℝ) := by ring

abbrev Box {d : ℕ} (L : Fin d → ℕ) :=
  ∀ k : Fin d, Fin (L k)

def boxDist {d : ℕ} (L : Fin d → ℕ) : SiteMetric (Box L) where
  dist := fun x y => ∑ k : Fin d, |((x k).val : ℝ) - ((y k).val : ℝ)|
  nonneg := fun x y => Finset.sum_nonneg fun k _ => abs_nonneg _
  self_eq_zero := fun x => Finset.sum_eq_zero fun k _ => by simp
  symm := fun x y => Finset.sum_congr rfl fun k _ => abs_sub_comm _ _
  triangle := fun x y z => by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ => abs_sub_le _ _ _

def boxAdj {d : ℕ} (L : Fin d → ℕ) (x y : Box L) : Prop :=
  (boxDist L).dist x y = 1

def oneDimExpSumBound (α : ℝ) : ℝ :=
  (1 + Real.exp (-α)) / (1 - Real.exp (-α))

def boxAreaLawConst (d : ℕ) (R M_hop g : ℝ) : ℝ :=
  3 * Real.log 2 * (oneDimExpSumBound (combesThomasDecayRate R M_hop g)) ^ (2 * d)

theorem oneDimExpSumBound_pos {α : ℝ} (hα : 0 < α) :
    0 < oneDimExpSumBound α := by
  unfold oneDimExpSumBound
  have hlt : Real.exp (-α) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  exact div_pos (by positivity) (sub_pos.mpr hlt)

theorem boxAreaLawConst_pos (d : ℕ) {R M_hop g : ℝ}
    (hR : 0 < R) (hM : 0 < M_hop) (hg : 0 < g) :
    0 < boxAreaLawConst d R M_hop g := by
  unfold boxAreaLawConst
  have hα : 0 < combesThomasDecayRate R M_hop g := combesThomasDecayRate_pos hR hM hg
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hb : 0 < oneDimExpSumBound (combesThomasDecayRate R M_hop g) :=
    oneDimExpSumBound_pos hα
  positivity

private def boxDistNat {d : ℕ} (L : Fin d → ℕ) (x y : Box L) : ℕ :=
  ∑ k : Fin d, if (x k).val ≤ (y k).val then (y k).val - (x k).val else (x k).val - (y k).val

private lemma cast_boxDistNat {d : ℕ} (L : Fin d → ℕ) (x y : Box L) :
    ((boxDistNat L x y : ℕ) : ℝ) = (boxDist L).dist x y := by
  unfold boxDistNat boxDist
  simp only [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · have hlt : (y k).val ≤ (x k).val := le_of_not_ge h
    rw [Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]

theorem box_boundary_crossing {d : ℕ} (L : Fin d → ℕ) (A : Finset (Box L))
    {x y : Box L} (hx : x ∈ A) (hy : y ∈ Aᶜ) :
    ∃ u ∈ innerBoundary (boxAdj L) A,
      (boxDist L).dist x u + (boxDist L).dist u y ≤ (boxDist L).dist x y := by
  classical
  have hind : ∀ n : ℕ, ∀ x : Box L, x ∈ A → boxDistNat L x y = n →
      ∃ u ∈ innerBoundary (boxAdj L) A,
        (boxDist L).dist x u + (boxDist L).dist u y ≤ (boxDist L).dist x y := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx hdist
      have hne : x ≠ y := fun h => (Finset.mem_compl.mp hy) (h ▸ hx)
      have hex_k : ∃ k : Fin d, (x k).val ≠ (y k).val := by
        by_contra hall
        push Not at hall
        exact hne (funext fun k => Fin.ext (hall k))
      obtain ⟨k₀, hk₀⟩ := hex_k
      let nextCoord : Fin (L k₀) :=
        if hlt : (x k₀).val < (y k₀).val then
          ⟨(x k₀).val + 1, lt_of_le_of_lt hlt (y k₀).isLt⟩
        else
          ⟨(x k₀).val - 1, lt_of_le_of_lt (Nat.sub_le _ _) (x k₀).isLt⟩
      let x' : Box L := Function.update x k₀ nextCoord
      have hstep : boxDistNat L x x' = 1 := by
        unfold boxDistNat
        have hterm : ∀ k : Fin d,
            (if (x k).val ≤ (x' k).val then (x' k).val - (x k).val
              else (x k).val - (x' k).val) = if k = k₀ then 1 else 0 := fun k => by
          by_cases hk : k = k₀
          · subst hk
            simp only [x', Function.update_self, ite_true]
            by_cases hlt : (x k).val < (y k).val
            · have hnc : nextCoord.val = (x k).val + 1 := by simp [nextCoord, hlt]
              rw [hnc]; split_ifs <;> omega
            · have hnc : nextCoord.val = (x k).val - 1 := by simp [nextCoord, hlt]
              rw [hnc]; split_ifs <;> omega
          · simp [x', hk]
        simp_rw [hterm]
        simp
      have hdec : boxDistNat L x' y + 1 = boxDistNat L x y := by
        unfold boxDistNat
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]
        have hrest :
            ∑ k ∈ Finset.univ.erase k₀,
              (if (x' k).val ≤ (y k).val then (y k).val - (x' k).val else (x' k).val - (y k).val) =
            ∑ k ∈ Finset.univ.erase k₀,
              (if (x k).val ≤ (y k).val then (y k).val - (x k).val else (x k).val - (y k).val) :=
          Finset.sum_congr rfl fun k hk => by
            simp [x', Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest]
        have hk0_dec :
            (if (x' k₀).val ≤ (y k₀).val then (y k₀).val - (x' k₀).val else (x' k₀).val - (y k₀).val) + 1 =
            (if (x k₀).val ≤ (y k₀).val then (y k₀).val - (x k₀).val else (x k₀).val - (y k₀).val) := by
          simp only [x', Function.update_self]
          by_cases hlt : (x k₀).val < (y k₀).val
          · have hnc : nextCoord.val = (x k₀).val + 1 := by simp [nextCoord, hlt]
            rw [hnc]; split_ifs <;> omega
          · have hnc : nextCoord.val = (x k₀).val - 1 := by simp [nextCoord, hlt]
            rw [hnc]; split_ifs <;> omega
        omega
      have hadj : boxAdj L x x' := by
        unfold boxAdj
        rw [← cast_boxDistNat, hstep, Nat.cast_one]
      by_cases hx' : x' ∈ A
      · have hlt_n : boxDistNat L x' y < n := by omega
        obtain ⟨u, hu, htri⟩ := ih (boxDistNat L x' y) hlt_n x' hx' rfl
        refine ⟨u, hu, ?_⟩
        have h1 : (boxDist L).dist x x' = 1 := hadj
        have h2 : (boxDist L).dist x' y + 1 = (boxDist L).dist x y := by
          rw [← cast_boxDistNat, ← cast_boxDistNat]
          exact_mod_cast hdec
        linarith [(boxDist L).triangle x x' u]
      · refine ⟨x, ?_, ?_⟩
        · unfold innerBoundary
          exact Finset.mem_filter.mpr ⟨hx, x', Finset.mem_compl.mpr hx', hadj⟩
        · rw [(boxDist L).self_eq_zero, zero_add]
  exact hind (boxDistNat L x y) x hx rfl

private lemma oneDim_exp_sum_le (m : ℕ) {α : ℝ} (hα : 0 < α) (u : Fin m) :
    ∑ j : Fin m, Real.exp (-α * |(u.val : ℝ) - (j.val : ℝ)|) ≤ oneDimExpSumBound α := by
  set r : ℝ := Real.exp (-α)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hgeom : ∀ n : ℕ, ∑ k ∈ Finset.range n, r * r ^ k ≤ r / (1 - r) := fun n => by
    rw [← Finset.mul_sum, geom_sum_eq hr_lt1.ne]
    have hpow : 0 ≤ r ^ n := pow_nonneg hr_pos.le n
    have hle : (r ^ n - 1) / (r - 1) ≤ 1 / (1 - r) := by
      have h1 : (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) := by
        have hne : r - 1 ≠ 0 := by linarith
        have hne' : 1 - r ≠ 0 := h1r_pos.ne'
        field_simp [hne, hne']; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) h1r_pos.le
    calc r * ((r ^ n - 1) / (r - 1)) ≤ r * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left hle hr_pos.le
      _ = r / (1 - r) := by ring
  have hexp_succ : ∀ k : ℕ, Real.exp (-α * ((k + 1 : ℕ) : ℝ)) = r * r ^ k := fun k => by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, Real.exp_add, mul_comm (-α) (k : ℝ),
      Real.exp_natCast_mul]
    simp only [r]; ring
  have hterm : ∀ j : Fin m, Real.exp (-α * |(u.val : ℝ) - (j.val : ℝ)|) =
      if j.val = u.val then 1
      else if j.val < u.val then r * r ^ (u.val - j.val - 1)
      else r * r ^ (j.val - u.val - 1) := fun j => by
    by_cases heq : j.val = u.val
    · simp [heq]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h heq)]
      by_cases hlt : j.val < u.val
      · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h)]
        have habs : |(u.val : ℝ) - (j.val : ℝ)| = ((u.val - j.val : ℕ) : ℝ) := by
          rw [Nat.cast_sub hlt.le, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
        have hsucc : u.val - j.val = (u.val - j.val - 1) + 1 := by omega
        conv_lhs => rw [habs, hsucc, hexp_succ]
      · rw [ite_eq_right_iff.mpr (fun h => absurd h hlt)]
        have hgt : u.val < j.val := by omega
        have habs : |(u.val : ℝ) - (j.val : ℝ)| = ((j.val - u.val : ℕ) : ℝ) := by
          rw [Nat.cast_sub hgt.le, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hgt.le))]
        have hsucc : j.val - u.val = (j.val - u.val - 1) + 1 := by omega
        conv_lhs => rw [habs, hsucc, hexp_succ]
  have hsplit : ∑ j : Fin m, Real.exp (-α * |(u.val : ℝ) - (j.val : ℝ)|) =
      1 + (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < u.val), r * r ^ (u.val - j.val - 1)) +
      (∑ j ∈ Finset.univ.filter (fun j : Fin m => u.val < j.val), r * r ^ (j.val - u.val - 1)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
    have hu0 : Real.exp (-α * |(u.val : ℝ) - (u.val : ℝ)|) = 1 := by simp
    rw [hu0]
    have hpart : Finset.univ.erase u =
        (Finset.univ.filter fun j : Fin m => j.val < u.val) ∪
        (Finset.univ.filter fun j : Fin m => u.val < j.val) := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and, ne_eq, Fin.ext_iff]
      omega
    have hdisj : Disjoint (Finset.univ.filter fun j : Fin m => j.val < u.val)
        (Finset.univ.filter fun j : Fin m => u.val < j.val) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2
      omega
    rw [hpart, Finset.sum_union hdisj, ← add_assoc]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : j.val < u.val := (Finset.mem_filter.mp hj).2
      rw [hterm j, ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (fun h => absurd hlt h)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hgt : u.val < j.val := (Finset.mem_filter.mp hj).2
      rw [hterm j, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
  have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < u.val),
      r * r ^ (u.val - j.val - 1) ≤ r / (1 - r) := by
    have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin m => j.val < u.val),
        ∀ b ∈ Finset.univ.filter (fun j : Fin m => j.val < u.val),
        u.val - a.val - 1 = u.val - b.val - 1 → a = b := by
      intro a ha b hb hab
      have ha' : a.val < u.val := (Finset.mem_filter.mp ha).2
      have hb' : b.val < u.val := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have hmaps : Finset.image (fun j : Fin m => u.val - j.val - 1)
        (Finset.univ.filter fun j : Fin m => j.val < u.val) ⊆ Finset.range u.val := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hlt : j.val < u.val := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < u.val), r * r ^ (u.val - j.val - 1)
        = ∑ k ∈ Finset.image (fun j : Fin m => u.val - j.val - 1)
            (Finset.univ.filter fun j : Fin m => j.val < u.val), r * r ^ k :=
          (Finset.sum_image (f := fun k => r * r ^ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range u.val, r * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
      _ ≤ r / (1 - r) := hgeom u.val
  have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin m => u.val < j.val),
      r * r ^ (j.val - u.val - 1) ≤ r / (1 - r) := by
    have hinj : ∀ a ∈ Finset.univ.filter (fun j : Fin m => u.val < j.val),
        ∀ b ∈ Finset.univ.filter (fun j : Fin m => u.val < j.val),
        a.val - u.val - 1 = b.val - u.val - 1 → a = b := by
      intro a ha b hb hab
      have ha' : u.val < a.val := (Finset.mem_filter.mp ha).2
      have hb' : u.val < b.val := (Finset.mem_filter.mp hb).2
      exact Fin.ext (by omega)
    have hmaps : Finset.image (fun j : Fin m => j.val - u.val - 1)
        (Finset.univ.filter fun j : Fin m => u.val < j.val) ⊆ Finset.range m := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨j, hj, rfl⟩ := hk
      have hgt : u.val < j.val := (Finset.mem_filter.mp hj).2
      rw [Finset.mem_range]; have := j.isLt; omega
    calc ∑ j ∈ Finset.univ.filter (fun j : Fin m => u.val < j.val), r * r ^ (j.val - u.val - 1)
        = ∑ k ∈ Finset.image (fun j : Fin m => j.val - u.val - 1)
            (Finset.univ.filter fun j : Fin m => u.val < j.val), r * r ^ k :=
          (Finset.sum_image (f := fun k => r * r ^ k) hinj).symm
      _ ≤ ∑ k ∈ Finset.range m, r * r ^ k :=
          Finset.sum_le_sum_of_subset_of_nonneg hmaps fun _ _ _ => by positivity
      _ ≤ r / (1 - r) := hgeom m
  rw [hsplit]
  have heq : 1 + r / (1 - r) + r / (1 - r) = oneDimExpSumBound α := by
    change 1 + r / (1 - r) + r / (1 - r) = (1 + r) / (1 - r)
    field_simp [h1r_pos.ne']
    ring
  linarith

theorem box_exp_sum_le {d : ℕ} (L : Fin d → ℕ) {α : ℝ} (hα : 0 < α) (u : Box L) :
    ∑ z : Box L, Real.exp (-α * (boxDist L).dist u z) ≤ oneDimExpSumBound α ^ d := by
  let g : (k : Fin d) → Fin (L k) → ℝ :=
    fun k j => Real.exp (-α * |((u k).val : ℝ) - (j.val : ℝ)|)
  have hsplit : ∀ z : Box L, Real.exp (-α * (boxDist L).dist u z) = ∏ k : Fin d, g k (z k) :=
    fun z => by
      simp only [boxDist, g, Finset.mul_sum, Real.exp_sum]
  have hprod : (∑ z : Box L, ∏ k : Fin d, g k (z k)) = ∏ k : Fin d, ∑ j : Fin (L k), g k j :=
    (Fintype.prod_sum g).symm
  rw [Finset.sum_congr rfl fun z _ => hsplit z, hprod]
  calc ∏ k : Fin d, ∑ j : Fin (L k), g k j
      ≤ ∏ _k : Fin d, oneDimExpSumBound α :=
        Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le)
          fun k _ => oneDim_exp_sum_le (L k) hα (u k)
    _ = oneDimExpSumBound α ^ d := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem gapped_free_fermion_box_area_law
    {d : ℕ} (L : Fin d → ℕ)
    (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian)
    (μ g R M_hop : ℝ)
    (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop)
    (hgap : ∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|)
    (hrange : ∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0)
    (hhop : ∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop)
    (A : Finset (Box L)) :
    fermiTraceFunctional (fermiProj H μ) A ≤
      boxAreaLawConst d R M_hop g * ((innerBoundary (boxAdj L) A).card : ℝ) := by
  obtain ⟨hα_pos, hdecay⟩ :=
    combesThomas_fermiProj_decay_explicit (boxDist L) H hH μ g R M_hop hg hR hM hgap hrange hhop
  have harea := fermiTraceFunctional_area_law_of_decay (boxDist L) (boxAdj L) (fermiProj H μ)
    (fermiProj_isOrthogonalProj H hH μ) A (3 / 2) (combesThomasDecayRate R M_hop g)
    (oneDimExpSumBound (combesThomasDecayRate R M_hop g) ^ d)
    (by norm_num) hα_pos.le hdecay
    (fun x hx y hy => box_boundary_crossing L A hx hy)
    (fun u => box_exp_sum_le L hα_pos u)
  have hconst : 2 * Real.log 2 * (3 / 2) *
      (oneDimExpSumBound (combesThomasDecayRate R M_hop g) ^ d) ^ 2 =
      boxAreaLawConst d R M_hop g := by
    unfold boxAreaLawConst
    rw [← pow_mul, mul_comm d 2]
    ring
  rwa [hconst] at harea

theorem gapped_free_fermion_box_area_law_uniform
    (d : ℕ) (g R M_hop : ℝ) (hg : 0 < g) (hR : 0 < R) (hM : 0 < M_hop) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : Fin d → ℕ) (H : Matrix (Box L) (Box L) ℂ) (hH : H.IsHermitian) (μ : ℝ),
        (∀ i : Box L, g / 2 ≤ |hH.eigenvalues i - μ|) →
        (∀ x y : Box L, R < (boxDist L).dist x y → H x y = 0) →
        (∀ x : Box L, ∑ y ∈ Finset.univ.erase x, ‖H x y‖ ≤ M_hop) →
        ∀ A : Finset (Box L),
          fermiTraceFunctional (fermiProj H μ) A ≤
            C * ((innerBoundary (boxAdj L) A).card : ℝ) :=
  ⟨boxAreaLawConst d R M_hop g, boxAreaLawConst_pos d hR hM hg,
    fun L H hH μ hgap hrange hhop A =>
      gapped_free_fermion_box_area_law L H hH μ g R M_hop hg hR hM hgap hrange hhop A⟩

end BoxAreaLaw

section ConcreteGappedWitnesses

def chainDist (n : ℕ) : SiteMetric (Fin n) where
  dist := fun i j => |(i.val : ℝ) - (j.val : ℝ)|
  nonneg := fun _ _ => abs_nonneg _
  self_eq_zero := fun _ => by simp
  symm := fun _ _ => abs_sub_comm _ _
  triangle := fun _ _ _ => abs_sub_le _ _ _

def chainAdj (n : ℕ) (i j : Fin n) : Prop :=
  (chainDist n).dist i j = 1

private lemma sum_norm_le_of_unique_nonzero {ι : Type*} [Fintype ι] (f : ι → ℂ) {c : ℝ}
    (hc : 0 ≤ c) (hbound : ∀ i, ‖f i‖ ≤ c) (huniq : ∀ i j, f i ≠ 0 → f j ≠ 0 → i = j) :
    ∑ i : ι, ‖f i‖ ≤ c := by
  by_cases hex : ∃ i, f i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hex
    have hzero : ∀ i ∈ (Finset.univ : Finset ι), i ≠ i₀ → ‖f i‖ = 0 := fun i _ hne => by
      by_contra hnz
      exact hne (huniq i i₀ (fun h => hnz (by rw [h, norm_zero])) hi₀)
    rw [Finset.sum_eq_single i₀ hzero (fun h => absurd (Finset.mem_univ i₀) h)]
    exact hbound i₀
  · push Not at hex
    have hsum : ∑ i : ι, ‖f i‖ = 0 := Finset.sum_eq_zero fun i _ => by rw [hex i, norm_zero]
    linarith

private lemma toEuclideanLin_eigenvectorBasis {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (i : V) :
    Matrix.toEuclideanLin H (hH.eigenvectorBasis i) =
      (hH.eigenvalues i : ℂ) • hH.eigenvectorBasis i := by
  apply WithLp.ofLp_injective
  have hmv := hH.mulVec_eigenvectorBasis i
  ext j
  have hj := congrFun hmv j
  simpa only [ofLp_toEuclideanLin, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul] using hj

private lemma abs_eigenvalue_ge_of_decomp {V : Type*} [Fintype V] [DecidableEq V]
    {H D S : Matrix V V ℂ} (hH : H.IsHermitian) (hDecomp : H = D + S) {a b : ℝ}
    (hD : ∀ u : EuclideanSpace ℂ V, a * ‖u‖ ≤ ‖Matrix.toEuclideanLin D u‖)
    (hS : ∀ u : EuclideanSpace ℂ V, ‖Matrix.toEuclideanLin S u‖ ≤ b * ‖u‖)
    (i : V) : a - b ≤ |hH.eigenvalues i| := by
  set u : EuclideanSpace ℂ V := hH.eigenvectorBasis i
  have hu_norm : ‖u‖ = 1 := hH.eigenvectorBasis.orthonormal.1 i
  have hHu : Matrix.toEuclideanLin H u = (hH.eigenvalues i : ℂ) • u :=
    toEuclideanLin_eigenvectorBasis hH i
  have hH_norm : ‖Matrix.toEuclideanLin H u‖ = |hH.eigenvalues i| := by
    rw [hHu, norm_smul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
  have hsplit : Matrix.toEuclideanLin H u =
      Matrix.toEuclideanLin D u + Matrix.toEuclideanLin S u := by
    rw [hDecomp, map_add, LinearMap.add_apply]
  have hD_le : ‖Matrix.toEuclideanLin D u‖ ≤
      ‖Matrix.toEuclideanLin H u‖ + ‖Matrix.toEuclideanLin S u‖ := by
    have hsub : Matrix.toEuclideanLin D u =
        Matrix.toEuclideanLin H u - Matrix.toEuclideanLin S u := by
      rw [hsplit]; abel
    rw [hsub]
    exact norm_sub_le _ _
  have ha := hD u
  have hb := hS u
  rw [hu_norm, mul_one] at ha hb
  linarith

private lemma ham_mul_fermiProj_comm {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (μ : ℝ) :
    H * fermiProj H μ = fermiProj H μ * H := by
  unfold fermiProj
  rw [hH.mul_cfc, hH.cfc_mul]
  congr 1
  ext x
  exact mul_comm x _

private lemma re_inner_ham_eq_sum_eigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ V) :
    (inner ℂ v (Matrix.toEuclideanLin H v)).re =
      ∑ k : V, (Complex.normSq (inner ℂ (hH.eigenvectorBasis k) v)) * hH.eigenvalues k := by
  set b := hH.eigenvectorBasis
  have hv : ∑ k : V, (inner ℂ (b k) v) • b k = v := b.sum_repr' v
  have hHv : Matrix.toEuclideanLin H v =
      ∑ k : V, ((inner ℂ (b k) v) * (hH.eigenvalues k : ℂ)) • b k := by
    conv_lhs => rw [← hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_smul, toEuclideanLin_eigenvectorBasis hH k, smul_smul]
  have hinner : inner ℂ v (Matrix.toEuclideanLin H v) =
      ∑ k : V, star (inner ℂ (b k) v) * ((inner ℂ (b k) v) * (hH.eigenvalues k : ℂ)) := by
    calc inner ℂ v (Matrix.toEuclideanLin H v)
        = inner ℂ (∑ k : V, (inner ℂ (b k) v) • b k) (Matrix.toEuclideanLin H v) := by rw [hv]
      _ = inner ℂ (∑ k : V, (inner ℂ (b k) v) • b k)
            (∑ k : V, ((inner ℂ (b k) v) * (hH.eigenvalues k : ℂ)) • b k) := by rw [hHv]
      _ = ∑ k : V, star (inner ℂ (b k) v) * ((inner ℂ (b k) v) * (hH.eigenvalues k : ℂ)) := by
          rw [sum_inner]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [inner_sum]
          have horth : ∀ l : V, inner ℂ ((inner ℂ (b k) v) • b k)
              (((inner ℂ (b l) v) * (hH.eigenvalues l : ℂ)) • b l) =
              if k = l then star (inner ℂ (b k) v) * ((inner ℂ (b k) v) * (hH.eigenvalues k : ℂ))
              else 0 := fun l => by
            rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp b.orthonormal k l]
            by_cases hkl : k = l
            · subst hkl; simp only [ite_true, mul_one]; rfl
            · simp [hkl]
          simp_rw [horth]
          simp
  rw [hinner, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_apply]
  ring

private lemma re_inner_ham_le_zero_of_fermiProj_fix {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ V)
    (hv : Matrix.toEuclideanLin (fermiProj H 0) v = v) :
    (inner ℂ v (Matrix.toEuclideanLin H v)).re ≤ 0 := by
  rw [re_inner_ham_eq_sum_eigenvalues hH v]
  refine Finset.sum_nonpos fun k _ => ?_
  by_cases hk : hH.eigenvalues k ≤ 0
  · exact mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) hk
  · have hbk : Matrix.toEuclideanLin H (hH.eigenvectorBasis k) =
        (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k :=
      toEuclideanLin_eigenvectorBasis hH k
    have hPbk : Matrix.toEuclideanLin (fermiProj H 0) (hH.eigenvectorBasis k) = 0 := by
      have h1 : Matrix.toEuclideanLin (cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) H)
          (hH.eigenvectorBasis k) =
          ((((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k)) : ℝ) : ℂ) •
            hH.eigenvectorBasis k :=
        hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hbk
      have hind : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) = 0 :=
        Set.indicator_of_notMem hk _
      rw [hind] at h1
      simpa only [fermiProj, Complex.ofReal_zero, zero_smul] using h1
    have hPh : (fermiProj H 0)ᴴ = fermiProj H 0 := (fermiProj_isOrthogonalProj H hH 0).1
    have hc0 : inner ℂ (hH.eigenvectorBasis k) v = 0 := by
      calc inner ℂ (hH.eigenvectorBasis k) v
          = inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanLin (fermiProj H 0) v) := by
            rw [hv]
        _ = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0)ᴴ (hH.eigenvectorBasis k)) v :=
            (inner_toEuclideanLin_conjTranspose (fermiProj H 0) (hH.eigenvectorBasis k) v).symm
        _ = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0) (hH.eigenvectorBasis k)) v := by
            rw [hPh]
        _ = 0 := by rw [hPbk, inner_zero_left]
    rw [hc0, map_zero, zero_mul]

private lemma re_inner_ham_nonneg_of_fermiProj_zero {V : Type*} [Fintype V] [DecidableEq V]
    {H : Matrix V V ℂ} (hH : H.IsHermitian) (v : EuclideanSpace ℂ V)
    (hv : Matrix.toEuclideanLin (fermiProj H 0) v = 0) :
    0 ≤ (inner ℂ v (Matrix.toEuclideanLin H v)).re := by
  rw [re_inner_ham_eq_sum_eigenvalues hH v]
  refine Finset.sum_nonneg fun k _ => ?_
  by_cases hk : hH.eigenvalues k ≤ 0
  · have hbk : Matrix.toEuclideanLin H (hH.eigenvectorBasis k) =
        (hH.eigenvalues k : ℂ) • hH.eigenvectorBasis k :=
      toEuclideanLin_eigenvectorBasis hH k
    have hPbk : Matrix.toEuclideanLin (fermiProj H 0) (hH.eigenvectorBasis k) =
        hH.eigenvectorBasis k := by
      have h1 : Matrix.toEuclideanLin (cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) H)
          (hH.eigenvectorBasis k) =
          ((((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k)) : ℝ) : ℂ) •
            hH.eigenvectorBasis k :=
        hH.toEuclideanLin_cfc_apply_of_apply_eq_smul _ hbk
      have hind : (Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ) (hH.eigenvalues k) = 1 :=
        Set.indicator_of_mem hk _
      rw [hind] at h1
      simpa only [fermiProj, Complex.ofReal_one, one_smul] using h1
    have hPh : (fermiProj H 0)ᴴ = fermiProj H 0 := (fermiProj_isOrthogonalProj H hH 0).1
    have hc0 : inner ℂ (hH.eigenvectorBasis k) v = 0 := by
      calc inner ℂ (hH.eigenvectorBasis k) v
          = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0) (hH.eigenvectorBasis k)) v := by
            rw [hPbk]
        _ = inner ℂ (Matrix.toEuclideanLin (fermiProj H 0)ᴴ (hH.eigenvectorBasis k)) v := by
            rw [hPh]
        _ = inner ℂ (hH.eigenvectorBasis k) (Matrix.toEuclideanLin (fermiProj H 0) v) :=
            inner_toEuclideanLin_conjTranspose (fermiProj H 0) (hH.eigenvectorBasis k) v
        _ = 0 := by rw [hv, inner_zero_right]
    rw [hc0, map_zero, zero_mul]
  · exact mul_nonneg (Complex.normSq_nonneg _) (le_of_not_ge hk)

private lemma fermiTraceFunctional_pos_of_cut_ne_zero {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℂ} (hP : IsOrthogonalProj P) (A : Finset V)
    {x y : V} (hx : x ∈ A) (hy : y ∈ Aᶜ) (hxy : P x y ≠ 0) :
    0 < fermiTraceFunctional P A := by
  have hlow := (fermiTraceFunctional_bilateral_bounds P hP A).1
  have hinner : ‖P x y‖ ^ 2 ≤ ∑ y' ∈ Aᶜ, ‖P x y'‖ ^ 2 :=
    Finset.single_le_sum (f := fun y' => ‖P x y'‖ ^ 2) (fun _ _ => sq_nonneg _) hy
  have houter : ∑ y' ∈ Aᶜ, ‖P x y'‖ ^ 2 ≤ ∑ x' ∈ A, ∑ y' ∈ Aᶜ, ‖P x' y'‖ ^ 2 :=
    Finset.single_le_sum (f := fun x' => ∑ y' ∈ Aᶜ, ‖P x' y'‖ ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) hx
  have hpos_term : 0 < ‖P x y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxy)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmul_pos : 0 < 4 * Real.log 2 * ∑ x' ∈ A, ∑ y' ∈ Aᶜ, ‖P x' y'‖ ^ 2 :=
    mul_pos (by positivity) (lt_of_lt_of_le hpos_term (hinner.trans houter))
  exact lt_of_lt_of_le hmul_pos hlow

private def sshPair (N : ℕ) (i : Fin (2 * N)) : Fin (2 * N) :=
  if h : i.val % 2 = 0 then ⟨i.val + 1, by omega⟩ else ⟨i.val - 1, by omega⟩

private lemma sshPair_involutive (N : ℕ) : Function.Involutive (sshPair N) := by
  intro i
  apply Fin.ext
  unfold sshPair
  by_cases h : i.val % 2 = 0
  · have h1 : (i.val + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (i.val - 1) % 2 = 0 := by omega
    simp only [h, dite_false, h1, dite_true]
    omega

private def sshDimer (N : ℕ) (t1 : ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j => if j = sshPair N i then (t1 : ℂ) else 0

private def sshInter (N : ℕ) (t2 : ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℂ :=
  Matrix.of fun i j =>
    if (j.val = i.val + 1 ∨ i.val = j.val + 1) ∧ (min i.val j.val) % 2 ≠ 0 then (t2 : ℂ) else 0

private lemma sshModel_eq_dimer_add_inter (N : ℕ) (t1 t2 : ℝ) :
    (PhysProof.sshModel N t1 t2).toMatrix = sshDimer N t1 + sshInter N t2 := by
  ext i j
  simp only [PhysProof.TightBindingHamiltonian.toMatrix, PhysProof.sshModel, Matrix.of_apply,
    Matrix.add_apply, sshDimer, sshInter, Complex.ofReal_zero, ite_self, add_zero]
  have hiff : j = sshPair N i ↔
      (j.val = i.val + 1 ∨ i.val = j.val + 1) ∧ (min i.val j.val) % 2 = 0 := by
    constructor
    · intro h
      subst h
      have hi_lt := i.isLt
      by_cases hi : i.val % 2 = 0
      · have hval : (sshPair N i).val = i.val + 1 := by simp [sshPair, hi]
        rw [hval, Nat.min_def]
        exact ⟨Or.inl rfl, by split_ifs <;> omega⟩
      · have hval : (sshPair N i).val = i.val - 1 := by simp [sshPair, hi]
        rw [hval, Nat.min_def]
        exact ⟨Or.inr (by omega), by split_ifs <;> omega⟩
    · rintro ⟨hadj, hmin⟩
      apply Fin.ext
      have hi_lt := i.isLt
      rw [Nat.min_def] at hmin
      by_cases hi : i.val % 2 = 0
      · have hval : (sshPair N i).val = i.val + 1 := by simp [sshPair, hi]
        rw [hval]
        split_ifs at hmin <;> omega
      · have hval : (sshPair N i).val = i.val - 1 := by simp [sshPair, hi]
        rw [hval]
        split_ifs at hmin <;> omega
  by_cases hadj : j.val = i.val + 1 ∨ i.val = j.val + 1
  · by_cases hmin : (min i.val j.val) % 2 = 0
    · have hpair : j = sshPair N i := hiff.mpr ⟨hadj, hmin⟩
      simp only [ne_eq, hadj, hmin, ite_true, not_true_eq_false, and_false, ite_false, add_zero]
      rw [hpair]; simp
    · have hnpair : j ≠ sshPair N i := fun h => hmin (hiff.mp h).2
      simp only [ne_eq, hadj, hmin, hnpair, ite_true, ite_false, not_false_eq_true, and_self,
        zero_add]
  · have hnpair : j ≠ sshPair N i := fun h => hadj (hiff.mp h).1
    simp only [ne_eq, hadj, hnpair, ite_false, false_and, add_zero]

private lemma sshInter_row_sum_le (N : ℕ) (t2 : ℝ) (i : Fin (2 * N)) :
    ∑ j : Fin (2 * N), ‖sshInter N t2 i j‖ ≤ |t2| := by
  refine sum_norm_le_of_unique_nonzero (fun j => sshInter N t2 i j) (abs_nonneg t2)
    (fun j => by
      simp only [sshInter, Matrix.of_apply]
      split_ifs <;> simp)
    (fun j₁ j₂ h1 h2 => by
      simp only [sshInter, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at h1 h2
      obtain ⟨⟨ha1, hm1⟩, _⟩ := h1
      obtain ⟨⟨ha2, hm2⟩, _⟩ := h2
      exact Fin.ext (by omega))

private lemma sshInter_col_sum_le (N : ℕ) (t2 : ℝ) (j : Fin (2 * N)) :
    ∑ i : Fin (2 * N), ‖sshInter N t2 i j‖ ≤ |t2| := by
  refine sum_norm_le_of_unique_nonzero (fun i => sshInter N t2 i j) (abs_nonneg t2)
    (fun i => by
      simp only [sshInter, Matrix.of_apply]
      split_ifs <;> simp)
    (fun i₁ i₂ h1 h2 => by
      simp only [sshInter, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at h1 h2
      obtain ⟨⟨ha1, hm1⟩, _⟩ := h1
      obtain ⟨⟨ha2, hm2⟩, _⟩ := h2
      exact Fin.ext (by omega))

private lemma sshDimer_row_sum_le (N : ℕ) (t1 : ℝ) (i : Fin (2 * N)) :
    ∑ j : Fin (2 * N), ‖sshDimer N t1 i j‖ ≤ |t1| := by
  refine sum_norm_le_of_unique_nonzero (fun j => sshDimer N t1 i j) (abs_nonneg t1)
    (fun j => by
      simp only [sshDimer, Matrix.of_apply]
      split_ifs <;> simp)
    (fun j₁ j₂ h1 h2 => by
      simp only [sshDimer, Matrix.of_apply, ne_eq, ite_eq_right_iff, not_forall] at h1 h2
      rw [h1.1, h2.1])

open scoped Matrix.Norms.L2Operator in
private lemma sshInter_mulVec_norm_le (N : ℕ) (t2 : ℝ) (u : EuclideanSpace ℂ (Fin (2 * N))) :
    ‖Matrix.toEuclideanLin (sshInter N t2) u‖ ≤ |t2| * ‖u‖ := by
  have hschur := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le (sshInter N t2)
    (sshInter_row_sum_le N t2) (sshInter_col_sum_le N t2)
  rw [← sq, Real.sqrt_sq (abs_nonneg t2)] at hschur
  exact ((sshInter N t2).l2_opNorm_mulVec u).trans
    (mul_le_mul_of_nonneg_right hschur (norm_nonneg u))

theorem sshModel_spectral_gap (N : ℕ) (t1 t2 : ℝ) (ht : |t2| < |t1|)
    (i : Fin (2 * N)) :
    |t1| - |t2| ≤ |(PhysProof.sshModel N t1 t2).matrix_isHermitian.eigenvalues i| := by
  have hD_norm : ∀ u : EuclideanSpace ℂ (Fin (2 * N)),
      |t1| * ‖u‖ ≤ ‖Matrix.toEuclideanLin (sshDimer N t1) u‖ := fun u => by
    have hsq : (|t1| * ‖u‖) ^ 2 = ‖Matrix.toEuclideanLin (sshDimer N t1) u‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      have hentry : ∀ k : Fin (2 * N),
          ‖(Matrix.toEuclideanLin (sshDimer N t1) u).ofLp k‖ ^ 2 =
          |t1| ^ 2 * ‖u.ofLp (sshPair N k)‖ ^ 2 := fun k => by
        rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
        have hsum : ∑ j : Fin (2 * N), sshDimer N t1 k j * u.ofLp j =
            (t1 : ℂ) * u.ofLp (sshPair N k) := by
          rw [Finset.sum_eq_single (sshPair N k)]
          · simp [sshDimer]
          · intro j _ hne; simp [sshDimer, hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs]
      simp_rw [hentry, ← Finset.mul_sum]
      congr 1
      exact (Equiv.sum_comp (sshPair_involutive N).toPerm (fun j => ‖u.ofLp j‖ ^ 2)).symm
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq.le
  have hge := abs_eigenvalue_ge_of_decomp (PhysProof.sshModel N t1 t2).matrix_isHermitian
    (sshModel_eq_dimer_add_inter N t1 t2) hD_norm (sshInter_mulVec_norm_le N t2) i
  have hsq : (|t1| - |t2|) ^ 2 ≤
      |(PhysProof.sshModel N t1 t2).matrix_isHermitian.eigenvalues i| ^ 2 := by
    nlinarith [sub_pos.mpr ht, abs_nonneg ((PhysProof.sshModel N t1 t2).matrix_isHermitian.eigenvalues i)]
  exact (sq_le_sq₀ (sub_nonneg.mpr ht.le) (abs_nonneg _)).mp hsq

theorem sshModel_finite_range (N : ℕ) (t1 t2 : ℝ) (i j : Fin (2 * N))
    (h : (1 : ℝ) < (chainDist (2 * N)).dist i j) :
    (PhysProof.sshModel N t1 t2).toMatrix i j = 0 := by
  simp only [PhysProof.TightBindingHamiltonian.toMatrix, PhysProof.sshModel, Matrix.of_apply,
    Complex.ofReal_zero, ite_self, add_zero]
  have hnot_adj : ¬ (j.val = i.val + 1 ∨ i.val = j.val + 1) := by
    intro hadj
    have hdist1 : (chainDist (2 * N)).dist i j = 1 := by
      simp only [chainDist]
      rcases hadj with hj | hi
      · rw [hj, Nat.cast_add, Nat.cast_one]
        have : (i.val : ℝ) - ((i.val : ℝ) + 1) = -1 := by ring
        rw [this, abs_neg, abs_one]
      · rw [hi, Nat.cast_add, Nat.cast_one]
        have : (j.val : ℝ) + 1 - (j.val : ℝ) = 1 := by ring
        rw [this, abs_one]
    linarith
  simp [hnot_adj]

theorem sshModel_hopping_bound (N : ℕ) (t1 t2 : ℝ) (i : Fin (2 * N)) :
    ∑ j ∈ Finset.univ.erase i, ‖(PhysProof.sshModel N t1 t2).toMatrix i j‖ ≤ |t1| + |t2| := by
  calc ∑ j ∈ Finset.univ.erase i, ‖(PhysProof.sshModel N t1 t2).toMatrix i j‖
      ≤ ∑ j : Fin (2 * N), ‖(PhysProof.sshModel N t1 t2).toMatrix i j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ => norm_nonneg _
    _ = ∑ j : Fin (2 * N), ‖sshDimer N t1 i j + sshInter N t2 i j‖ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [sshModel_eq_dimer_add_inter, Matrix.add_apply]
    _ ≤ ∑ j : Fin (2 * N), (‖sshDimer N t1 i j‖ + ‖sshInter N t2 i j‖) :=
        Finset.sum_le_sum fun j _ => norm_add_le _ _
    _ = (∑ j : Fin (2 * N), ‖sshDimer N t1 i j‖) + (∑ j : Fin (2 * N), ‖sshInter N t2 i j‖) :=
        Finset.sum_add_distrib
    _ ≤ |t1| + |t2| := add_le_add (sshDimer_row_sum_le N t1 i) (sshInter_row_sum_le N t2 i)

private lemma chain_boundary_crossing (n : ℕ) (A : Finset (Fin n)) {x y : Fin n}
    (hx : x ∈ A) (hy : y ∈ Aᶜ) :
    ∃ u ∈ innerBoundary (chainAdj n) A,
      (chainDist n).dist x u + (chainDist n).dist u y ≤ (chainDist n).dist x y := by
  classical
  let dNat : Fin n → Fin n → ℕ := fun a b => if a.val ≤ b.val then b.val - a.val else a.val - b.val
  have hcast : ∀ a b : Fin n, (dNat a b : ℝ) = (chainDist n).dist a b := fun a b => by
    unfold chainDist
    simp only [dNat]
    split_ifs with h
    · rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · have hlt : b.val ≤ a.val := by omega
      rw [Nat.cast_sub hlt, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hlt))]
  have hind : ∀ k : ℕ, ∀ x : Fin n, x ∈ A → dNat x y = k →
      ∃ u ∈ innerBoundary (chainAdj n) A,
        (chainDist n).dist x u + (chainDist n).dist u y ≤ (chainDist n).dist x y := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro x hx hdist
      have hne : x.val ≠ y.val := fun h => (Finset.mem_compl.mp hy) (Fin.ext h ▸ hx)
      let x' : Fin n :=
        if hlt : x.val < y.val then ⟨x.val + 1, lt_of_le_of_lt hlt y.isLt⟩
        else ⟨x.val - 1, lt_of_le_of_lt (Nat.sub_le _ _) x.isLt⟩
      have hstep : dNat x x' = 1 := by
        simp only [dNat]
        by_cases hlt : x.val < y.val
        · have hx' : x'.val = x.val + 1 := by simp [x', hlt]
          rw [hx']; split_ifs <;> omega
        · have hx' : x'.val = x.val - 1 := by simp [x', hlt]
          rw [hx']; split_ifs <;> omega
      have hdec : dNat x' y + 1 = dNat x y := by
        simp only [dNat]
        by_cases hlt : x.val < y.val
        · have hx' : x'.val = x.val + 1 := by simp [x', hlt]
          rw [hx']; split_ifs <;> omega
        · have hx' : x'.val = x.val - 1 := by simp [x', hlt]
          rw [hx']; split_ifs <;> omega
      have hadj : chainAdj n x x' := by
        unfold chainAdj
        rw [← hcast, hstep, Nat.cast_one]
      by_cases hx' : x' ∈ A
      · have hlt_k : dNat x' y < k := by omega
        obtain ⟨u, hu, htri⟩ := ih (dNat x' y) hlt_k x' hx' rfl
        refine ⟨u, hu, ?_⟩
        have h1 : (chainDist n).dist x x' = 1 := hadj
        have h2 : (chainDist n).dist x' y + 1 = (chainDist n).dist x y := by
          rw [← hcast, ← hcast]; exact_mod_cast hdec
        linarith [(chainDist n).triangle x x' u]
      · refine ⟨x, ?_, ?_⟩
        · simp only [innerBoundary, Finset.mem_filter]
          exact ⟨hx, x', Finset.mem_compl.mpr hx', hadj⟩
        · rw [(chainDist n).self_eq_zero, zero_add]
  exact hind (dNat x y) x hx rfl

theorem sshModel_uniform_area_law
    (t1 t2 : ℝ) (ht : |t2| < |t1|) (N : ℕ) (A : Finset (Fin (2 * N))) :
    fermiTraceFunctional (fermiProj (PhysProof.sshModel N t1 t2).toMatrix 0) A ≤
      boxAreaLawConst 1 1 (|t1| + |t2|) (2 * (|t1| - |t2|)) *
        ((innerBoundary (chainAdj (2 * N)) A).card : ℝ) := by
  have hg : 0 < 2 * (|t1| - |t2|) := by linarith
  have hM : 0 < |t1| + |t2| := by linarith [abs_nonneg t2]
  have hgap : ∀ i : Fin (2 * N),
      2 * (|t1| - |t2|) / 2 ≤
        |(PhysProof.sshModel N t1 t2).matrix_isHermitian.eigenvalues i - 0| := fun i => by
    rw [sub_zero]
    have h1 := sshModel_spectral_gap N t1 t2 ht i
    linarith
  obtain ⟨hα_pos, hdecay⟩ := combesThomas_fermiProj_decay_explicit (chainDist (2 * N))
    (PhysProof.sshModel N t1 t2).toMatrix (PhysProof.sshModel N t1 t2).matrix_isHermitian
    0 (2 * (|t1| - |t2|)) 1 (|t1| + |t2|) hg one_pos hM hgap
    (sshModel_finite_range N t1 t2) (sshModel_hopping_bound N t1 t2)
  have harea := fermiTraceFunctional_area_law_of_decay (chainDist (2 * N)) (chainAdj (2 * N))
    (fermiProj (PhysProof.sshModel N t1 t2).toMatrix 0)
    (fermiProj_isOrthogonalProj _ (PhysProof.sshModel N t1 t2).matrix_isHermitian 0)
    A (3 / 2) (combesThomasDecayRate 1 (|t1| + |t2|) (2 * (|t1| - |t2|)))
    (oneDimExpSumBound (combesThomasDecayRate 1 (|t1| + |t2|) (2 * (|t1| - |t2|))))
    (by norm_num) hα_pos.le hdecay
    (fun x hx y hy => chain_boundary_crossing (2 * N) A hx hy)
    (fun u => oneDim_exp_sum_le (2 * N) hα_pos u)
  have hconst : 2 * Real.log 2 * (3 / 2) *
      (oneDimExpSumBound (combesThomasDecayRate 1 (|t1| + |t2|) (2 * (|t1| - |t2|)))) ^ 2 =
      boxAreaLawConst 1 1 (|t1| + |t2|) (2 * (|t1| - |t2|)) := by
    unfold boxAreaLawConst
    ring
  rwa [hconst] at harea

theorem sshModel_two_one_nontrivial_witness :
    let H := (PhysProof.sshModel 2 2 1).toMatrix
    let A : Finset (Fin (2 * 2)) := {⟨0, by omega⟩, ⟨1, by omega⟩}
    (∀ i : Fin (2 * 2), 1 ≤ |(PhysProof.sshModel 2 2 1).matrix_isHermitian.eigenvalues i|) ∧
    (innerBoundary (chainAdj (2 * 2)) A).card = 1 ∧
    0 < fermiTraceFunctional (fermiProj H 0) A ∧
    fermiTraceFunctional (fermiProj H 0) A ≤ boxAreaLawConst 1 1 3 2 * 1 := by
  intro H A
  have hH : H.IsHermitian := (PhysProof.sshModel 2 2 1).matrix_isHermitian
  have ht : |(1 : ℝ)| < |(2 : ℝ)| := by norm_num
  have hgap : ∀ i : Fin (2 * 2), 1 ≤ |hH.eigenvalues i| := fun i => by
    have h1 := sshModel_spectral_gap 2 2 1 ht i
    norm_num at h1
    exact h1
  have hbd_eq : innerBoundary (chainAdj (2 * 2)) A = {⟨1, by omega⟩} := by
    classical
    ext u
    simp only [innerBoundary, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨huA, y, hyAc, hadj⟩
      have hu01 : u = ⟨0, by omega⟩ ∨ u = ⟨1, by omega⟩ := by
        simpa [A] using huA
      rcases hu01 with rfl | rfl
      · exfalso
        have hy_not : y ≠ ⟨0, by omega⟩ ∧ y ≠ ⟨1, by omega⟩ := by
          simpa [A] using Finset.mem_compl.mp hyAc
        unfold chainAdj chainDist at hadj
        fin_cases y
        · exact hy_not.1 rfl
        · exact hy_not.2 rfl
        · norm_num at hadj
        · norm_num at hadj
      · rfl
    · intro hu
      subst hu
      refine ⟨by simp [A], ⟨2, by omega⟩, ?_, ?_⟩
      · simp [A]
      · unfold chainAdj chainDist; norm_num
  have hbd_card : (innerBoundary (chainAdj (2 * 2)) A).card = 1 := by
    rw [hbd_eq, Finset.card_singleton]
  have hupper : fermiTraceFunctional (fermiProj H 0) A ≤ boxAreaLawConst 1 1 3 2 * 1 := by
    have h1 := sshModel_uniform_area_law 2 1 ht 2 A
    rw [hbd_card, Nat.cast_one] at h1
    have h3 : |(2 : ℝ)| + |(1 : ℝ)| = 3 := by norm_num
    have h2 : 2 * (|(2 : ℝ)| - |(1 : ℝ)|) = 2 := by norm_num
    rwa [h3, h2] at h1
  have hpos : 0 < fermiTraceFunctional (fermiProj H 0) A := by
    set P := fermiProj H 0
    have hP : IsOrthogonalProj P := fermiProj_isOrthogonalProj H hH 0
    by_contra hnot_pos
    have hcut_zero : ∀ x ∈ A, ∀ y ∈ Aᶜ, P x y = 0 := fun x hx y hy => by
      by_contra hne
      exact hnot_pos (fermiTraceFunctional_pos_of_cut_ne_zero hP A hx hy hne)
    let i0 : Fin (2 * 2) := ⟨0, by omega⟩
    let i1 : Fin (2 * 2) := ⟨1, by omega⟩
    let i2 : Fin (2 * 2) := ⟨2, by omega⟩
    let i3 : Fin (2 * 2) := ⟨3, by omega⟩
    have h02 : P i0 i2 = 0 := hcut_zero i0 (by simp [A, i0]) i2 (by simp [A, i2])
    have h03 : P i0 i3 = 0 := hcut_zero i0 (by simp [A, i0]) i3 (by simp [A, i3])
    have h12 : P i1 i2 = 0 := hcut_zero i1 (by simp [A, i1]) i2 (by simp [A, i2])
    have h13 : P i1 i3 = 0 := hcut_zero i1 (by simp [A, i1]) i3 (by simp [A, i3])
    have hsymm : ∀ a b : Fin (2 * 2), P b a = star (P a b) := fun a b => by
      have := congrFun₂ hP.1 b a
      simpa [Matrix.conjTranspose_apply] using this.symm
    have h20 : P i2 i0 = 0 := by rw [hsymm, h02, star_zero]
    have h30 : P i3 i0 = 0 := by rw [hsymm, h03, star_zero]
    have h21 : P i2 i1 = 0 := by rw [hsymm, h12, star_zero]
    have h31 : P i3 i1 = 0 := by rw [hsymm, h13, star_zero]
    have hcomm := ham_mul_fermiProj_comm hH 0
    have hH_entries : H i0 i0 = 0 ∧ H i0 i1 = 2 ∧ H i0 i2 = 0 ∧ H i0 i3 = 0 ∧
        H i1 i0 = 2 ∧ H i1 i1 = 0 ∧ H i1 i2 = 1 ∧ H i1 i3 = 0 ∧
        H i2 i0 = 0 ∧ H i2 i1 = 1 ∧ H i2 i2 = 0 ∧ H i2 i3 = 2 ∧
        H i3 i0 = 0 ∧ H i3 i1 = 0 ∧ H i3 i2 = 2 ∧ H i3 i3 = 0 := by
      simp [H, PhysProof.TightBindingHamiltonian.toMatrix, PhysProof.sshModel, i0, i1, i2, i3]
    have hsum4 : ∀ f : Fin (2 * 2) → ℂ,
        ∑ k : Fin (2 * 2), f k = f i0 + f i1 + f i2 + f i3 := fun f => by
      have huniv : (Finset.univ : Finset (Fin (2 * 2))) = {i0, i1, i2, i3} := by decide
      rw [huniv]
      simp [i0, i1, i2, i3]
      ring
    have h01 : P i0 i1 = 0 := by
      have hc := congrFun₂ hcomm i0 i2
      simp only [Matrix.mul_apply, hsum4] at hc
      change H i0 i0 * P i0 i2 + H i0 i1 * P i1 i2 + H i0 i2 * P i2 i2 + H i0 i3 * P i3 i2 =
        P i0 i0 * H i0 i2 + P i0 i1 * H i1 i2 + P i0 i2 * H i2 i2 + P i0 i3 * H i3 i2 at hc
      rw [hH_entries.1, hH_entries.2.1, hH_entries.2.2.1, hH_entries.2.2.2.1,
        hH_entries.2.2.2.2.2.2.1, hH_entries.2.2.2.2.2.2.2.2.2.2.1,
        hH_entries.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h02, h03, h12] at hc
      simpa using hc.symm
    have h10 : P i1 i0 = 0 := by rw [hsymm, h01, star_zero]
    have h11_eq : P i1 i1 = P i0 i0 := by
      have hc := congrFun₂ hcomm i0 i1
      simp only [Matrix.mul_apply, hsum4] at hc
      change H i0 i0 * P i0 i1 + H i0 i1 * P i1 i1 + H i0 i2 * P i2 i1 + H i0 i3 * P i3 i1 =
        P i0 i0 * H i0 i1 + P i0 i1 * H i1 i1 + P i0 i2 * H i2 i1 + P i0 i3 * H i3 i1 at hc
      rw [hH_entries.1, hH_entries.2.1, hH_entries.2.2.1, hH_entries.2.2.2.1,
        hH_entries.2.2.2.2.2.1, hH_entries.2.2.2.2.2.2.2.2.2.1,
        hH_entries.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h01, h02, h03, h21, h31] at hc
      have h2ne : (2 : ℂ) ≠ 0 := by norm_num
      exact mul_left_cancel₀ h2ne (by simpa [mul_comm] using hc)
    have hidem : P i0 i0 = 0 ∨ P i0 i0 = 1 := by
      have hp := congrFun₂ hP.2 i0 i0
      simp only [Matrix.mul_apply, hsum4] at hp
      change P i0 i0 * P i0 i0 + P i0 i1 * P i1 i0 + P i0 i2 * P i2 i0 + P i0 i3 * P i3 i0 =
        P i0 i0 at hp
      rw [h01, h02, h03, h10, h20, h30] at hp
      have hfac : P i0 i0 * (P i0 i0 - 1) = 0 := by linear_combination hp
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hidem with h00 | h00
    · have h11 : P i1 i1 = 0 := by rw [h11_eq, h00]
      let v : EuclideanSpace ℂ (Fin (2 * 2)) :=
        WithLp.toLp 2 (fun k => if k = i0 then (1 : ℂ) else if k = i1 then -1 else 0)
      have hv0 : v.ofLp i0 = 1 := by simp [v]
      have hv1 : v.ofLp i1 = -1 := by simp [v, i0, i1]
      have hv2 : v.ofLp i2 = 0 := by simp [v, i0, i1, i2]
      have hv3 : v.ofLp i3 = 0 := by simp [v, i0, i1, i3]
      have hPv : Matrix.toEuclideanLin P v = 0 := by
        apply WithLp.ofLp_injective
        ext k
        rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, hsum4, hv0, hv1, hv2, hv3]
        change P k i0 * 1 + P k i1 * (-1) + P k i2 * 0 + P k i3 * 0 = 0
        fin_cases k
        · change P i0 i0 * 1 + P i0 i1 * (-1) + P i0 i2 * 0 + P i0 i3 * 0 = 0
          rw [h00, h01]; ring
        · change P i1 i0 * 1 + P i1 i1 * (-1) + P i1 i2 * 0 + P i1 i3 * 0 = 0
          rw [h10, h11]; ring
        · change P i2 i0 * 1 + P i2 i1 * (-1) + P i2 i2 * 0 + P i2 i3 * 0 = 0
          rw [h20, h21]; ring
        · change P i3 i0 * 1 + P i3 i1 * (-1) + P i3 i2 * 0 + P i3 i3 * 0 = 0
          rw [h30, h31]; ring
      have hge := re_inner_ham_nonneg_of_fermiProj_zero hH v hPv
      have hval : (inner ℂ v (Matrix.toEuclideanLin H v)).re = -4 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct, hsum4]
        simp only [Matrix.mulVec, dotProduct, hsum4, Pi.star_apply, hv0, hv1, hv2, hv3]
        rw [hH_entries.1, hH_entries.2.1, hH_entries.2.2.2.2.1, hH_entries.2.2.2.2.2.1]
        norm_num
      linarith
    · have h11 : P i1 i1 = 1 := by rw [h11_eq, h00]
      let w : EuclideanSpace ℂ (Fin (2 * 2)) :=
        WithLp.toLp 2 (fun k => if k = i0 then (1 : ℂ) else if k = i1 then 1 else 0)
      have hw0 : w.ofLp i0 = 1 := by simp [w]
      have hw1 : w.ofLp i1 = 1 := by simp [w, i0, i1]
      have hw2 : w.ofLp i2 = 0 := by simp [w, i0, i1, i2]
      have hw3 : w.ofLp i3 = 0 := by simp [w, i0, i1, i3]
      have hPw : Matrix.toEuclideanLin P w = w := by
        apply WithLp.ofLp_injective
        ext k
        rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, hsum4, hw0, hw1, hw2, hw3]
        fin_cases k
        · change P i0 i0 * 1 + P i0 i1 * 1 + P i0 i2 * 0 + P i0 i3 * 0 = w.ofLp i0
          rw [h00, h01, hw0]; ring
        · change P i1 i0 * 1 + P i1 i1 * 1 + P i1 i2 * 0 + P i1 i3 * 0 = w.ofLp i1
          rw [h10, h11, hw1]; ring
        · change P i2 i0 * 1 + P i2 i1 * 1 + P i2 i2 * 0 + P i2 i3 * 0 = w.ofLp i2
          rw [h20, h21, hw2]; ring
        · change P i3 i0 * 1 + P i3 i1 * 1 + P i3 i2 * 0 + P i3 i3 * 0 = w.ofLp i3
          rw [h30, h31, hw3]; ring
      have hle := re_inner_ham_le_zero_of_fermiProj_fix hH w hPw
      have hval : (inner ℂ w (Matrix.toEuclideanLin H w)).re = 4 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct, hsum4]
        simp only [Matrix.mulVec, dotProduct, hsum4, Pi.star_apply, hw0, hw1, hw2, hw3]
        rw [hH_entries.1, hH_entries.2.1, hH_entries.2.2.2.2.1, hH_entries.2.2.2.2.2.1]
        norm_num
      linarith
  exact ⟨hgap, hbd_card, hpos, hupper⟩

open Classical in
def staggeredGridHam (L₁ L₂ : ℕ) (m t : ℝ) :
    Matrix (Box ![L₁, L₂]) (Box ![L₁, L₂]) ℂ :=
  Matrix.of fun x y =>
    (if x = y then
      ((if ((x 0).val + (x 1).val) % 2 = 0 then m else -m : ℝ) : ℂ)
    else 0) +
    (if boxAdj ![L₁, L₂] x y then (t : ℂ) else 0)

theorem staggeredGridHam_isHermitian (L₁ L₂ : ℕ) (m t : ℝ) :
    (staggeredGridHam L₁ L₂ m t).IsHermitian := by
  classical
  ext x y
  simp only [Matrix.conjTranspose_apply, staggeredGridHam, Matrix.of_apply, star_add]
  congr 1
  · by_cases hxy : y = x
    · subst hxy
      simp only [ite_true]
      split_ifs <;> simp [Complex.conj_ofReal]
    · simp [hxy, Ne.symm hxy]
  · have hsymm : boxAdj ![L₁, L₂] y x ↔ boxAdj ![L₁, L₂] x y := by
      unfold boxAdj
      rw [(boxDist ![L₁, L₂]).symm]
    by_cases hadj : boxAdj ![L₁, L₂] x y
    · simp [hadj, hsymm.mpr hadj, Complex.conj_ofReal]
    · simp [hadj, show ¬ boxAdj ![L₁, L₂] y x from fun h => hadj (hsymm.mp h)]

open Classical in
private lemma card_boxAdj_2d_le_four (L₁ L₂ : ℕ) (x : Box ![L₁, L₂]) :
    (Finset.univ.filter fun y : Box ![L₁, L₂] => boxAdj ![L₁, L₂] x y).card ≤ 4 := by
  classical
  let f : Box ![L₁, L₂] → Fin 4 := fun y =>
    if (y 0).val = (x 0).val + 1 then 0
    else if (x 0).val = (y 0).val + 1 then 1
    else if (y 1).val = (x 1).val + 1 then 2
    else 3
  have hadj_cases : ∀ y : Box ![L₁, L₂], boxAdj ![L₁, L₂] x y →
      ((y 0).val = (x 0).val + 1 ∧ (y 1).val = (x 1).val) ∨
      ((x 0).val = (y 0).val + 1 ∧ (y 1).val = (x 1).val) ∨
      ((y 0).val = (x 0).val ∧ (y 1).val = (x 1).val + 1) ∨
      ((y 0).val = (x 0).val ∧ (x 1).val = (y 1).val + 1) := fun y hadj => by
    have hnat : boxDistNat ![L₁, L₂] x y = 1 := by
      have h1 : (boxDistNat ![L₁, L₂] x y : ℝ) = 1 := by
        rw [cast_boxDistNat]; exact hadj
      exact_mod_cast h1
    unfold boxDistNat at hnat
    rw [Fin.sum_univ_two] at hnat
    split_ifs at hnat <;> omega
  have hinj : Set.InjOn f
      ↑(Finset.univ.filter fun y : Box ![L₁, L₂] => boxAdj ![L₁, L₂] x y) := by
    intro y hy z hz hfz
    have hy' := hadj_cases y (Finset.mem_filter.mp (Finset.mem_coe.mp hy)).2
    have hz' := hadj_cases z (Finset.mem_filter.mp (Finset.mem_coe.mp hz)).2
    have h01 : (y 0).val = (z 0).val ∧ (y 1).val = (z 1).val := by
      rcases hy' with ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ | ⟨hy0, hy1⟩ <;>
        rcases hz' with ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩ | ⟨hz0, hz1⟩
      all_goals
        simp only [f] at hfz
        try (split_ifs at hfz <;> first | omega | (exfalso; revert hfz; decide))
    funext k
    fin_cases k
    · exact Fin.ext h01.1
    · exact Fin.ext h01.2
  calc (Finset.univ.filter fun y : Box ![L₁, L₂] => boxAdj ![L₁, L₂] x y).card
      ≤ (Finset.univ : Finset (Fin 4)).card :=
        Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hinj
    _ = 4 := by simp

private def staggeredDiag (L₁ L₂ : ℕ) (m : ℝ) :
    Matrix (Box ![L₁, L₂]) (Box ![L₁, L₂]) ℂ :=
  Matrix.diagonal fun x => ((if ((x 0).val + (x 1).val) % 2 = 0 then m else -m : ℝ) : ℂ)

open Classical in
private def staggeredHop (L₁ L₂ : ℕ) (t : ℝ) :
    Matrix (Box ![L₁, L₂]) (Box ![L₁, L₂]) ℂ :=
  Matrix.of fun x y => if boxAdj ![L₁, L₂] x y then (t : ℂ) else 0

private lemma staggeredGridHam_eq_diag_add_hop (L₁ L₂ : ℕ) (m t : ℝ) :
    staggeredGridHam L₁ L₂ m t = staggeredDiag L₁ L₂ m + staggeredHop L₁ L₂ t := by
  classical
  ext x y
  simp only [staggeredGridHam, staggeredDiag, staggeredHop, Matrix.add_apply, Matrix.of_apply,
    Matrix.diagonal_apply]

private lemma staggeredHop_row_sum_le (L₁ L₂ : ℕ) (t : ℝ) (x : Box ![L₁, L₂]) :
    ∑ y : Box ![L₁, L₂], ‖staggeredHop L₁ L₂ t x y‖ ≤ 4 * |t| := by
  classical
  have heq : ∑ y : Box ![L₁, L₂], ‖staggeredHop L₁ L₂ t x y‖ =
      ∑ _y ∈ Finset.univ.filter (fun y => boxAdj ![L₁, L₂] x y), |t| := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [staggeredHop, Matrix.of_apply]
    split_ifs <;> simp
  rw [heq, Finset.sum_const, nsmul_eq_mul]
  have hcard : ((Finset.univ.filter fun y : Box ![L₁, L₂] => boxAdj ![L₁, L₂] x y).card : ℝ) ≤ 4 := by
    exact_mod_cast card_boxAdj_2d_le_four L₁ L₂ x
  exact mul_le_mul_of_nonneg_right hcard (abs_nonneg t)

private lemma staggeredHop_col_sum_le (L₁ L₂ : ℕ) (t : ℝ) (y : Box ![L₁, L₂]) :
    ∑ x : Box ![L₁, L₂], ‖staggeredHop L₁ L₂ t x y‖ ≤ 4 * |t| := by
  have hsymm : ∀ x : Box ![L₁, L₂],
      ‖staggeredHop L₁ L₂ t x y‖ = ‖staggeredHop L₁ L₂ t y x‖ := fun x => by
    classical
    have hba : boxAdj ![L₁, L₂] x y ↔ boxAdj ![L₁, L₂] y x := by
      unfold boxAdj; rw [(boxDist ![L₁, L₂]).symm]
    simp only [staggeredHop, Matrix.of_apply, hba]
  simp_rw [hsymm]
  exact staggeredHop_row_sum_le L₁ L₂ t y

open scoped Matrix.Norms.L2Operator in
private lemma staggeredHop_mulVec_norm_le (L₁ L₂ : ℕ) (t : ℝ)
    (u : EuclideanSpace ℂ (Box ![L₁, L₂])) :
    ‖Matrix.toEuclideanLin (staggeredHop L₁ L₂ t) u‖ ≤ (4 * |t|) * ‖u‖ := by
  have hschur := Matrix.l2_opNorm_le_sqrt_mul_of_row_col_sum_le (staggeredHop L₁ L₂ t)
    (staggeredHop_row_sum_le L₁ L₂ t) (staggeredHop_col_sum_le L₁ L₂ t)
  rw [← sq, Real.sqrt_sq (by positivity)] at hschur
  exact ((staggeredHop L₁ L₂ t).l2_opNorm_mulVec u).trans
    (mul_le_mul_of_nonneg_right hschur (norm_nonneg u))

theorem staggeredGridHam_spectral_gap (L₁ L₂ : ℕ) (m t : ℝ)
    (hmt : 4 * |t| < m) (i : Box ![L₁, L₂]) :
    m - 4 * |t| ≤ |(staggeredGridHam_isHermitian L₁ L₂ m t).eigenvalues i| := by
  have hm_pos : 0 < m := lt_of_le_of_lt (by positivity) hmt
  have hD_norm : ∀ u : EuclideanSpace ℂ (Box ![L₁, L₂]),
      m * ‖u‖ ≤ ‖Matrix.toEuclideanLin (staggeredDiag L₁ L₂ m) u‖ := fun u => by
    have hsq : (m * ‖u‖) ^ 2 = ‖Matrix.toEuclideanLin (staggeredDiag L₁ L₂ m) u‖ ^ 2 := by
      rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ofLp_toEuclideanLin, staggeredDiag, Matrix.mulVec_diagonal, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs]
      split_ifs
      · rw [abs_of_pos hm_pos]
      · rw [abs_neg, abs_of_pos hm_pos]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq.le
  exact abs_eigenvalue_ge_of_decomp (staggeredGridHam_isHermitian L₁ L₂ m t)
    (staggeredGridHam_eq_diag_add_hop L₁ L₂ m t) hD_norm
    (staggeredHop_mulVec_norm_le L₁ L₂ t) i

theorem staggeredGridHam_uniform_area_law
    (m t : ℝ) (ht : t ≠ 0) (hmt : 4 * |t| < m)
    (L₁ L₂ : ℕ) (A : Finset (Box ![L₁, L₂])) :
    fermiTraceFunctional (fermiProj (staggeredGridHam L₁ L₂ m t) 0) A ≤
      boxAreaLawConst 2 1 (4 * |t|) (2 * (m - 4 * |t|)) *
        ((innerBoundary (boxAdj ![L₁, L₂]) A).card : ℝ) := by
  have hg : 0 < 2 * (m - 4 * |t|) := by linarith
  have hM : 0 < 4 * |t| := by have := abs_pos.mpr ht; positivity
  have hgap : ∀ i : Box ![L₁, L₂],
      2 * (m - 4 * |t|) / 2 ≤ |(staggeredGridHam_isHermitian L₁ L₂ m t).eigenvalues i - 0| :=
    fun i => by
      rw [sub_zero]
      have h1 := staggeredGridHam_spectral_gap L₁ L₂ m t hmt i
      linarith
  have hrange : ∀ x y : Box ![L₁, L₂],
      (1 : ℝ) < (boxDist ![L₁, L₂]).dist x y → staggeredGridHam L₁ L₂ m t x y = 0 := by
    classical
    intro x y hgt
    have hne : x ≠ y := by
      intro heq; subst heq; rw [(boxDist ![L₁, L₂]).self_eq_zero] at hgt; linarith
    have hnadj : ¬ boxAdj ![L₁, L₂] x y := fun h => by
      unfold boxAdj at h; linarith
    simp [staggeredGridHam, hne, hnadj]
  have hhop : ∀ x : Box ![L₁, L₂],
      ∑ y ∈ Finset.univ.erase x, ‖staggeredGridHam L₁ L₂ m t x y‖ ≤ 4 * |t| := fun x => by
    calc ∑ y ∈ Finset.univ.erase x, ‖staggeredGridHam L₁ L₂ m t x y‖
        = ∑ y ∈ Finset.univ.erase x, ‖staggeredHop L₁ L₂ t x y‖ := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
          classical
          simp [staggeredGridHam, staggeredHop, hne]
      _ ≤ ∑ y : Box ![L₁, L₂], ‖staggeredHop L₁ L₂ t x y‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x Finset.univ)
            fun _ _ _ => norm_nonneg _
      _ ≤ 4 * |t| := staggeredHop_row_sum_le L₁ L₂ t x
  exact gapped_free_fermion_box_area_law ![L₁, L₂] (staggeredGridHam L₁ L₂ m t)
    (staggeredGridHam_isHermitian L₁ L₂ m t) 0 (2 * (m - 4 * |t|)) 1 (4 * |t|)
    hg one_pos hM hgap hrange hhop A

def origin2x2 : Box ![2, 2] :=
  fun k => ⟨0, by fin_cases k <;> simp⟩

theorem staggeredGridHam_2x2_nontrivial_witness :
    let H := staggeredGridHam 2 2 5 1
    let A : Finset (Box ![2, 2]) := {origin2x2}
    (∀ i : Box ![2, 2], 1 ≤ |(staggeredGridHam_isHermitian 2 2 5 1).eigenvalues i|) ∧
    (innerBoundary (boxAdj ![2, 2]) A).card = 1 ∧
    0 < fermiTraceFunctional (fermiProj H 0) A ∧
    fermiTraceFunctional (fermiProj H 0) A ≤ boxAreaLawConst 2 1 4 2 * 1 := by
  intro H A
  have hH : H.IsHermitian := staggeredGridHam_isHermitian 2 2 5 1
  have hmt : 4 * |(1 : ℝ)| < 5 := by norm_num
  have hgap : ∀ i : Box ![2, 2], 1 ≤ |hH.eigenvalues i| := fun i => by
    have h1 := staggeredGridHam_spectral_gap 2 2 5 1 hmt i
    norm_num at h1
    exact h1
  let p00 : Box ![2, 2] := origin2x2
  let p01 : Box ![2, 2] := fun k => ⟨if k = 0 then 0 else 1, by fin_cases k <;> simp⟩
  let p10 : Box ![2, 2] := fun k => ⟨if k = 0 then 1 else 0, by fin_cases k <;> simp⟩
  let p11 : Box ![2, 2] := fun k => ⟨1, by fin_cases k <;> simp⟩
  have h01_ne : p01 ≠ p00 := fun h => by
    have := congrArg (fun f : Box ![2, 2] => (f 1).val) h
    simp [p01, p00, origin2x2] at this
  have h10_ne : p10 ≠ p00 := fun h => by
    have := congrArg (fun f : Box ![2, 2] => (f 0).val) h
    simp [p10, p00, origin2x2] at this
  have h11_ne : p11 ≠ p00 := fun h => by
    have := congrArg (fun f : Box ![2, 2] => (f 0).val) h
    simp [p11, p00, origin2x2] at this
  have h01_10 : p01 ≠ p10 := fun h => by
    have := congrArg (fun f : Box ![2, 2] => (f 0).val) h
    simp [p01, p10] at this
  have h01_11 : p01 ≠ p11 := fun h => by
    have := congrArg (fun f : Box ![2, 2] => (f 0).val) h
    simp [p01, p11] at this
  have h10_11 : p10 ≠ p11 := fun h => by
    have := congrArg (fun f : Box ![2, 2] => (f 1).val) h
    simp [p10, p11] at this
  have huniv : (Finset.univ : Finset (Box ![2, 2])) = {p00, p01, p10, p11} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h0 : (x 0).val = 0 ∨ (x 0).val = 1 := by
      have hlt := (x 0).isLt; simp at hlt; omega
    have h1 : (x 1).val = 0 ∨ (x 1).val = 1 := by
      have hlt := (x 1).isLt; simp at hlt; omega
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; funext k; fin_cases k <;> apply Fin.ext <;> simp [p00, origin2x2, h0, h1]
    · right; left; funext k; fin_cases k <;> apply Fin.ext <;> simp [p01, h0, h1]
    · right; right; left; funext k; fin_cases k <;> apply Fin.ext <;> simp [p10, h0, h1]
    · right; right; right; funext k; fin_cases k <;> apply Fin.ext <;> simp [p11, h0, h1]
  have hadj_00_01 : boxAdj ![2, 2] p00 p01 := by
    simp only [boxAdj, boxDist]
    rw [Fin.sum_univ_two]
    simp [p00, p01, origin2x2]
  have hadj_00_10 : boxAdj ![2, 2] p00 p10 := by
    simp only [boxAdj, boxDist]
    rw [Fin.sum_univ_two]
    simp [p00, p10, origin2x2]
  have hnadj_00_00 : ¬ boxAdj ![2, 2] p00 p00 := by
    unfold boxAdj; rw [(boxDist ![2, 2]).self_eq_zero]; norm_num
  have hnadj_00_11 : ¬ boxAdj ![2, 2] p00 p11 := by
    simp only [boxAdj, boxDist]
    rw [Fin.sum_univ_two]
    simp [p00, p11, origin2x2]
  have hnadj_01_10 : ¬ boxAdj ![2, 2] p01 p10 := by
    simp only [boxAdj, boxDist]
    rw [Fin.sum_univ_two]
    simp [p01, p10]
  have hbd_eq : innerBoundary (boxAdj ![2, 2]) A = {p00} := by
    classical
    ext u
    simp only [innerBoundary, Finset.mem_filter, Finset.mem_singleton, A]
    exact ⟨fun h => h.1, fun hu => ⟨hu, p01, Finset.mem_compl.mpr (by simpa [A] using h01_ne),
      hu ▸ hadj_00_01⟩⟩
  have hbd_card : (innerBoundary (boxAdj ![2, 2]) A).card = 1 := by
    rw [hbd_eq, Finset.card_singleton]
  have hupper : fermiTraceFunctional (fermiProj H 0) A ≤ boxAreaLawConst 2 1 4 2 * 1 := by
    have h1 := staggeredGridHam_uniform_area_law 5 1 one_ne_zero hmt 2 2 A
    rw [hbd_card, Nat.cast_one] at h1
    have h4 : 4 * |(1 : ℝ)| = 4 := by norm_num
    have h2 : 2 * ((5 : ℝ) - 4) = 2 := by norm_num
    rwa [h4, h2] at h1
  have hpos : 0 < fermiTraceFunctional (fermiProj H 0) A := by
    set P := fermiProj H 0
    have hP : IsOrthogonalProj P := fermiProj_isOrthogonalProj H hH 0
    by_contra hnot_pos
    have hcut_zero : ∀ y : Box ![2, 2], y ≠ p00 → P p00 y = 0 := fun y hy => by
      by_contra hne
      exact hnot_pos (fermiTraceFunctional_pos_of_cut_ne_zero hP A (by simp [A, p00])
        (Finset.mem_compl.mpr (by simpa [A, p00] using hy)) hne)
    have hcol_zero : ∀ y : Box ![2, 2], y ≠ p00 → P y p00 = 0 := fun y hy => by
      have hsym := congrFun₂ hP.1 y p00
      simp only [Matrix.conjTranspose_apply] at hsym
      rw [← hsym, hcut_zero y hy, star_zero]
    have hidem : P p00 p00 = 0 ∨ P p00 p00 = 1 := by
      have hp := congrFun₂ hP.2 p00 p00
      simp only [Matrix.mul_apply] at hp
      rw [Finset.sum_eq_single p00] at hp
      · have hfac : P p00 p00 * (P p00 p00 - 1) = 0 := by linear_combination hp
        rcases mul_eq_zero.mp hfac with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (sub_eq_zero.mp h1)
      · intro y _ hy; rw [hcut_zero y hy, zero_mul]
      · intro h; exact absurd (Finset.mem_univ p00) h
    let e00 : EuclideanSpace ℂ (Box ![2, 2]) :=
      WithLp.toLp 2 (fun x => if x = p00 then (1 : ℂ) else 0)
    have he00_apply : ∀ x : Box ![2, 2], e00.ofLp x = if x = p00 then (1 : ℂ) else 0 := fun _ => rfl
    have hH00 : H p00 p00 = 5 := by
      classical
      simp [H, staggeredGridHam, p00, origin2x2, hnadj_00_00]
    rcases hidem with h00 | h00
    · have hPe0 : Matrix.toEuclideanLin P e00 = 0 := by
        apply WithLp.ofLp_injective
        ext x
        rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single p00]
        · simp only [he00_apply, ite_true, mul_one, WithLp.ofLp_zero, Pi.zero_apply]
          by_cases hx : x = p00
          · rw [hx, h00]
          · exact hcol_zero x hx
        · intro y _ hy; simp [he00_apply, hy]
        · intro h; exact absurd (Finset.mem_univ p00) h
      have hcomm := ham_mul_fermiProj_comm hH 0
      have hPHe0 : Matrix.toEuclideanLin P (Matrix.toEuclideanLin H e00) = 0 := by
        have hcomp : Matrix.toEuclideanLin P (Matrix.toEuclideanLin H e00) =
            Matrix.toEuclideanLin H (Matrix.toEuclideanLin P e00) := by
          apply WithLp.ofLp_injective
          simp only [ofLp_toEuclideanLin, Matrix.mulVec_mulVec]
          exact congrArg (fun M => M *ᵥ e00.ofLp) hcomm.symm
        rw [hcomp, hPe0, map_zero]
      let w : EuclideanSpace ℂ (Box ![2, 2]) := Matrix.toEuclideanLin H e00 - (5 : ℂ) • e00
      have hPw : Matrix.toEuclideanLin P w = 0 := by
        simp [w, map_sub, map_smul, hPHe0, hPe0]
      have hge := re_inner_ham_nonneg_of_fermiProj_zero hH w hPw
      have hw_ofLp : ∀ x : Box ![2, 2], w.ofLp x = if x = p01 ∨ x = p10 then (1 : ℂ) else 0 := by
        intro x
        have hHe : (Matrix.toEuclideanLin H e00).ofLp x = H x p00 := by
          rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single p00]
          · simp [he00_apply]
          · intro y _ hy; simp [he00_apply, hy]
          · intro h; exact absurd (Finset.mem_univ p00) h
        have hwe : w.ofLp x = H x p00 - (5 : ℂ) * e00.ofLp x := by
          change (Matrix.toEuclideanLin H e00).ofLp x - (5 : ℂ) * e00.ofLp x = _
          rw [hHe]
        rw [hwe, he00_apply]
        have hx_mem : x ∈ ({p00, p01, p10, p11} : Finset (Box ![2, 2])) := by
          rw [← huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem
        rcases hx_mem with rfl | rfl | rfl | rfl
        · simp [hH00, h01_ne.symm, h10_ne.symm]
        · have hadj : boxAdj ![2, 2] p01 p00 := by
            unfold boxAdj; rw [(boxDist ![2, 2]).symm]; exact hadj_00_01
          classical
          simp [H, staggeredGridHam, h01_ne, hadj]
        · have hadj : boxAdj ![2, 2] p10 p00 := by
            unfold boxAdj; rw [(boxDist ![2, 2]).symm]; exact hadj_00_10
          classical
          simp [H, staggeredGridHam, h10_ne, hadj]
        · have hnadj : ¬ boxAdj ![2, 2] p11 p00 := fun h => hnadj_00_11 (by
            unfold boxAdj at h ⊢; rw [(boxDist ![2, 2]).symm]; exact h)
          classical
          simp [H, staggeredGridHam, h11_ne, hnadj, h01_11.symm, h10_11.symm]
      have hH01_01 : H p01 p01 = -5 := by
        have hn : ¬ boxAdj ![2, 2] p01 p01 := by
          unfold boxAdj; rw [(boxDist ![2, 2]).self_eq_zero]; norm_num
        classical
        simp [H, staggeredGridHam, p01, hn]
      have hH10_10 : H p10 p10 = -5 := by
        have hn : ¬ boxAdj ![2, 2] p10 p10 := by
          unfold boxAdj; rw [(boxDist ![2, 2]).self_eq_zero]; norm_num
        classical
        simp [H, staggeredGridHam, p10, hn]
      have hH01_10 : H p01 p10 = 0 := by
        classical
        simp [H, staggeredGridHam, h01_10, hnadj_01_10]
      have hH10_01 : H p10 p01 = 0 := by
        have hn : ¬ boxAdj ![2, 2] p10 p01 := fun h => hnadj_01_10 (by
          unfold boxAdj at h ⊢; rw [(boxDist ![2, 2]).symm]; exact h)
        classical
        simp [H, staggeredGridHam, h01_10.symm, hn]
      have hsum4 : ∀ f : Box ![2, 2] → ℂ,
          ∑ x : Box ![2, 2], f x = f p00 + f p01 + f p10 + f p11 := fun f => by
        rw [huniv]
        simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
          h01_ne.symm, h10_ne.symm, h11_ne.symm, h01_10, h01_11, h10_11, or_self, not_false_eq_true]
        ring
      have hval : (inner ℂ w (Matrix.toEuclideanLin H w)).re = -10 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct, hsum4]
        simp only [Matrix.mulVec, dotProduct, hsum4, Pi.star_apply, hw_ofLp,
          h01_ne.symm, h10_ne.symm, h01_11.symm, h10_11.symm, or_self, ite_false,
          true_or, or_true, ite_true, hH01_01, hH10_10, hH01_10, hH10_01]
        norm_num
      linarith
    · have hPe0 : Matrix.toEuclideanLin P e00 = e00 := by
        apply WithLp.ofLp_injective
        ext x
        rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single p00]
        · simp only [he00_apply, ite_true, mul_one]
          by_cases hx : x = p00
          · rw [hx, h00, ite_eq_left_iff.mpr fun h => absurd rfl h]
          · rw [hcol_zero x hx, ite_eq_right_iff.mpr fun h => absurd h hx]
        · intro y _ hy; simp [he00_apply, hy]
        · intro h; exact absurd (Finset.mem_univ p00) h
      have hle := re_inner_ham_le_zero_of_fermiProj_fix hH e00 hPe0
      have hval : (inner ℂ e00 (Matrix.toEuclideanLin H e00)).re = 5 := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, ofLp_toEuclideanLin, dotProduct]
        rw [Finset.sum_eq_single p00]
        · simp only [Pi.star_apply, he00_apply, ite_true, star_one, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single p00]
          · simp [he00_apply, hH00]
          · intro y _ hy; simp [he00_apply, hy]
          · intro h; exact absurd (Finset.mem_univ p00) h
        · intro y _ hy; simp [he00_apply, hy]
        · intro h; exact absurd (Finset.mem_univ p00) h
      linarith
  exact ⟨hgap, hbd_card, hpos, hupper⟩

end ConcreteGappedWitnesses

section GaplessControl

def natDiff (a b : ℕ) : ℕ :=
  if a ≤ b then b - a else a - b

def ringDistNat (N : ℕ) (i j : Fin N) : ℕ :=
  min (natDiff i.val j.val) (N - natDiff i.val j.val)

private lemma ringDistNat_self (N : ℕ) (i : Fin N) :
    ringDistNat N i i = 0 := by
  unfold ringDistNat natDiff
  split_ifs <;> omega

private lemma ringDistNat_symm (N : ℕ) (i j : Fin N) :
    ringDistNat N i j = ringDistNat N j i := by
  unfold ringDistNat natDiff
  split_ifs <;> omega

private lemma ringDistNat_triangle (N : ℕ) (i j k : Fin N) :
    ringDistNat N i k ≤ ringDistNat N i j + ringDistNat N j k := by
  unfold ringDistNat natDiff
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  split_ifs <;> omega

def ringDist (N : ℕ) : SiteMetric (Fin N) where
  dist := fun i j => (ringDistNat N i j : ℝ)
  nonneg := fun _ _ => Nat.cast_nonneg _
  self_eq_zero := fun i => by rw [ringDistNat_self, Nat.cast_zero]
  symm := fun i j => by rw [ringDistNat_symm]
  triangle := fun i j k => by
    exact_mod_cast ringDistNat_triangle N i j k

def ringAdj (N : ℕ) (i j : Fin N) : Prop :=
  (ringDist N).dist i j = 1

open Classical in
def gaplessRingHam (L : ℕ) : Matrix (Fin (4 * L + 2)) (Fin (4 * L + 2)) ℂ :=
  Matrix.of fun i j => if ringAdj (4 * L + 2) i j then (-1 : ℂ) else 0

theorem gaplessRingHam_isHermitian (L : ℕ) :
    (gaplessRingHam L).IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, gaplessRingHam, Matrix.of_apply]
  have hsymm : ringAdj (4 * L + 2) j i ↔ ringAdj (4 * L + 2) i j := by
    unfold ringAdj
    rw [(ringDist (4 * L + 2)).symm]
  by_cases hadj : ringAdj (4 * L + 2) i j
  · simp [hadj, hsymm.mpr hadj]
  · simp [hadj, show ¬ ringAdj (4 * L + 2) j i from fun h => hadj (hsymm.mp h)]

theorem gaplessRingHam_finite_range (L : ℕ) (i j : Fin (4 * L + 2))
    (h : (1 : ℝ) < (ringDist (4 * L + 2)).dist i j) :
    gaplessRingHam L i j = 0 := by
  classical
  simp only [gaplessRingHam, Matrix.of_apply, ringAdj]
  exact ite_eq_right_iff.mpr fun heq => absurd heq (ne_of_gt h)

private lemma ringAdj_iff_next_or_prev {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ringAdj N i j ↔
      j = ⟨(i.val + 1) % N, Nat.mod_lt _ (by omega)⟩ ∨
      j = ⟨(i.val + N - 1) % N, Nat.mod_lt _ (by omega)⟩ := by
  have hi := i.isLt
  have hj := j.isLt
  have h1 : ringAdj N i j ↔ ringDistNat N i j = 1 := by
    unfold ringAdj ringDist
    exact Nat.cast_eq_one
  rw [h1, Fin.ext_iff, Fin.ext_iff]
  dsimp only
  unfold ringDistNat natDiff
  constructor
  · intro h
    by_cases hle : i.val ≤ j.val
    · rw [ite_eq_left_iff.mpr fun h' => absurd hle h'] at h
      have hcases : j.val - i.val = 1 ∨ N - (j.val - i.val) = 1 := by omega
      rcases hcases with h1 | h2
      · left
        rw [Nat.mod_eq_of_lt (by omega : i.val + 1 < N)]
        omega
      · right
        have hi0 : i.val = 0 := by omega
        have hjN : j.val = N - 1 := by omega
        simp [hi0, hjN, Nat.mod_eq_of_lt (by omega : N - 1 < N)]
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' hle] at h
      have hcases : i.val - j.val = 1 ∨ N - (i.val - j.val) = 1 := by omega
      rcases hcases with h1 | h2
      · right
        have hmod : (i.val + N - 1) % N = i.val - 1 := by
          have : i.val + N - 1 = (i.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod]; omega
      · left
        have hiN : i.val = N - 1 := by omega
        have hj0 : j.val = 0 := by omega
        have hmod : (i.val + 1) % N = 0 := by
          rw [show i.val + 1 = N by omega, Nat.mod_self]
        rw [hmod, hj0]
  · intro h
    rcases h with h | h
    · by_cases hiN : i.val + 1 < N
      · rw [Nat.mod_eq_of_lt hiN] at h
        split_ifs <;> omega
      · have hi1 : i.val + 1 = N := by omega
        rw [hi1, Nat.mod_self] at h
        split_ifs <;> omega
    · by_cases hi0 : i.val = 0
      · rw [hi0, zero_add, Nat.mod_eq_of_lt (by omega : N - 1 < N)] at h
        split_ifs <;> omega
      · have hmod : (i.val + N - 1) % N = i.val - 1 := by
          have : i.val + N - 1 = (i.val - 1) + N := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod] at h
        split_ifs <;> omega

theorem gaplessRingHam_hopping_bound (L : ℕ) (i : Fin (4 * L + 2)) :
    ∑ j ∈ Finset.univ.erase i, ‖gaplessRingHam L i j‖ ≤ 2 := by
  classical
  let p_next : Fin (4 * L + 2) := ⟨(i.val + 1) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
  let p_prev : Fin (4 * L + 2) := ⟨(i.val + (4 * L + 2) - 1) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
  have hsub : (Finset.univ.filter fun j => ringAdj (4 * L + 2) i j) ⊆ {p_next, p_prev} := by
    intro j hj
    have hadj := (Finset.mem_filter.mp hj).2
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact (ringAdj_iff_next_or_prev (by omega) i j).mp hadj
  have hcard : (Finset.univ.filter fun j => ringAdj (4 * L + 2) i j).card ≤ 2 :=
    (Finset.card_le_card hsub).trans Finset.card_le_two
  calc ∑ j ∈ Finset.univ.erase i, ‖gaplessRingHam L i j‖
      ≤ ∑ j : Fin (4 * L + 2), ‖gaplessRingHam L i j‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset i Finset.univ)
          fun _ _ _ => norm_nonneg _
    _ = ∑ _j ∈ Finset.univ.filter (fun j => ringAdj (4 * L + 2) i j), (1 : ℝ) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [gaplessRingHam, Matrix.of_apply]
        split_ifs <;> simp
    _ = ((Finset.univ.filter fun j => ringAdj (4 * L + 2) i j).card : ℝ) := by simp
    _ ≤ 2 := by exact_mod_cast hcard

private def ringPhase (N : ℕ) (m : ℤ) : ℂ :=
  Complex.exp (((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I)

private lemma ringPhase_zero (N : ℕ) : ringPhase N 0 = 1 := by
  simp [ringPhase]

private lemma ringPhase_add (N : ℕ) (a b : ℤ) :
    ringPhase N (a + b) = ringPhase N a * ringPhase N b := by
  unfold ringPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma ringPhase_neg (N : ℕ) (a : ℤ) :
    ringPhase N (-a) = star (ringPhase N a) := by
  unfold ringPhase
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

private lemma ringPhase_mul_nat (N : ℕ) (a : ℤ) (k : ℕ) :
    ringPhase N (a * (k : ℤ)) = (ringPhase N a) ^ k := by
  unfold ringPhase
  rw [← Complex.exp_natCast_mul]
  congr 1
  push_cast
  ring

private lemma ringPhase_add_mul_period {N : ℕ} (hN : 0 < N) (a c : ℤ) :
    ringPhase N (a + c * (N : ℤ)) = ringPhase N a := by
  rw [ringPhase_add]
  suffices h : ringPhase N (c * (N : ℤ)) = 1 by rw [h, mul_one]
  unfold ringPhase
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have harg : (2 * Real.pi * ((c * (N : ℤ) : ℤ) : ℝ) / (N : ℝ)) = (c : ℝ) * (2 * Real.pi) := by
    push_cast
    field_simp [hNne]
  rw [harg]
  have h2 : (((c : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (c : ℤ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h2, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]

private lemma ringPhase_norm (N : ℕ) (m : ℤ) : ‖ringPhase N m‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma ringPhase_eq_one_iff_of_fin {N : ℕ} (hN : 0 < N) (k l : Fin N) :
    ringPhase N ((k.val : ℤ) - (l.val : ℤ)) = 1 ↔ k = l := by
  constructor
  · intro h
    have hre := congrArg Complex.re h
    unfold ringPhase at hre
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re] at hre
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hlt1 : -(2 * Real.pi) < 2 * Real.pi * (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) / (N : ℝ) := by
      have hkl : -(N : ℝ) < (k.val : ℝ) - (l.val : ℝ) := by
        have hk := k.isLt; have hl := l.isLt
        have : (l.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hl
        linarith [Nat.cast_nonneg (α := ℝ) k.val]
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [lt_div_iff₀ hNpos]
      push_cast
      nlinarith
    have hlt2 : 2 * Real.pi * (((k.val : ℤ) - (l.val : ℤ) : ℤ) : ℝ) / (N : ℝ) < 2 * Real.pi := by
      have hkl : (k.val : ℝ) - (l.val : ℝ) < (N : ℝ) := by
        have hk := k.isLt
        have : (k.val : ℝ) < (N : ℝ) := Nat.cast_lt.mpr hk
        linarith [Nat.cast_nonneg (α := ℝ) l.val]
      have hpi : 0 < 2 * Real.pi := by positivity
      rw [div_lt_iff₀ hNpos]
      push_cast
      nlinarith
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hlt1 hlt2).mp hre
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hdiff : ((k.val : ℤ) - (l.val : ℤ) : ℝ) = 0 := by
      rw [div_eq_zero_iff] at hzero
      rcases hzero with hmul | hN0
      · rcases mul_eq_zero.mp hmul with h2 | hd
        · exact absurd h2 h2pi
        · exact_mod_cast hd
      · exact absurd hN0 hNpos.ne'
    apply Fin.ext
    have hkl_r : (k.val : ℝ) = (l.val : ℝ) := by push_cast at hdiff; linarith
    exact_mod_cast hkl_r
  · intro h; subst h; simp [ringPhase_zero]

private lemma sum_ringPhase_fin {N : ℕ} (hN : 0 < N) (k l : Fin N) :
    ∑ x : Fin N, ringPhase N ((x.val : ℤ) * ((k.val : ℤ) - (l.val : ℤ))) =
      if k = l then (N : ℂ) else 0 := by
  by_cases hkl : k = l
  · subst hkl
    simp [ringPhase_zero]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hkl)]
    set ω := ringPhase N ((k.val : ℤ) - (l.val : ℤ))
    have hω_ne : ω ≠ 1 := fun h => hkl ((ringPhase_eq_one_iff_of_fin hN k l).mp h)
    have hω_pow : ω ^ N = 1 := by
      rw [← ringPhase_mul_nat]
      have h1 : ((k.val : ℤ) - (l.val : ℤ)) * (N : ℤ) =
          0 + ((k.val : ℤ) - (l.val : ℤ)) * (N : ℤ) := by ring
      rw [h1, ringPhase_add_mul_period hN, ringPhase_zero]
    have hsum_eq : ∑ x : Fin N, ringPhase N ((x.val : ℤ) * ((k.val : ℤ) - (l.val : ℤ))) =
        ∑ x ∈ Finset.range N, ω ^ x := by
      rw [Fin.sum_univ_eq_sum_range (fun x : ℕ => ringPhase N ((x : ℤ) * ((k.val : ℤ) - (l.val : ℤ))))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [mul_comm, ringPhase_mul_nat]
    rw [hsum_eq]
    have hgeom := geom_sum_mul ω N
    rw [hω_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hω_ne)

private def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun x k =>
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ringPhase N ((x.val : ℤ) * (k.val : ℤ))

private lemma sin_le_self_of_nonneg {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  let f : ℝ → ℝ := fun t => t - Real.sin t
  have hmono : Monotone f := by
    apply monotone_of_deriv_nonneg
    · exact differentiable_id.sub Real.differentiable_sin
    · intro t
      have hd : HasDerivAt f (1 - Real.cos t) t :=
        (hasDerivAt_id t).sub (Real.hasDerivAt_sin t)
      rw [hd.deriv]
      linarith [Real.cos_le_one t]
  have h0 : f 0 ≤ f x := hmono hx
  simp only [f, Real.sin_zero, sub_zero] at h0
  linarith

private lemma dftMatrix_conjTranspose_mul {N : ℕ} (hN : 0 < N) :
    (dftMatrix N)ᴴ * dftMatrix N = 1 := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dftMatrix, Matrix.of_apply,
    Matrix.one_apply, star_mul, ← ringPhase_neg]
  have hsqrt : star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹) = (N : ℂ)⁻¹ := by
    rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (Nat.cast_nonneg N)]
    simp
  have hterm : ∀ x : Fin N,
      ringPhase N (-((x.val : ℤ) * (k.val : ℤ))) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ringPhase N ((x.val : ℤ) * (l.val : ℤ))) =
      (N : ℂ)⁻¹ * ringPhase N ((x.val : ℤ) * ((l.val : ℤ) - (k.val : ℤ))) := fun x => by
    calc ringPhase N (-((x.val : ℤ) * (k.val : ℤ))) * star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) *
          (((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ringPhase N ((x.val : ℤ) * (l.val : ℤ)))
        = (star ((Real.sqrt (N : ℝ) : ℂ)⁻¹) * ((Real.sqrt (N : ℝ) : ℂ)⁻¹)) *
          (ringPhase N (-((x.val : ℤ) * (k.val : ℤ))) * ringPhase N ((x.val : ℤ) * (l.val : ℤ))) := by
          ring
      _ = (N : ℂ)⁻¹ * ringPhase N (-((x.val : ℤ) * (k.val : ℤ)) + (x.val : ℤ) * (l.val : ℤ)) := by
          rw [hsqrt, ← ringPhase_add]
      _ = (N : ℂ)⁻¹ * ringPhase N ((x.val : ℤ) * ((l.val : ℤ) - (k.val : ℤ))) := by
          congr 2; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_ringPhase_fin hN l k]
  have hNne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hkl : k = l
  · subst hkl; simp [hNne]
  · simp [hkl, Ne.symm hkl]

private def ringDispersionDiag (L : ℕ) :
    Matrix (Fin (4 * L + 2)) (Fin (4 * L + 2)) ℂ :=
  Matrix.diagonal fun k =>
    ((-2 * Real.cos (2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) : ℝ) : ℂ)

private lemma ringDispersionDiag_isHermitian (L : ℕ) :
    (ringDispersionDiag L).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ringDispersionDiag, Matrix.diagonal_apply]
  by_cases hij : j = i
  · subst hij
    simp only [ite_true]
    rw [Complex.star_def, Complex.conj_ofReal]
  · simp [hij, Ne.symm hij]

private lemma gaplessRingHam_mul_dft (L : ℕ) (hL : 1 ≤ L) :
    gaplessRingHam L * dftMatrix (4 * L + 2) =
      dftMatrix (4 * L + 2) * ringDispersionDiag L := by
  classical
  ext x k
  rw [ringDispersionDiag, Matrix.mul_diagonal, Matrix.mul_apply]
  let x_next : Fin (4 * L + 2) := ⟨(x.val + 1) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
  let x_prev : Fin (4 * L + 2) := ⟨(x.val + (4 * L + 2) - 1) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
  have hne_np : x_next ≠ x_prev := by
    intro heq
    have hv := congrArg Fin.val heq
    simp only [x_next, x_prev] at hv
    have hx := x.isLt
    by_cases hx0 : x.val = 0
    · rw [hx0] at hv
      have h1 : (0 + 1) % (4 * L + 2) = 1 := Nat.mod_eq_of_lt (by omega : 0 + 1 < 4 * L + 2)
      have h2 : (0 + (4 * L + 2) - 1) % (4 * L + 2) = 4 * L + 2 - 1 := by
        rw [zero_add]; exact Nat.mod_eq_of_lt (by omega : 4 * L + 2 - 1 < 4 * L + 2)
      rw [h1, h2] at hv; omega
    · by_cases hxN : x.val + 1 = 4 * L + 2
      · have h1 : (x.val + 1) % (4 * L + 2) = 0 := by rw [hxN, Nat.mod_self]
        have h2 : (x.val + (4 * L + 2) - 1) % (4 * L + 2) = x.val - 1 := by
          rw [show x.val + (4 * L + 2) - 1 = (x.val - 1) + (4 * L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x.val - 1 < 4 * L + 2)]
        rw [h1, h2] at hv; omega
      · have h1 : (x.val + 1) % (4 * L + 2) = x.val + 1 :=
          Nat.mod_eq_of_lt (by omega : x.val + 1 < 4 * L + 2)
        have h2 : (x.val + (4 * L + 2) - 1) % (4 * L + 2) = x.val - 1 := by
          rw [show x.val + (4 * L + 2) - 1 = (x.val - 1) + (4 * L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : x.val - 1 < 4 * L + 2)]
        rw [h1, h2] at hv; omega
  have hsum_two : ∑ y : Fin (4 * L + 2), gaplessRingHam L x y * dftMatrix (4 * L + 2) y k =
      (-1 : ℂ) * dftMatrix (4 * L + 2) x_next k + (-1 : ℂ) * dftMatrix (4 * L + 2) x_prev k := by
    have hfilt : ∑ y : Fin (4 * L + 2), gaplessRingHam L x y * dftMatrix (4 * L + 2) y k =
        ∑ y ∈ ({x_next, x_prev} : Finset (Fin (4 * L + 2))),
          gaplessRingHam L x y * dftMatrix (4 * L + 2) y k := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
      have hny : ¬ ringAdj (4 * L + 2) x y := by
        intro hadj
        have hor := (ringAdj_iff_next_or_prev (by omega) x y).mp hadj
        exact hy (by simp only [Finset.mem_insert, Finset.mem_singleton]; exact hor)
      simp [gaplessRingHam, hny]
    rw [hfilt, Finset.sum_pair hne_np]
    have h1 : ringAdj (4 * L + 2) x x_next :=
      (ringAdj_iff_next_or_prev (by omega) x x_next).mpr (Or.inl rfl)
    have h2 : ringAdj (4 * L + 2) x x_prev :=
      (ringAdj_iff_next_or_prev (by omega) x x_prev).mpr (Or.inr rfl)
    simp [gaplessRingHam, h1, h2]
  rw [hsum_two]
  have hphase_next : ringPhase (4 * L + 2) ((x_next.val : ℤ) * (k.val : ℤ)) =
      ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) * ringPhase (4 * L + 2) (k.val : ℤ) := by
    have hx := x.isLt
    by_cases hxN : x.val + 1 < 4 * L + 2
    · have hv : x_next.val = x.val + 1 := Nat.mod_eq_of_lt hxN
      rw [hv, ← ringPhase_add]
      congr 1; push_cast; ring
    · have hv : x_next.val = 0 := by
        have : x.val + 1 = 4 * L + 2 := by omega
        simp [x_next, this]
      rw [hv, ← ringPhase_add]
      have harg : ((x.val : ℤ) * (k.val : ℤ) + (k.val : ℤ)) =
          0 + (k.val : ℤ) * ((4 * L + 2 : ℕ) : ℤ) := by
        have : (x.val : ℤ) + 1 = ((4 * L + 2 : ℕ) : ℤ) := by omega
        linarith [show ((x.val : ℤ) + 1) * (k.val : ℤ) =
          ((4 * L + 2 : ℕ) : ℤ) * (k.val : ℤ) by rw [this]]
      rw [harg, ringPhase_add_mul_period (by omega)]
      simp
  have hphase_prev : ringPhase (4 * L + 2) ((x_prev.val : ℤ) * (k.val : ℤ)) =
      ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) * ringPhase (4 * L + 2) (-(k.val : ℤ)) := by
    have hx := x.isLt
    by_cases hx0 : x.val = 0
    · have hv : x_prev.val = 4 * L + 2 - 1 := by
        simp [x_prev, hx0, Nat.mod_eq_of_lt (by omega : 4 * L + 2 - 1 < 4 * L + 2)]
      rw [hv, hx0, ← ringPhase_add]
      have harg : (((4 * L + 2 - 1 : ℕ) : ℤ) * (k.val : ℤ)) =
          ((0 : ℕ) : ℤ) * (k.val : ℤ) + -(k.val : ℤ) + (k.val : ℤ) * ((4 * L + 2 : ℕ) : ℤ) := by
        have : ((4 * L + 2 - 1 : ℕ) : ℤ) = ((4 * L + 2 : ℕ) : ℤ) - 1 := by omega
        rw [this]; ring
      rw [harg, ringPhase_add_mul_period (by omega)]
    · have hv : x_prev.val = x.val - 1 := by
        have : x.val + (4 * L + 2) - 1 = (x.val - 1) + (4 * L + 2) := by omega
        simp only [x_prev, this, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : x.val - 1 < 4 * L + 2)]
      rw [hv, ← ringPhase_add]
      congr 1
      have : ((x.val - 1 : ℕ) : ℤ) = (x.val : ℤ) - 1 := by omega
      rw [this]; ring
  have hcos : ringPhase (4 * L + 2) (k.val : ℤ) + ringPhase (4 * L + 2) (-(k.val : ℤ)) =
      ((2 * Real.cos (2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) : ℝ) : ℂ) := by
    rw [ringPhase_neg, Complex.star_def]
    apply Complex.ext
    · simp only [ringPhase, Complex.add_re, Complex.conj_re, Complex.exp_ofReal_mul_I_re,
        Complex.ofReal_re, Int.cast_natCast]
      ring
    · simp only [ringPhase, Complex.add_im, Complex.conj_im, Complex.exp_ofReal_mul_I_im,
        Complex.ofReal_im, Int.cast_natCast]
      ring
  simp only [dftMatrix, Matrix.of_apply, hphase_next, hphase_prev]
  have hlhs : (-1 : ℂ) * ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹ *
        (ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) * ringPhase (4 * L + 2) (k.val : ℤ))) +
      (-1 : ℂ) * ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹ *
        (ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) * ringPhase (4 * L + 2) (-(k.val : ℤ)))) =
      (Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹ * ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) *
        (-(ringPhase (4 * L + 2) (k.val : ℤ) + ringPhase (4 * L + 2) (-(k.val : ℤ)))) := by ring
  rw [hlhs, hcos]
  push_cast
  ring

theorem gaplessRingHam_gap_vanishes (ε : ℝ) (hε : 0 < ε) :
    ∃ (L : ℕ) (i : Fin (4 * L + 2)),
      1 ≤ L ∧ |(gaplessRingHam_isHermitian L).eigenvalues i| < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.pi / (2 * ε))
  let L : ℕ := max 1 M
  have hL : 1 ≤ L := le_max_left 1 M
  have hML : (M : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr (le_max_right 1 M)
  set H := gaplessRingHam L
  have hH := gaplessRingHam_isHermitian L
  let k₀ : Fin (4 * L + 2) := ⟨L, by omega⟩
  let lam₀ : ℝ := -2 * Real.cos (2 * Real.pi * (L : ℝ) / ((4 * L + 2 : ℕ) : ℝ))
  let v : EuclideanSpace ℂ (Fin (4 * L + 2)) := WithLp.toLp 2 (fun x => dftMatrix (4 * L + 2) x k₀)
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hnorm : (dftMatrix (4 * L + 2))ᴴ * dftMatrix (4 * L + 2) = 1 :=
      dftMatrix_conjTranspose_mul (by omega)
    have hdiag := congrFun₂ hnorm k₀ k₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hdiag
    have hzero : ∀ x : Fin (4 * L + 2), dftMatrix (4 * L + 2) x k₀ = 0 := fun x => by
      have := congrArg (fun u : EuclideanSpace ℂ (Fin (4 * L + 2)) => u.ofLp x) hv0
      exact this
    simp [hzero] at hdiag
  have hHv : Matrix.toEuclideanLin H v = (lam₀ : ℂ) • v := by
    have hHU := gaplessRingHam_mul_dft L hL
    apply WithLp.ofLp_injective
    ext x
    have hx := congrFun₂ hHU x k₀
    rw [ringDispersionDiag, Matrix.mul_diagonal, Matrix.mul_apply, mul_comm (dftMatrix (4 * L + 2) x k₀)] at hx
    simpa only [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, v, lam₀, k₀] using hx
  have hex_ev : ∃ i : Fin (4 * L + 2), hH.eigenvalues i = lam₀ := by
    by_contra hnone
    push Not at hnone
    set b := hH.eigenvectorBasis
    have hHh : Hᴴ = H := hH
    have hc0 : ∀ i : Fin (4 * L + 2), inner ℂ (b i) v = 0 := fun i => by
      have h1 : inner ℂ (b i) (Matrix.toEuclideanLin H v) = (lam₀ : ℂ) * inner ℂ (b i) v := by
        rw [hHv, inner_smul_right]
      have h2 : inner ℂ (b i) (Matrix.toEuclideanLin H v) =
          (hH.eigenvalues i : ℂ) * inner ℂ (b i) v := by
        rw [← inner_toEuclideanLin_conjTranspose H (b i) v, hHh,
          toEuclideanLin_eigenvectorBasis hH i, inner_smul_left, Complex.conj_ofReal]
      have hEq : (hH.eigenvalues i : ℂ) * inner ℂ (b i) v = (lam₀ : ℂ) * inner ℂ (b i) v :=
        h2.symm.trans h1
      have hdiff : ((hH.eigenvalues i : ℂ) - (lam₀ : ℂ)) * inner ℂ (b i) v = 0 := by
        linear_combination hEq
      have hne : (hH.eigenvalues i : ℂ) - (lam₀ : ℂ) ≠ 0 := by
        intro h0
        apply hnone i
        exact_mod_cast sub_eq_zero.mp h0
      exact (mul_eq_zero.mp hdiff).resolve_left hne
    have hv_zero : v = 0 := by
      rw [← b.sum_repr' v]
      exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
    exact hv_ne hv_zero
  obtain ⟨i, hi⟩ := hex_ev
  refine ⟨L, i, hL, ?_⟩
  rw [hi]
  have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
  have hangle : 2 * Real.pi * (L : ℝ) / ((4 * L + 2 : ℕ) : ℝ) =
      Real.pi / 2 - Real.pi / ((4 * L + 2 : ℕ) : ℝ) := by
    have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
    rw [hNval]
    have hne : 4 * (L : ℝ) + 2 ≠ 0 := by positivity
    field_simp [hne]; ring
  have hsin_nonneg : 0 ≤ Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
    exact div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ 4 * L + 2))
  have hlam_abs : |lam₀| = 2 * Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) := by
    simp only [lam₀, hangle, Real.cos_pi_div_two_sub, abs_mul, abs_neg,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hsin_nonneg]
  have hsin_le : Real.sin (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) ≤ Real.pi / ((4 * L + 2 : ℕ) : ℝ) :=
    sin_le_self_of_nonneg (by positivity)
  have hlt_eps : 2 * (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) < ε := by
    have hN_gt : 2 * Real.pi / ε < ((4 * L + 2 : ℕ) : ℝ) := by
      have h1 : Real.pi / (2 * ε) < (L : ℝ) := lt_of_lt_of_le hM hML
      have h2 : Real.pi < (L : ℝ) * (2 * ε) := (div_lt_iff₀ (by positivity)).mp h1
      have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
      rw [div_lt_iff₀ hε, hNval]
      nlinarith
    rw [show 2 * (Real.pi / ((4 * L + 2 : ℕ) : ℝ)) = 2 * Real.pi / ((4 * L + 2 : ℕ) : ℝ) by ring,
      div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hε).mp hN_gt
    linarith
  linarith

def ringInterval (L : ℕ) : Finset (Fin (4 * L + 2)) :=
  Finset.univ.filter fun i => i.val < L

def oddHarmonicSum (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range n, (1 : ℝ) / (2 * (m : ℝ) + 1)

theorem ringInterval_boundary_card_le_two (L : ℕ) :
    (innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card ≤ 2 := by
  classical
  cases L with
  | zero =>
    have hempty : innerBoundary (ringAdj 2) (ringInterval 0) = ∅ := by
      ext u
      simp [innerBoundary, ringInterval]
    simp [hempty]
  | succ L' =>
    let p0 : Fin (4 * (L' + 1) + 2) := ⟨0, by omega⟩
    let pL : Fin (4 * (L' + 1) + 2) := ⟨L', by omega⟩
    have hsub : innerBoundary (ringAdj (4 * (L' + 1) + 2)) (ringInterval (L' + 1)) ⊆ {p0, pL} := by
      intro u hu
      simp only [innerBoundary, Finset.mem_filter, ringInterval, Finset.mem_univ, true_and,
        Finset.mem_compl] at hu
      obtain ⟨hu_lt, y, hy_nlt, hadj⟩ := hu
      have hy_cases := (ringAdj_iff_next_or_prev (by omega) u y).mp hadj
      rw [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.ext_iff]
      by_contra hnot
      push Not at hnot
      have hu_mid : 0 < u.val ∧ u.val < L' := by
        simp only [p0, pL] at hnot
        omega
      rcases hy_cases with hy_eq | hy_eq
      · rw [hy_eq] at hy_nlt
        have hval : (u.val + 1) % (4 * (L' + 1) + 2) = u.val + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hval] at hy_nlt
        omega
      · rw [hy_eq] at hy_nlt
        have hval : (u.val + (4 * (L' + 1) + 2) - 1) % (4 * (L' + 1) + 2) = u.val - 1 := by
          rw [show u.val + (4 * (L' + 1) + 2) - 1 = (u.val - 1) + (4 * (L' + 1) + 2) by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        simp only [hval] at hy_nlt
        omega
    exact (Finset.card_le_card hsub).trans Finset.card_le_two

private lemma cfc_diagonal_ofReal {V : Type*} [Fintype V] [DecidableEq V]
    (d : V → ℝ) (f : ℝ → ℝ) :
    cfc f (Matrix.diagonal fun k => (d k : ℂ)) =
      Matrix.diagonal fun k => (f (d k) : ℂ) := by
  let D : Matrix V V ℂ := Matrix.diagonal fun k => (d k : ℂ)
  have hD : D.IsHermitian := by
    ext i j
    simp only [Matrix.conjTranspose_apply, D, Matrix.diagonal_apply]
    by_cases hij : j = i
    · subst hij
      simp only [ite_true]
      rw [Complex.star_def, Complex.conj_ofReal]
    · simp [hij, Ne.symm hij]
  ext i j
  let ej : EuclideanSpace ℂ V := WithLp.toLp 2 (fun x => if x = j then (1 : ℂ) else 0)
  have hej : Matrix.toEuclideanLin D ej = (d j : ℂ) • ej := by
    apply WithLp.ofLp_injective
    ext x
    simp only [D, ofLp_toEuclideanLin, Matrix.mulVec_diagonal]
    change (d x : ℂ) * (if x = j then 1 else 0) = (d j : ℂ) * (if x = j then 1 else 0)
    by_cases hxj : x = j
    · subst hxj; simp
    · simp [hxj]
  have hcfc := hD.toEuclideanLin_cfc_apply_of_apply_eq_smul f hej
  have hi := congrArg (fun u : EuclideanSpace ℂ V => u.ofLp i) hcfc
  have hlhs : (Matrix.toEuclideanLin (cfc f D) ej).ofLp i = cfc f D i j := by
    rw [ofLp_toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro k _ hk; simp [ej, hk]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hlhs] at hi
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ej] at hi
  simp only [Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simpa using hi
  · simpa [hij] using hi

private lemma norm_exp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hpi_ge_two : (2 : ℝ) ≤ Real.pi := by
    have h1 := sin_le_self_of_nonneg (show 0 ≤ Real.pi / 2 by positivity)
    rw [Real.sin_pi_div_two] at h1
    linarith
  have habs_sin : ∀ x : ℝ, |Real.sin x| ≤ |x| := fun x => by
    have hnonneg : ∀ y : ℝ, 0 ≤ y → |Real.sin y| ≤ y := fun y hy => by
      by_cases hpi : y ≤ Real.pi
      · rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy hpi)]
        exact sin_le_self_of_nonneg hy
      · have h1 := Real.abs_sin_le_one y
        linarith
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]; exact hnonneg x hx
    · have hnx : 0 ≤ -x := by linarith
      rw [abs_of_neg (lt_of_not_ge hx), ← abs_neg, ← Real.sin_neg]
      exact hnonneg (-x) hnx
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ |θ| ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.one_re, Complex.one_im, sub_zero]
    have htrig : (Real.cos θ - 1) * (Real.cos θ - 1) + Real.sin θ * Real.sin θ =
        4 * (Real.sin (θ / 2)) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ
      have h2 := Real.cos_two_mul (θ / 2)
      have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      nlinarith
    rw [htrig]
    have hsin : |Real.sin (θ / 2)| ≤ |θ / 2| := habs_sin (θ / 2)
    have hsq2 : (Real.sin (θ / 2)) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) hsin 2
    rw [sq_abs]
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma ring_fermiProj_entry_lower_bound (L : ℕ) (hL : 1 ≤ L)
    (x y : Fin (4 * L + 2)) (m : ℕ)
    (hdiff : y.val = x.val + (2 * m + 1)) :
    (1 : ℝ) / (Real.pi * ((2 * m + 1 : ℕ) : ℝ)) ≤
      ‖fermiProj (gaplessRingHam L) 0 x y‖ := by
  classical
  let N := 4 * L + 2
  set H := gaplessRingHam L
  have hH := gaplessRingHam_isHermitian L
  let U := dftMatrix (4 * L + 2)
  let D := ringDispersionDiag L
  have hD := ringDispersionDiag_isHermitian L
  have hHU := gaplessRingHam_mul_dft L hL
  have hPU : fermiProj H 0 * U = U * cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D :=
    hH.cfc_mul_eq_mul_cfc hD hHU _
  have hUU : U * Uᴴ = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, dftMatrix, Matrix.of_apply,
      Matrix.one_apply, star_mul, ← ringPhase_neg]
    have hsqrt : ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
        star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((4 * L + 2 : ℕ) : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg (4 * L + 2))]
      simp
    have hterm : ∀ k : Fin (4 * L + 2),
        ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) * ringPhase (4 * L + 2) ((a.val : ℤ) * (k.val : ℤ)) *
          (ringPhase (4 * L + 2) (-((b.val : ℤ) * (k.val : ℤ))) *
            star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹)) =
        ((4 * L + 2 : ℕ) : ℂ)⁻¹ * ringPhase (4 * L + 2) ((k.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))) :=
      fun k => by
        calc ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
              ringPhase (4 * L + 2) ((a.val : ℤ) * (k.val : ℤ)) *
              (ringPhase (4 * L + 2) (-((b.val : ℤ) * (k.val : ℤ))) *
                star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹))
            = (((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
                star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹)) *
              (ringPhase (4 * L + 2) ((a.val : ℤ) * (k.val : ℤ)) *
                ringPhase (4 * L + 2) (-((b.val : ℤ) * (k.val : ℤ)))) := by ring
          _ = ((4 * L + 2 : ℕ) : ℂ)⁻¹ *
              ringPhase (4 * L + 2) ((a.val : ℤ) * (k.val : ℤ) + -((b.val : ℤ) * (k.val : ℤ))) := by
              rw [hsqrt, ← ringPhase_add]
          _ = ((4 * L + 2 : ℕ) : ℂ)⁻¹ *
              ringPhase (4 * L + 2) ((k.val : ℤ) * ((a.val : ℤ) - (b.val : ℤ))) := by
              congr 2; ring
    simp_rw [hterm, ← Finset.mul_sum, sum_ringPhase_fin (by omega) a b]
    have hNne : ((4 * L + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    by_cases hab : a = b
    · subst hab
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ite_eq_left_iff.mpr (fun h => absurd rfl h),
        inv_mul_cancel₀ hNne]
    · simp [hab]
  have hP_eq : fermiProj H 0 =
      U * cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D * Uᴴ := by
    calc fermiProj H 0 = fermiProj H 0 * (U * Uᴴ) := by rw [hUU, Matrix.mul_one]
      _ = (fermiProj H 0 * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = U * cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D * Uᴴ := by rw [hPU]
  have hcfcD : cfc ((Set.Iic (0 : ℝ)).indicator (1 : ℝ → ℝ)) D =
      Matrix.diagonal fun k : Fin (4 * L + 2) =>
        if k.val ≤ L ∨ 3 * L + 2 ≤ k.val then (1 : ℂ) else 0 := by
    rw [show D = Matrix.diagonal (fun k : Fin (4 * L + 2) =>
        ((-2 * Real.cos (2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) : ℝ) : ℂ)) from rfl,
      cfc_diagonal_ofReal]
    congr 1; ext k
    set θ := 2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ)
    have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
    have hNval : ((4 * L + 2 : ℕ) : ℝ) = 4 * (L : ℝ) + 2 := by push_cast; ring
    have hcos_iff : -2 * Real.cos θ ≤ 0 ↔ k.val ≤ L ∨ 3 * L + 2 ≤ k.val := by
      constructor
      · intro hle
        by_contra hnot
        push Not at hnot
        have hk1 : L + 1 ≤ k.val := by omega
        have hk2 : k.val ≤ 3 * L + 1 := by omega
        have hlo : Real.pi / 2 < θ := by
          have hk1r : (L : ℝ) + 1 ≤ (k.val : ℝ) := by exact_mod_cast hk1
          rw [show θ = 2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
            lt_div_iff₀ hNpos, hNval]
          nlinarith [Real.pi_pos]
        have hhi : θ < 3 * Real.pi / 2 := by
          have hk2r : (k.val : ℝ) ≤ 3 * (L : ℝ) + 1 := by exact_mod_cast hk2
          rw [show θ = 2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
            div_lt_iff₀ hNpos, hNval]
          nlinarith [Real.pi_pos]
        have hpos : 0 < Real.cos (θ - Real.pi) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
        rw [Real.cos_sub_pi] at hpos
        linarith
      · intro hor
        rcases hor with hk | hk
        · have hkr : (k.val : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hk
          have h0 : -(Real.pi / 2) ≤ θ := by
            have : 0 ≤ θ := by positivity
            linarith [Real.pi_pos]
          have h1 : θ ≤ Real.pi / 2 := by
            rw [show θ = 2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
              div_le_iff₀ hNpos, hNval]
            nlinarith [Real.pi_pos]
          have hcos := Real.cos_nonneg_of_mem_Icc ⟨h0, h1⟩
          linarith
        · have hkr : 3 * (L : ℝ) + 2 ≤ (k.val : ℝ) := by exact_mod_cast hk
          have hklt : (k.val : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := Nat.cast_lt.mpr k.isLt
          have h0 : -(Real.pi / 2) ≤ θ - 2 * Real.pi := by
            have : 3 * Real.pi / 2 ≤ θ := by
              rw [show θ = 2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
                le_div_iff₀ hNpos, hNval]
              nlinarith [Real.pi_pos]
            linarith
          have h1 : θ - 2 * Real.pi ≤ Real.pi / 2 := by
            have : θ ≤ 2 * Real.pi := by
              rw [show θ = 2 * Real.pi * (k.val : ℝ) / ((4 * L + 2 : ℕ) : ℝ) from rfl,
                div_le_iff₀ hNpos]
              nlinarith [Real.pi_pos]
            linarith [Real.pi_pos]
          have hcos := Real.cos_nonneg_of_mem_Icc ⟨h0, h1⟩
          rw [Real.cos_sub_two_pi] at hcos
          linarith
    simp only [Set.indicator, Set.mem_Iic, Pi.one_apply, hcos_iff]
    split_ifs <;> simp
  set S_occ : Finset (Fin (4 * L + 2)) :=
    Finset.univ.filter fun k : Fin (4 * L + 2) => k.val ≤ L ∨ 3 * L + 2 ≤ k.val
  let r : ℕ := 2 * m + 1
  have hP_xy : ((4 * L + 2 : ℕ) : ℂ) * fermiProj H 0 x y =
      ∑ k ∈ S_occ, ringPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ)) := by
    have hent := congrFun₂ hP_eq x y
    rw [hcfcD] at hent
    rw [Matrix.mul_apply] at hent
    have hsqrt : ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
        star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) = ((4 * L + 2 : ℕ) : ℂ)⁻¹ := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (Nat.cast_nonneg (4 * L + 2))]
      simp
    have hterm : ∀ k : Fin (4 * L + 2),
        (U * Matrix.diagonal fun k : Fin (4 * L + 2) =>
          if k.val ≤ L ∨ 3 * L + 2 ≤ k.val then (1 : ℂ) else 0) x k * Uᴴ k y =
        if k.val ≤ L ∨ 3 * L + 2 ≤ k.val then
          ((4 * L + 2 : ℕ) : ℂ)⁻¹ * ringPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ))
        else 0 := fun k => by
      rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply]
      split_ifs with hk
      · simp only [U, dftMatrix, Matrix.of_apply, mul_one, star_mul, ← ringPhase_neg]
        calc ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
              ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) *
              (ringPhase (4 * L + 2) (-((y.val : ℤ) * (k.val : ℤ))) *
                star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹))
            = (((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹) *
                star ((Real.sqrt ((4 * L + 2 : ℕ) : ℝ) : ℂ)⁻¹)) *
              (ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ)) *
                ringPhase (4 * L + 2) (-((y.val : ℤ) * (k.val : ℤ)))) := by ring
          _ = ((4 * L + 2 : ℕ) : ℂ)⁻¹ *
              ringPhase (4 * L + 2) ((x.val : ℤ) * (k.val : ℤ) + -((y.val : ℤ) * (k.val : ℤ))) := by
              rw [hsqrt, ← ringPhase_add]
          _ = ((4 * L + 2 : ℕ) : ℂ)⁻¹ * ringPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ)) := by
              congr 2
              have hxy : (y.val : ℤ) = (x.val : ℤ) + (r : ℤ) := by exact_mod_cast hdiff
              rw [hxy]; ring
      · simp
    rw [hent]
    simp_rw [hterm]
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    have hNne : ((4 * L + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← mul_assoc, mul_inv_cancel₀ hNne, one_mul]
  let φ : ℕ → Fin (4 * L + 2) := fun j => ⟨(3 * L + 2 + j) % (4 * L + 2), Nat.mod_lt _ (by omega)⟩
  have hφ_inj : Set.InjOn φ ↑(Finset.range (2 * L + 1)) := by
    intro a ha b hb hab
    have ha' : a < 2 * L + 1 := Finset.mem_range.mp (Finset.mem_coe.mp ha)
    have hb' : b < 2 * L + 1 := Finset.mem_range.mp (Finset.mem_coe.mp hb)
    have hv := congrArg Fin.val hab
    simp only [φ] at hv
    by_cases haL : a < L <;> by_cases hbL : b < L
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_of_lt (by omega),
        show 3 * L + 2 + b = (b - L) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show 3 * L + 2 + a = (a - L) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [show 3 * L + 2 + a = (a - L) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega),
        show 3 * L + 2 + b = (b - L) + (4 * L + 2) by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hφ_img : Finset.image φ (Finset.range (2 * L + 1)) = S_occ := by
    ext k
    simp only [Finset.mem_image, Finset.mem_range, S_occ, Finset.mem_filter, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨j, hj, rfl⟩
      by_cases hjL : j < L
      · right
        have hval : (φ j).val = 3 * L + 2 + j := Nat.mod_eq_of_lt (by omega)
        omega
      · left
        have hval : (φ j).val = j - L := by
          simp only [φ]
          rw [show 3 * L + 2 + j = (j - L) + (4 * L + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega)]
        omega
    · intro hk
      rcases hk with hk | hk
      · refine ⟨k.val + L, by omega, Fin.ext ?_⟩
        simp only [φ]
        rw [show 3 * L + 2 + (k.val + L) = k.val + (4 * L + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      · refine ⟨k.val - (3 * L + 2), by have := k.isLt; omega, Fin.ext ?_⟩
        simp only [φ]
        have := k.isLt
        rw [show 3 * L + 2 + (k.val - (3 * L + 2)) = k.val by omega, Nat.mod_eq_of_lt (by omega)]
  set q : ℂ := ringPhase (4 * L + 2) (-(r : ℤ))
  have hsum_geom : ∑ k ∈ S_occ, ringPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ)) =
      ringPhase (4 * L + 2) ((r : ℤ) * (L : ℤ)) * ∑ j ∈ Finset.range (2 * L + 1), q ^ j := by
    rw [← hφ_img, Finset.sum_image
      (f := fun k : Fin (4 * L + 2) => ringPhase (4 * L + 2) (-(r : ℤ) * (k.val : ℤ)))
      (fun a ha b hb h => hφ_inj ha hb h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < 2 * L + 1 := Finset.mem_range.mp hj
    rw [← ringPhase_mul_nat, ← ringPhase_add]
    by_cases hjL : j < L
    · have hval : (φ j).val = 3 * L + 2 + j := Nat.mod_eq_of_lt (by omega)
      rw [hval]
      have harg : -(r : ℤ) * ((3 * L + 2 + j : ℕ) : ℤ) =
          ((r : ℤ) * (L : ℤ) + -(r : ℤ) * (j : ℤ)) + (-(r : ℤ)) * ((4 * L + 2 : ℕ) : ℤ) := by
        push_cast; ring
      rw [harg, ringPhase_add_mul_period (by omega)]
    · have hval : (φ j).val = j - L := by
        simp only [φ]
        rw [show 3 * L + 2 + j = (j - L) + (4 * L + 2) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [hval]
      congr 1
      have : ((j - L : ℕ) : ℤ) = (j : ℤ) - (L : ℤ) := by omega
      rw [this]; ring
  have hq_pow : q ^ (2 * L + 1) = -1 := by
    rw [← ringPhase_mul_nat]
    unfold ringPhase
    have harg : 2 * Real.pi * ((-(r : ℤ) * ((2 * L + 1 : ℕ) : ℤ) : ℤ) : ℝ) /
        ((4 * L + 2 : ℕ) : ℝ) = -((r : ℝ) * Real.pi) := by
      have hNval : ((4 * L + 2 : ℕ) : ℝ) = 2 * ((2 * (L : ℝ) + 1)) := by push_cast; ring
      have hne : 2 * (L : ℝ) + 1 ≠ 0 := by positivity
      rw [hNval]
      push_cast
      field_simp [hne]
    rw [harg]
    have hsin_2pi : ∀ n : ℕ, Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := fun n => by
      induction n with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.sin_add_two_pi, ih]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re, Complex.neg_re, Complex.one_re, Real.cos_neg]
      have hcos : Real.cos ((r : ℝ) * Real.pi) = -1 := by
        have hr_eq : (r : ℝ) * Real.pi = (m : ℕ) * (2 * Real.pi) + Real.pi := by
          push_cast [r]; ring
        rw [hr_eq, Real.cos_add_pi, Real.cos_nat_mul_two_pi]
      exact hcos
    · rw [Complex.exp_ofReal_mul_I_im, Complex.neg_im, Complex.one_im, neg_zero, Real.sin_neg]
      have hsin : Real.sin ((r : ℝ) * Real.pi) = 0 := by
        have hr_eq : (r : ℝ) * Real.pi = (m : ℕ) * (2 * Real.pi) + Real.pi := by
          push_cast [r]; ring
        rw [hr_eq, Real.sin_add_pi, hsin_2pi m, neg_zero]
      rw [hsin, neg_zero]
  have hprod : ((4 * L + 2 : ℕ) : ℂ) * fermiProj H 0 x y * (q - 1) =
      ringPhase (4 * L + 2) ((r : ℤ) * (L : ℤ)) * (-2) := by
    rw [hP_xy, hsum_geom, mul_assoc, geom_sum_mul, hq_pow]
    ring
  have hnorm_eq : ((4 * L + 2 : ℕ) : ℝ) * ‖fermiProj H 0 x y‖ * ‖q - 1‖ = 2 := by
    have h1 := congrArg norm hprod
    have h2 : ‖(-2 : ℂ)‖ = 2 := by
      rw [norm_neg, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    simp only [norm_mul, Complex.norm_natCast, ringPhase_norm, one_mul, h2] at h1
    exact h1
  have hq_le : ‖q - 1‖ ≤ 2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
    have h1 := norm_exp_ofReal_mul_I_sub_one_le
      (2 * Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ))
    have habs : |2 * Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ)| =
        2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ) := by
      have hneg : 2 * Real.pi * ((-(r : ℤ) : ℤ) : ℝ) / ((4 * L + 2 : ℕ) : ℝ) =
          -(2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) := by push_cast; ring
      rw [hneg, abs_neg, abs_of_nonneg (by positivity)]
    exact h1.trans habs.le
  have h2_le : 2 ≤ 2 * Real.pi * (r : ℝ) * ‖fermiProj H 0 x y‖ := by
    have hNpos : (0 : ℝ) < ((4 * L + 2 : ℕ) : ℝ) := by positivity
    calc (2 : ℝ) = ((4 * L + 2 : ℕ) : ℝ) * ‖fermiProj H 0 x y‖ * ‖q - 1‖ := hnorm_eq.symm
      _ ≤ ((4 * L + 2 : ℕ) : ℝ) * ‖fermiProj H 0 x y‖ *
            (2 * Real.pi * (r : ℝ) / ((4 * L + 2 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hq_le (by positivity)
      _ = 2 * Real.pi * (r : ℝ) * ‖fermiProj H 0 x y‖ := by
          field_simp [hNpos.ne']
  have hden_pos : 0 < Real.pi * (r : ℝ) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    exact mul_pos Real.pi_pos hr_pos
  rw [div_le_iff₀ hden_pos]
  linarith

theorem gapless_ring_log_lower_bound (L : ℕ) (hL : 1 ≤ L) :
    (4 * Real.log 2 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2) ≤
      fermiTraceFunctional (fermiProj (gaplessRingHam L) 0) (ringInterval L) := by
  classical
  set P := fermiProj (gaplessRingHam L) 0
  have hP : IsOrthogonalProj P := fermiProj_isOrthogonalProj _ (gaplessRingHam_isHermitian L) 0
  have hbil := (fermiTraceFunctional_bilateral_bounds P hP (ringInterval L)).1
  have hsum_low : (1 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2) ≤
      ∑ x ∈ ringInterval L, ∑ y ∈ (ringInterval L)ᶜ, ‖P x y‖ ^ 2 := by
    let idx : Finset ((_ : ℕ) × ℕ) :=
      (Finset.range ((L + 1) / 2)).sigma fun m => Finset.range (2 * m + 1)
    let embed : ((_ : ℕ) × ℕ) → Fin (4 * L + 2) × Fin (4 * L + 2) := fun p =>
      if h : p.1 < (L + 1) / 2 ∧ p.2 < 2 * p.1 + 1 then
        (⟨L - (2 * p.1 + 1) + p.2, by omega⟩, ⟨L + p.2, by omega⟩)
      else (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hmaps : ∀ p ∈ idx, embed p ∈ ringInterval L ×ˢ (ringInterval L)ᶜ := by
      intro p hp
      simp only [idx, Finset.mem_sigma, Finset.mem_range] at hp
      have hcond : p.1 < (L + 1) / 2 ∧ p.2 < 2 * p.1 + 1 := hp
      simp only [embed, hcond, and_self, dite_true, Finset.mem_product, ringInterval,
        Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl]
      omega
    have hinj : Set.InjOn embed ↑idx := by
      rintro ⟨m1, j1⟩ hp ⟨m2, j2⟩ hq hpq
      simp only [Finset.mem_coe, idx, Finset.mem_sigma, Finset.mem_range] at hp hq
      simp only [embed, hp, hq, and_self, dite_true, Prod.mk.injEq, Fin.ext_iff] at hpq
      simp only [Sigma.mk.injEq, heq_eq_eq]
      exact ⟨by omega, by omega⟩
    have hterm_ge : ∀ p ∈ idx,
        (1 : ℝ) / (Real.pi ^ 2 * ((2 * p.1 + 1 : ℕ) : ℝ) ^ 2) ≤
          ‖P (embed p).1 (embed p).2‖ ^ 2 := by
      intro p hp
      simp only [idx, Finset.mem_sigma, Finset.mem_range] at hp
      have h1 := ring_fermiProj_entry_lower_bound L hL (embed p).1 (embed p).2 p.1
        (by simp only [embed, hp, and_self, dite_true]; omega)
      have hsq := pow_le_pow_left₀ (by positivity) h1 2
      rw [div_pow, one_pow, mul_pow] at hsq
      exact hsq
    calc (1 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2)
        = ∑ m ∈ Finset.range ((L + 1) / 2),
            ∑ _j ∈ Finset.range (2 * m + 1),
              (1 : ℝ) / (Real.pi ^ 2 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) := by
          unfold oddHarmonicSum
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hne : (2 * (m : ℝ) + 1) ≠ 0 := by positivity
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          push_cast
          field_simp [hne, hpi]
      _ = ∑ p ∈ idx, (1 : ℝ) / (Real.pi ^ 2 * ((2 * p.1 + 1 : ℕ) : ℝ) ^ 2) := by
          rw [Finset.sum_sigma']
      _ ≤ ∑ p ∈ idx, ‖P (embed p).1 (embed p).2‖ ^ 2 := Finset.sum_le_sum hterm_ge
      _ = ∑ q ∈ Finset.image embed idx, ‖P q.1 q.2‖ ^ 2 :=
          (Finset.sum_image (f := fun q : Fin (4 * L + 2) × Fin (4 * L + 2) => ‖P q.1 q.2‖ ^ 2)
            (fun a ha b hb h => hinj ha hb h)).symm
      _ ≤ ∑ q ∈ ringInterval L ×ˢ (ringInterval L)ᶜ, ‖P q.1 q.2‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.image_subset_iff.mpr hmaps) (fun _ _ _ => sq_nonneg _)
      _ = ∑ x ∈ ringInterval L, ∑ y ∈ (ringInterval L)ᶜ, ‖P x y‖ ^ 2 :=
          Finset.sum_product _ _ _
  have hlog2 : 0 ≤ 4 * Real.log 2 := by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); linarith
  calc (4 * Real.log 2 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2)
      = (4 * Real.log 2) * ((1 / Real.pi ^ 2) * oddHarmonicSum ((L + 1) / 2)) := by ring
    _ ≤ (4 * Real.log 2) * ∑ x ∈ ringInterval L, ∑ y ∈ (ringInterval L)ᶜ, ‖P x y‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_low hlog2
    _ ≤ fermiTraceFunctional P (ringInterval L) := hbil

private lemma oddHarmonicSum_two_pow_ge (k : ℕ) :
    (k : ℝ) / 4 ≤ oddHarmonicSum (2 ^ k) := by
  induction k with
  | zero =>
    simp [oddHarmonicSum]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    unfold oddHarmonicSum at ih ⊢
    rw [hpow, Finset.sum_range_add]
    have hblock : (1 : ℝ) / 4 ≤
        ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 * ((2 ^ k + j : ℕ) : ℝ) + 1) := by
      have hterm : ∀ j ∈ Finset.range (2 ^ k),
          (1 : ℝ) / (4 * ((2 ^ k : ℕ) : ℝ)) ≤
            (1 : ℝ) / (2 * ((2 ^ k + j : ℕ) : ℝ) + 1) := fun j hj => by
        have hj' : j < 2 ^ k := Finset.mem_range.mp hj
        have hpos : (0 : ℝ) < 2 * ((2 ^ k + j : ℕ) : ℝ) + 1 := by positivity
        have hle : 2 * ((2 ^ k + j : ℕ) : ℝ) + 1 ≤ 4 * ((2 ^ k : ℕ) : ℝ) := by
          have : 2 * (2 ^ k + j) + 1 ≤ 4 * 2 ^ k := by omega
          exact_mod_cast this
        exact one_div_le_one_div_of_le hpos hle
      calc (1 : ℝ) / 4 = ∑ _j ∈ Finset.range (2 ^ k), (1 : ℝ) / (4 * ((2 ^ k : ℕ) : ℝ)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            have hne : ((2 ^ k : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
        _ ≤ ∑ j ∈ Finset.range (2 ^ k), (1 : ℝ) / (2 * ((2 ^ k + j : ℕ) : ℝ) + 1) :=
            Finset.sum_le_sum hterm
    push_cast at hblock ⊢
    linarith

theorem gapless_ring_no_uniform_area_law :
    ¬ ∃ C : ℝ, ∀ (L : ℕ), 1 ≤ L →
      fermiTraceFunctional (fermiProj (gaplessRingHam L) 0) (ringInterval L) ≤
        C * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) := by
  rintro ⟨C, hC⟩
  let C' : ℝ := max C 0
  have hC_le : C ≤ C' := le_max_left C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hcoeff_pos : 0 < 4 * Real.log 2 / Real.pi ^ 2 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
    positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (8 * C' / (4 * Real.log 2 / Real.pi ^ 2))
  let L : ℕ := 2 * (2 ^ k)
  have hL : 1 ≤ L := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    omega
  have hhalf : (L + 1) / 2 = 2 ^ k := by omega
  have hlow := gapless_ring_log_lower_bound L hL
  rw [hhalf] at hlow
  have hharm := oddHarmonicSum_two_pow_ge k
  have hbd : ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) ≤ 2 := by
    exact_mod_cast ringInterval_boundary_card_le_two L
  have hupper := hC L hL
  have hupper2 : C * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) ≤ 2 * C' := by
    calc C * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ)
        ≤ C' * ((innerBoundary (ringAdj (4 * L + 2)) (ringInterval L)).card : ℝ) :=
          mul_le_mul_of_nonneg_right hC_le (Nat.cast_nonneg _)
      _ ≤ C' * 2 := mul_le_mul_of_nonneg_left hbd hC'_nonneg
      _ = 2 * C' := mul_comm _ _
  have hgt : 2 * C' < (4 * Real.log 2 / Real.pi ^ 2) * ((k : ℝ) / 4) := by
    have h1 := (div_lt_iff₀ hcoeff_pos).mp hk
    linarith
  have hle_k : (4 * Real.log 2 / Real.pi ^ 2) * ((k : ℝ) / 4) ≤
      (4 * Real.log 2 / Real.pi ^ 2) * oddHarmonicSum (2 ^ k) :=
    mul_le_mul_of_nonneg_left hharm hcoeff_pos.le
  linarith

end GaplessControl

assert_pure_kernel binaryLogFun
assert_pure_kernel binaryLogFun_symm
assert_pure_kernel binaryLogFun_zero
assert_pure_kernel binaryLogFun_one
assert_pure_kernel binaryLogFun_half
assert_pure_kernel binaryLogFun_nonneg
assert_pure_kernel four_mul_log_two_mul_le_binaryLogFun
assert_pure_kernel binaryLogFun_le_two_mul_log_two_mul_sqrt
assert_pure_kernel IsOrthogonalProj
assert_pure_kernel principalBlock
assert_pure_kernel principalBlock_isHermitian
assert_pure_kernel fermiTraceFunctional
assert_pure_kernel fermiTraceFunctional_eq_sum_eigenvalues
assert_pure_kernel fermiTraceFunctional_nonneg
assert_pure_kernel fermiTraceFunctional_bilateral_bounds
assert_pure_kernel halfProj2
assert_pure_kernel bilateral_bounds_sharp_witness
assert_pure_kernel SiteMetric
assert_pure_kernel fermiProj
assert_pure_kernel fermiProj_isOrthogonalProj
assert_pure_kernel combesThomasDecayRate
assert_pure_kernel combesThomasDecayRate_pos
assert_pure_kernel combesThomas_fermiProj_decay
assert_pure_kernel combesThomas_fermiProj_decay_explicit
assert_pure_kernel innerBoundary
assert_pure_kernel fermiTraceFunctional_area_law_of_decay
assert_pure_kernel Box
assert_pure_kernel boxDist
assert_pure_kernel boxAdj
assert_pure_kernel oneDimExpSumBound
assert_pure_kernel boxAreaLawConst
assert_pure_kernel oneDimExpSumBound_pos
assert_pure_kernel boxAreaLawConst_pos
assert_pure_kernel box_boundary_crossing
assert_pure_kernel box_exp_sum_le
assert_pure_kernel gapped_free_fermion_box_area_law
assert_pure_kernel gapped_free_fermion_box_area_law_uniform
assert_pure_kernel chainDist
assert_pure_kernel chainAdj
assert_pure_kernel sshModel_spectral_gap
assert_pure_kernel sshModel_finite_range
assert_pure_kernel sshModel_hopping_bound
assert_pure_kernel sshModel_uniform_area_law
assert_pure_kernel sshModel_two_one_nontrivial_witness
assert_pure_kernel staggeredGridHam
assert_pure_kernel staggeredGridHam_isHermitian
assert_pure_kernel staggeredGridHam_spectral_gap
assert_pure_kernel staggeredGridHam_uniform_area_law
assert_pure_kernel origin2x2
assert_pure_kernel staggeredGridHam_2x2_nontrivial_witness
assert_pure_kernel natDiff
assert_pure_kernel ringDistNat
assert_pure_kernel ringDist
assert_pure_kernel ringAdj
assert_pure_kernel gaplessRingHam
assert_pure_kernel gaplessRingHam_isHermitian
assert_pure_kernel gaplessRingHam_finite_range
assert_pure_kernel gaplessRingHam_hopping_bound
assert_pure_kernel gaplessRingHam_gap_vanishes
assert_pure_kernel ringInterval
assert_pure_kernel oddHarmonicSum
assert_pure_kernel ringInterval_boundary_card_le_two
assert_pure_kernel gapless_ring_log_lower_bound
assert_pure_kernel gapless_ring_no_uniform_area_law

assert_statement_coupled four_mul_log_two_mul_le_binaryLogFun [binaryLogFun]
assert_statement_coupled binaryLogFun_le_two_mul_log_two_mul_sqrt [binaryLogFun]
assert_statement_coupled fermiTraceFunctional_bilateral_bounds [IsOrthogonalProj, fermiTraceFunctional]
assert_statement_coupled bilateral_bounds_sharp_witness [halfProj2, IsOrthogonalProj, fermiTraceFunctional]
assert_statement_coupled combesThomas_fermiProj_decay [SiteMetric, fermiProj]
assert_statement_coupled combesThomas_fermiProj_decay_explicit [SiteMetric, fermiProj, combesThomasDecayRate]
assert_statement_coupled fermiTraceFunctional_area_law_of_decay [SiteMetric, IsOrthogonalProj, fermiTraceFunctional, innerBoundary]
assert_statement_coupled gapped_free_fermion_box_area_law [Box, boxDist, boxAdj, fermiProj, fermiTraceFunctional, boxAreaLawConst, innerBoundary]
assert_statement_coupled gapped_free_fermion_box_area_law_uniform [Box, boxDist, boxAdj, fermiProj, fermiTraceFunctional, innerBoundary]
assert_statement_coupled sshModel_spectral_gap [PhysProof.sshModel, PhysProof.TightBindingHamiltonian.matrix_isHermitian]
assert_statement_coupled sshModel_finite_range [PhysProof.sshModel, PhysProof.TightBindingHamiltonian.toMatrix, chainDist]
assert_statement_coupled sshModel_hopping_bound [PhysProof.sshModel, PhysProof.TightBindingHamiltonian.toMatrix]
assert_statement_coupled sshModel_uniform_area_law [PhysProof.sshModel, PhysProof.TightBindingHamiltonian.toMatrix, fermiProj, fermiTraceFunctional, boxAreaLawConst, innerBoundary, chainAdj]
assert_statement_coupled sshModel_two_one_nontrivial_witness [PhysProof.sshModel, PhysProof.TightBindingHamiltonian.toMatrix, PhysProof.TightBindingHamiltonian.matrix_isHermitian, fermiProj, fermiTraceFunctional, boxAreaLawConst, innerBoundary, chainAdj]
assert_statement_coupled staggeredGridHam_spectral_gap [staggeredGridHam, staggeredGridHam_isHermitian]
assert_statement_coupled staggeredGridHam_uniform_area_law [staggeredGridHam, fermiProj, fermiTraceFunctional, boxAreaLawConst, innerBoundary, boxAdj]
assert_statement_coupled staggeredGridHam_2x2_nontrivial_witness [staggeredGridHam, staggeredGridHam_isHermitian, origin2x2, fermiProj, fermiTraceFunctional, boxAreaLawConst, innerBoundary, boxAdj]
assert_statement_coupled gaplessRingHam_hopping_bound [gaplessRingHam]
assert_statement_coupled gaplessRingHam_gap_vanishes [gaplessRingHam, gaplessRingHam_isHermitian]
assert_statement_coupled ringInterval_boundary_card_le_two [innerBoundary, ringAdj, ringInterval]
assert_statement_coupled gapless_ring_log_lower_bound [gaplessRingHam, fermiProj, fermiTraceFunctional, ringInterval, oddHarmonicSum]
assert_statement_coupled gapless_ring_no_uniform_area_law [gaplessRingHam, fermiProj, fermiTraceFunctional, ringInterval, innerBoundary, ringAdj]

end PhysProof.Physics.CondensedMatter.GappedFreeFermionAreaLaw
