import PhysProof.Analysis.UnboundedOperator.Semigroup
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Util.AssertNoSorry

/-! Hille-Yosida Theorem — The Hille-Yosida generation theorem and Lumer-Phillips theorem for contraction semigroups. -/

noncomputable section

namespace PhysProof

open scoped InnerProductSpace NNReal
open MeasureTheory Filter Set NormedSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem hille_yosida_forward (A : UnboundedOperator H)
    (S : C0Semigroup H) (hcontr : S.IsContraction)
    (hgraph : (S.generator.graph : Set (H × H)) = (A.graph : Set (H × H))) :
    A.IsClosed ∧ ∀ (r : ℝ), 0 < r → (r : ℂ) ∈ A.resolventSet := by
  constructor
  ·
    rw [UnboundedOperator.IsClosed]
    rw [← hgraph]
    exact S.generator_isClosed
  ·
    have hclosed_A : A.IsClosed := by
      rw [UnboundedOperator.IsClosed, ← hgraph]; exact S.generator_isClosed
    have hdiss : ∀ (x : A.domain),
        ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0 := by
      intro x
      have hx_in_graph : ((↑x : H), A.toFun x) ∈ (A.graph : Set (H × H)) := ⟨x, rfl⟩
      rw [← hgraph] at hx_in_graph
      obtain ⟨x', hx'⟩ := hx_in_graph
      have hval_eq : (↑x' : H) = (↑x : H) := congr_arg Prod.fst hx'
      have hfun_eq : S.generator.toFun x' = A.toFun x := congr_arg Prod.snd hx'
      rw [← hfun_eq, ← hval_eq]
      set v := (↑x' : H) with hv_def
      set Av := S.generator.toFun x' with hAv_def
      have hlim := x'.property.choose_spec
      have hre_cont : Continuous (fun y : H => ((@inner ℂ H _ y v) : ℂ).re) :=
        Complex.continuous_re.comp (continuous_id.inner continuous_const)
      have hre_lim : Tendsto
          (fun t : ℝ => ((@inner ℂ H _
            (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ v - v) else 0) v) : ℂ).re)
          (nhdsWithin (0 : ℝ) (Ioi 0))
          (nhds ((@inner ℂ H _ Av v) : ℂ).re) :=
        (hre_cont.continuousAt.tendsto.comp hlim)
      have hle_evt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
          ((@inner ℂ H _
            (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ v - v) else 0)
            v) : ℂ).re ≤ 0 := by
        apply eventually_nhdsWithin_of_forall
        intro t ht
        have ht_pos : 0 < t := mem_Ioi.mp ht
        simp only [dif_pos (le_of_lt ht_pos)]
        rw [show (t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht_pos⟩ v - v)
            = (↑(t⁻¹ : ℝ) : ℂ) • (S.T ⟨t, le_of_lt ht_pos⟩ v - v) from
            (Complex.coe_smul t⁻¹ _).symm]
        rw [inner_smul_left, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [inner_sub_left, Complex.sub_re]
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
        apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos.mpr ht_pos))
        have hcontr_t := hcontr ⟨t, le_of_lt ht_pos⟩
        have hTv_bound : ‖S.T ⟨t, le_of_lt ht_pos⟩ v‖ ≤ ‖v‖ :=
          calc ‖S.T ⟨t, le_of_lt ht_pos⟩ v‖
              ≤ ‖S.T ⟨t, le_of_lt ht_pos⟩‖ * ‖v‖ := (S.T ⟨t, le_of_lt ht_pos⟩).le_opNorm v
            _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hcontr_t (norm_nonneg _)
            _ = ‖v‖ := one_mul _
        have hcs : ((@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ v) v) : ℂ).re ≤ ‖v‖ ^ 2 :=
          calc ((@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ v) v) : ℂ).re
              ≤ ‖(@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ v) v : ℂ)‖ := Complex.re_le_norm _
            _ ≤ ‖S.T ⟨t, le_of_lt ht_pos⟩ v‖ * ‖v‖ := norm_inner_le_norm _ _
            _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hTv_bound (norm_nonneg _)
            _ = ‖v‖ ^ 2 := by ring
        apply sub_nonpos.mpr
        calc (⟪(S.T ⟨t, le_of_lt ht_pos⟩) v, v⟫_ℂ).re
            ≤ ‖v‖ ^ 2 := hcs
          _ = ((↑‖v‖ : ℂ) ^ 2).re := by
              rw [show ((↑‖v‖ : ℂ) ^ 2 : ℂ) = ((↑(‖v‖ ^ 2) : ℂ) : ℂ) from by
                push_cast; ring]
              exact (Complex.ofReal_re _).symm
      exact le_of_tendsto hre_lim hle_evt
    intro r hr
    have hdiss_bound : ∀ (x : A.domain),
        r * ‖(↑x : H)‖ ≤ ‖A.shiftByScalar (↑r : ℂ) x‖ := by
      intro x
      by_cases hx : (↑x : H) = 0
      · simp [hx]
      · have hshift : A.shiftByScalar (↑r : ℂ) x =
            A.toFun x - (↑r : ℂ) • (↑x : H) := rfl
        have hre : ((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x)
            (↑x : H)) : ℂ).re =
            ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re -
              r * ‖(↑x : H)‖ ^ 2 := by
          rw [hshift, inner_sub_left, Complex.sub_re]
          congr 1
          rw [inner_smul_left, Complex.conj_ofReal]
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
          change ((↑r : ℂ) * (↑(‖(↑x : H)‖) : ℂ) ^ 2).re = r * ‖(↑x : H)‖ ^ 2
          rw [show ((↑(‖(↑x : H)‖) : ℂ) ^ 2 : ℂ) = ((↑(‖(↑x : H)‖ ^ 2) : ℂ)) from by
            push_cast; ring]
          rw [← Complex.ofReal_mul, Complex.ofReal_re]
        have hle : ((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x)
            (↑x : H)) : ℂ).re ≤ -(r * ‖(↑x : H)‖ ^ 2) := by
          rw [hre]; linarith [hdiss x]
        have hxpos : 0 < ‖(↑x : H)‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm (norm_ne_zero_iff.mpr hx))
        have hnonpos : ((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x)
            (↑x : H)) : ℂ).re ≤ 0 := by
          have h1 : 0 ≤ r * ‖(↑x : H)‖ ^ 2 := mul_nonneg hr.le (sq_nonneg _)
          linarith
        have habs_re : r * ‖(↑x : H)‖ ^ 2 ≤
            |(((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x)
              (↑x : H)) : ℂ).re)| := by
          rw [abs_of_nonpos hnonpos]; linarith
        have hchain : r * ‖(↑x : H)‖ ^ 2 ≤
            ‖A.shiftByScalar (↑r : ℂ) x‖ * ‖(↑x : H)‖ :=
          le_trans habs_re (le_trans (Complex.abs_re_le_norm _)
            (norm_inner_le_norm _ _))
        have hchain' : r * ‖(↑x : H)‖ * ‖(↑x : H)‖ ≤
            ‖A.shiftByScalar (↑r : ℂ) x‖ * ‖(↑x : H)‖ := by
          rw [sq] at hchain; linarith
        exact le_of_mul_le_mul_right hchain' hxpos
    have hinj_r : Function.Injective (A.shiftByScalar (↑r : ℂ)) := by
      intro x y hxy
      have hdiff : A.shiftByScalar (↑r : ℂ) (x - y) = 0 := by
        rw [map_sub]; exact sub_eq_zero.mpr hxy
      have hbound := hdiss_bound (x - y)
      rw [hdiff, norm_zero] at hbound
      have hnorm : ‖(↑(x - y) : H)‖ = 0 := by nlinarith [norm_nonneg (↑(x - y) : H)]
      rw [norm_eq_zero, Submodule.coe_sub] at hnorm
      exact Subtype.ext (sub_eq_zero.mp hnorm)
    have hsurj_r : Function.Surjective (A.shiftByScalar (↑r : ℂ)) := by
      intro y
      suffices hclosed : ∀ (u : ℕ → H) (y_lim : H),
          (∀ n, u n ∈ Set.range (A.shiftByScalar (↑r : ℂ))) →
          Tendsto u atTop (nhds y_lim) →
          y_lim ∈ Set.range (A.shiftByScalar (↑r : ℂ)) by
        set R := LinearMap.range (A.shiftByScalar (↑r : ℂ)) with hR_def
        have hR_set_eq : (R : Set H) = Set.range (A.shiftByScalar (↑r : ℂ)) := by
          ext w; exact ⟨fun ⟨x, hx⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨x, hx⟩⟩
        have hR_is_closed : IsClosed (R : Set H) := by
          rw [hR_set_eq]
          exact IsSeqClosed.isClosed (fun u y_lim hmem hconv => hclosed u y_lim hmem hconv)
        have hR_ortho_bot : Rᗮ = ⊥ := by
          rw [Submodule.eq_bot_iff]
          intro z hz
          rw [Submodule.mem_orthogonal] at hz
          have hortho_shift : ∀ x : A.domain, ⟪A.shiftByScalar (↑r : ℂ) x, z⟫_ℂ = 0 := by
            intro x; exact hz _ ⟨x, rfl⟩
          have hortho_gen : ∀ x' : S.generator.domain,
              @inner ℂ H _ (S.generator.toFun x') z =
                (↑r : ℂ) * @inner ℂ H _ (↑x' : H) z := by
            intro x'
            have hx'_graph : ((↑x' : H), S.generator.toFun x') ∈
                (S.generator.graph : Set (H × H)) := ⟨x', rfl⟩
            rw [hgraph] at hx'_graph
            obtain ⟨x, hx_eq⟩ := hx'_graph
            have hval : (↑x : H) = (↑x' : H) := congr_arg Prod.fst hx_eq
            have hfun : A.toFun x = S.generator.toFun x' := congr_arg Prod.snd hx_eq
            have h := hortho_shift x
            simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at h
            rw [inner_sub_left, inner_smul_left, Complex.conj_ofReal] at h
            rw [← hfun, ← hval]; exact sub_eq_zero.mp h
          by_contra hz_ne
          have hz_norm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
          have hcontr_inner : ∀ (t : ℝ) (ht : 0 < t),
              (@inner ℂ H _ (S.T ⟨t, le_of_lt ht⟩ z) z : ℂ).re ≤ ‖z‖ ^ 2 := by
            intro t ht
            calc (@inner ℂ H _ (S.T ⟨t, le_of_lt ht⟩ z) z : ℂ).re
                ≤ ‖(@inner ℂ H _ (S.T ⟨t, le_of_lt ht⟩ z) z : ℂ)‖ := Complex.re_le_norm _
              _ ≤ ‖S.T ⟨t, le_of_lt ht⟩ z‖ * ‖z‖ := norm_inner_le_norm _ _
              _ ≤ ‖z‖ * ‖z‖ := by
                  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                  calc ‖S.T ⟨t, le_of_lt ht⟩ z‖
                      ≤ ‖S.T ⟨t, le_of_lt ht⟩‖ * ‖z‖ := (S.T ⟨t, le_of_lt ht⟩).le_opNorm z
                    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right (hcontr ⟨t, le_of_lt ht⟩) (norm_nonneg z)
                    _ = ‖z‖ := one_mul _
              _ = ‖z‖ ^ 2 := by ring
          have hG_dense : Dense (S.generator.domain : Set H) := S.generator.domain_dense
          set g : ℝ → H := fun s => S.TExtend s z with hg_def
          set G_int : ℝ → H := fun t => ∫ s in (0 : ℝ)..t, g s with hG_def
          have hg_cont : Continuous g := S.TExtend_continuous_apply z
          have hz_t_conv : Tendsto (fun t : ℝ => (t⁻¹ : ℝ) • G_int t)
              (nhdsWithin 0 (Ioi 0)) (nhds z) := by
            have hG0 : G_int 0 = 0 := by simp [hG_def, intervalIntegral.integral_same]
            have hF_deriv : HasDerivWithinAt G_int z (Ici 0) 0 := by
              have hg0 : g 0 = z := by
                simp only [hg_def, S.TExtend_zero, ContinuousLinearMap.id_apply]
              rw [← hg0]
              exact intervalIntegral.integral_hasDerivWithinAt_right
                (hg_cont.intervalIntegrable 0 0)
                hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
                hg_cont.continuousWithinAt
            rw [hasDerivWithinAt_iff_tendsto_slope] at hF_deriv
            rw [show (Ici (0 : ℝ)) \ {0} = Ioi 0 from by
              ext t; simp [lt_iff_le_and_ne, and_comm, @eq_comm _ t]] at hF_deriv
            apply hF_deriv.congr'
            apply eventually_nhdsWithin_of_forall
            intro t ht
            have ht_pos : 0 < t := mem_Ioi.mp ht
            simp only [slope, vsub_eq_sub, hG0, sub_zero]
          have hbound : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
              r * (@inner ℂ H _ ((t⁻¹ : ℝ) • G_int t) z : ℂ).re ≤ 0 := by
            apply eventually_nhdsWithin_of_forall
            intro t ht
            have ht_pos : 0 < t := mem_Ioi.mp ht
            obtain ⟨hmem_zt, hval_zt⟩ := S.approx_ident_in_generator_domain z t ht_pos
            have hortho_zt := hortho_gen ⟨(t⁻¹ : ℝ) • G_int t, hmem_zt⟩
            rw [hval_zt] at hortho_zt
            have hre_eq : (@inner ℂ H _
                ((t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht_pos⟩ z - z)) z : ℂ).re =
                (((↑r : ℂ) * @inner ℂ H _
                  ((t⁻¹ : ℝ) • G_int t) z : ℂ)).re :=
              congrArg Complex.re hortho_zt
            rw [show ((t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht_pos⟩ z - z) : H) =
                (↑(t⁻¹ : ℝ) : ℂ) • (S.T ⟨t, le_of_lt ht_pos⟩ z - z) from
                (Complex.coe_smul t⁻¹ _).symm,
              inner_smul_left, Complex.conj_ofReal] at hre_eq
            simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero] at hre_eq
            rw [inner_sub_left, Complex.sub_re,
              inner_self_eq_norm_sq_to_K (𝕜 := ℂ)] at hre_eq
            have hcontr_t := hcontr_inner t ht_pos
            rw [← hre_eq]
            apply mul_nonpos_of_nonneg_of_nonpos
            · exact le_of_lt (inv_pos.mpr ht_pos)
            ·
              have : ((@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ z) z : ℂ)).re -
                  ((↑‖z‖ : ℂ) ^ 2).re ≤ 0 := by
                have : ((↑‖z‖ : ℂ) ^ 2).re = ‖z‖ ^ 2 := by norm_cast
                rw [this]
                linarith
              exact this
          have hlimit : Tendsto (fun t : ℝ => r * (@inner ℂ H _ ((t⁻¹ : ℝ) • G_int t) z : ℂ).re)
              (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (r * ‖z‖ ^ 2)) := by
            have hre_cont : Continuous (fun v : H => r * (@inner ℂ H _ v z : ℂ).re) := by
              apply Continuous.mul continuous_const
              exact Complex.continuous_re.comp (continuous_id.inner continuous_const)
            have h := hre_cont.continuousAt.tendsto.comp hz_t_conv
            simp only [Function.comp_def] at h
            have hinner_re : (@inner ℂ H _ z z : ℂ).re = ‖z‖ ^ 2 := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (E := H)]
              norm_cast
            rw [hinner_re] at h
            exact h
          have := le_of_tendsto hlimit hbound
          have hz_sq_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero (ne_of_gt hz_norm_pos)
          linarith [mul_pos hr hz_sq_pos]
        have hR_closed_set : IsClosed (R : Set H) := by rwa [hR_set_eq]
        letI : IsClosed (R : Set H) := hR_closed_set
        have hR_top : R = ⊤ := (Submodule.orthogonal_eq_bot_iff.mp hR_ortho_bot)
        have hy_mem_R : y ∈ R := hR_top.symm ▸ Submodule.mem_top
        exact hy_mem_R
      intro u y_lim hu_mem hu_conv
      choose xseq hxseq using hu_mem
      have hcauchy_coe : CauchySeq (fun n => (↑(xseq n) : H)) := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff.mp hu_conv.cauchySeq) (r * ε) (mul_pos hr hε)
        refine ⟨N, fun n hn m hm => ?_⟩
        have hbd := hdiss_bound (xseq n - xseq m)
        rw [map_sub] at hbd
        have hcoe_sub : (↑(xseq n - xseq m) : H) = (↑(xseq n) : H) - ↑(xseq m) :=
          A.domain.coe_sub _ _
        rw [hcoe_sub] at hbd
        have hshift_eq : ‖A.shiftByScalar (↑r : ℂ) (xseq n) -
            A.shiftByScalar (↑r : ℂ) (xseq m)‖ = ‖u n - u m‖ := by
          rw [hxseq n, hxseq m]
        rw [hshift_eq] at hbd
        have hNnm : dist (u n) (u m) < r * ε := hN n hn m hm
        rw [dist_eq_norm] at hNnm
        rw [dist_eq_norm]
        calc ‖(↑(xseq n) : H) - ↑(xseq m)‖
            ≤ r⁻¹ * ‖u n - u m‖ := by rwa [le_inv_mul_iff₀ hr]
          _ < r⁻¹ * (r * ε) := by
              exact mul_lt_mul_of_pos_left hNnm (inv_pos.mpr hr)
          _ = ε := by field_simp
      set w := limUnder atTop (fun n => (↑(xseq n) : H))
      have hw : Tendsto (fun n => (↑(xseq n) : H)) atTop (nhds w) :=
        hcauchy_coe.tendsto_limUnder
      have hAxn_conv : Tendsto (fun n => A.toFun (xseq n)) atTop
          (nhds (y_lim + (↑r : ℂ) • w)) := by
        have hshift_eq : ∀ n, A.toFun (xseq n) = u n + (↑r : ℂ) • ↑(xseq n) := by
          intro n
          have h : A.toFun (xseq n) - (↑r : ℂ) • ↑(xseq n) = u n := hxseq n
          rwa [sub_eq_iff_eq_add] at h
        simp_rw [hshift_eq]
        exact hu_conv.add (hw.const_smul _)
      have hgraph_lim : (w, y_lim + (↑r : ℂ) • w) ∈ (A.graph : Set (H × H)) := by
        have hmem : (w, y_lim + (↑r : ℂ) • w) ∈
            closure (A.graph : Set (H × H)) := by
          apply mem_closure_of_tendsto (hw.prodMk_nhds hAxn_conv)
          apply eventually_atTop.mpr
          exact ⟨0, fun n _ =>
            (⟨xseq n, rfl⟩ : (↑(xseq n), A.toFun (xseq n)) ∈ (A.graph : Set (H × H)))⟩
        rwa [hclosed_A.closure_eq] at hmem
      obtain ⟨x₀, hx₀⟩ := hgraph_lim
      refine ⟨x₀, ?_⟩
      change A.toFun x₀ - (↑r : ℂ) • (↑x₀ : H) = y_lim
      have hx₀_val : (↑x₀ : H) = w := congr_arg Prod.fst hx₀
      have hx₀_fun : A.toFun x₀ = y_lim + (↑r : ℂ) • w := congr_arg Prod.snd hx₀
      rw [hx₀_fun, hx₀_val]; abel
    exact A.closed_bijective_boundedInverse (↑r : ℂ) hclosed_A hinj_r hsurj_r
      |>.elim fun R hR => ⟨⟨hinj_r, fun y => ⟨(hsurj_r y).choose,
        (hsurj_r y).choose_spec⟩⟩, R, hR⟩

def yosidaApprox (A : UnboundedOperator H) (r : ℝ) (hr : 0 < r)
    (hr_res : (↑r : ℂ) ∈ A.resolventSet) : H →L[ℂ] H :=
  -(r^2 • A.resolvent (↑r : ℂ) hr_res) - r • (1 : H →L[ℂ] H)

theorem resolvent_maps_to_domain (A : UnboundedOperator H) (z : ℂ) (hz : z ∈ A.resolventSet)
    (y : H) : A.resolvent z hz y ∈ (A.domain : Set H) := by
  obtain ⟨x, _, hRy⟩ := hz.2.choose_spec y
  rw [show A.resolvent z hz y = ↑x from hRy]
  exact x.property

theorem resolvent_shiftByScalar (A : UnboundedOperator H) (z : ℂ) (hz : z ∈ A.resolventSet)
    (y : H) : A.shiftByScalar z ⟨A.resolvent z hz y, resolvent_maps_to_domain A z hz y⟩ = y := by
  obtain ⟨x, hx_shift, hRy⟩ := hz.2.choose_spec y
  have hval : (⟨A.resolvent z hz y, resolvent_maps_to_domain A z hz y⟩ : A.domain) = x := by
    ext; exact hRy
  rw [hval, hx_shift]

theorem resolvent_left_inverse (A : UnboundedOperator H)
    (z : ℂ) (hz : z ∈ A.resolventSet) (x : A.domain) :
    A.resolvent z hz (A.shiftByScalar z x) = (↑x : H) := by
  have hinj := hz.1.1
  set y := A.shiftByScalar z x
  set Ry := A.resolvent z hz y
  have hright : A.shiftByScalar z
      ⟨Ry, resolvent_maps_to_domain A z hz y⟩ = y :=
    resolvent_shiftByScalar A z hz y
  have hinj_eq := hinj hright
  have hright2 : A.shiftByScalar z x = y := rfl
  have := hinj (hright.trans hright2.symm)
  exact congr_arg Subtype.val this

theorem resolvent_on_domain_identity (A : UnboundedOperator H)
    (r : ℝ) (hr_res : (↑r : ℂ) ∈ A.resolventSet) (x : A.domain) :
    A.resolvent (↑r : ℂ) hr_res (A.toFun x) =
      (↑x : H) + (↑r : ℂ) • A.resolvent (↑r : ℂ) hr_res (↑x : H) := by
  have hleft := resolvent_left_inverse A (↑r : ℂ) hr_res x
  have hshift_val : A.shiftByScalar (↑r : ℂ) x = A.toFun x - (↑r : ℂ) • (↑x : H) := rfl
  rw [hshift_val] at hleft
  rw [map_sub, map_smul] at hleft
  rwa [sub_eq_iff_eq_add] at hleft

theorem yosidaApprox_on_domain (A : UnboundedOperator H)
    (r : ℝ) (hr : 0 < r) (hr_res : (↑r : ℂ) ∈ A.resolventSet)
    (x : A.domain) :
    yosidaApprox A r hr hr_res (↑x : H) =
      -((↑r : ℂ) • A.resolvent (↑r : ℂ) hr_res (A.toFun x)) := by
  set R := A.resolvent (↑r : ℂ) hr_res
  have hrid := resolvent_on_domain_identity A r hr_res x
  show (-(r ^ 2 • R) - r • (1 : H →L[ℂ] H)) (↑x : H) = _
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.one_apply]
  rw [hrid]
  rw [smul_add, smul_smul, neg_add_rev]
  have h1 : (r ^ 2 : ℝ) • R (↑x : H) = ((↑r : ℂ) * (↑r : ℂ)) • R (↑x : H) := by
    rw [← Complex.coe_smul]; congr 1; push_cast; ring
  have h2 : (r : ℝ) • (↑x : H) = (↑r : ℂ) • (↑x : H) :=
    (Complex.coe_smul r _).symm
  rw [sub_eq_add_neg]
  congr 1 <;> exact congrArg Neg.neg ‹_›

theorem yosida_approx_identity (A : UnboundedOperator H)
    (hres : ∀ (r : ℝ), 0 < r → (r : ℂ) ∈ A.resolventSet)
    (hres_bound : ∀ (r : ℝ) (hr : 0 < r),
      ‖A.resolvent (↑r : ℂ) (hres r hr)‖ ≤ r⁻¹)
    (y : H) : Filter.Tendsto
      (fun n : ℕ =>
        -((n : ℝ) + 1) • A.resolvent
          (↑((n : ℝ) + 1) : ℂ) (hres ((n : ℝ) + 1) (by positivity)) y - y)
      Filter.atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hdense := A.domain_dense
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  obtain ⟨x_val, hx_mem, hx_close⟩ := hdense.exists_dist_lt y hε3
  rw [dist_comm] at hx_close
  set x : A.domain := ⟨x_val, hx_mem⟩
  have hyx : ‖y - ↑x‖ < ε / 3 := by
    rw [dist_eq_norm] at hx_close; rwa [norm_sub_rev] at hx_close
  set Ax_norm := ‖A.toFun x‖
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ n ≥ N, Ax_norm / ((n : ℝ) + 1) < ε / 3 := by
    by_cases hAx : Ax_norm = 0
    · exact ⟨0, fun n _ => by simp [hAx, hε3]⟩
    · have hAx_pos : 0 < Ax_norm := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hAx)
      obtain ⟨N, hN⟩ := exists_nat_gt (3 * Ax_norm / ε)
      refine ⟨N, fun n hn => ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hn_pos (by linarith : (0 : ℝ) < 3)]
      have hN_le : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have : 3 * Ax_norm < (N : ℝ) * ε := by
        rwa [div_lt_iff₀ hε] at hN
      nlinarith
  refine ⟨N, fun n hn => ?_⟩
  set r := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  set R := A.resolvent (↑r : ℂ) (hres r hr)
  have hterm2_eq : -r • R (↑x : H) - (↑x : H) = -(R (A.toFun x)) := by
    have hrid := resolvent_on_domain_identity A r (hres r hr) x
    have h1 : (↑r : ℂ) • R (↑x : H) = R (A.toFun x) - (↑x : H) := by
      rw [hrid]; abel
    have hsmul_eq : (r : ℝ) • R (↑x : H) = (↑r : ℂ) • R (↑x : H) :=
      (Complex.coe_smul r _).symm
    rw [neg_smul, hsmul_eq, h1]; abel
  have hterm2 : ‖(-r • R (↑x : H) - (↑x : H))‖ < ε / 3 := by
    rw [hterm2_eq, norm_neg]
    calc ‖R (A.toFun x)‖
        ≤ ‖R‖ * Ax_norm := R.le_opNorm _
      _ ≤ r⁻¹ * Ax_norm :=
          mul_le_mul_of_nonneg_right (hres_bound r hr) (norm_nonneg _)
      _ = Ax_norm / r := by rw [div_eq_mul_inv, mul_comm]
      _ = Ax_norm / ((n : ℝ) + 1) := rfl
      _ < ε / 3 := hN n hn
  have hterm1 : ‖(r : ℝ) • R (y - ↑x)‖ ≤ ‖y - ↑x‖ := by
    rw [show (r : ℝ) • R (y - ↑x) = (↑r : ℂ) • R (y - ↑x) from
      (Complex.coe_smul r _).symm]
    rw [norm_smul]
    have hnorm_r : ‖(↑r : ℂ)‖ = r := by
      simp [Complex.norm_real, abs_of_pos hr]
    rw [hnorm_r]
    calc r * ‖R (y - ↑x)‖
        ≤ r * (‖R‖ * ‖y - ↑x‖) :=
          mul_le_mul_of_nonneg_left (R.le_opNorm _) (le_of_lt hr)
      _ ≤ r * (r⁻¹ * ‖y - ↑x‖) := by
          apply mul_le_mul_of_nonneg_left _ (le_of_lt hr)
          exact mul_le_mul_of_nonneg_right (hres_bound r hr) (norm_nonneg _)
      _ = ‖y - ↑x‖ := by rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hr), one_mul]
  have hdecomp : -r • R y - y =
      -(r • (R y - R ↑x)) + (-r • R ↑x - ↑x) + (↑x - y) := by
    simp [smul_sub, neg_smul]; abel
  calc dist (-r • R y - y) 0
      = ‖-r • R y - y‖ := by simp [dist_zero_right]
    _ = ‖-(r • (R y - R ↑x)) + (-r • R ↑x - ↑x) + (↑x - y)‖ := by rw [hdecomp]
    _ ≤ ‖-(r • (R y - R ↑x))‖ + ‖-r • R ↑x - ↑x‖ + ‖↑x - y‖ := by
        calc ‖-(r • (R y - R ↑x)) + (-r • R ↑x - ↑x) + (↑x - y)‖
            ≤ ‖-(r • (R y - R ↑x)) + (-r • R ↑x - ↑x)‖ + ‖↑x - y‖ :=
              norm_add_le _ _
          _ ≤ ‖-(r • (R y - R ↑x))‖ + ‖-r • R ↑x - ↑x‖ + ‖↑x - y‖ := by
              linarith [norm_add_le (-(r • (R y - R ↑x))) (-r • R ↑x - ↑x)]
    _ = ‖r • R (y - ↑x)‖ + ‖-r • R ↑x - ↑x‖ + ‖y - ↑x‖ := by
        rw [norm_neg, map_sub]
        congr 1; exact norm_sub_rev _ _
    _ ≤ ‖y - ↑x‖ + ‖-r • R ↑x - ↑x‖ + ‖y - ↑x‖ := by linarith [hterm1]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith [hterm2]
    _ = ε := by ring

theorem yosida_approx_converges_on_domain (A : UnboundedOperator H)
    (hres : ∀ (r : ℝ), 0 < r → (r : ℂ) ∈ A.resolventSet)
    (hres_bound : ∀ (r : ℝ) (hr : 0 < r),
      ‖A.resolvent (↑r : ℂ) (hres r hr)‖ ≤ r⁻¹)
    (x : A.domain) : Filter.Tendsto
      (fun n : ℕ =>
        yosidaApprox A ((n : ℝ) + 1) (by positivity)
          (hres ((n : ℝ) + 1) (by positivity)) (↑x : H)
        - A.toFun x)
      Filter.atTop (nhds 0) := by
  have hconv := yosida_approx_identity A hres hres_bound (A.toFun x)
  apply Filter.Tendsto.congr _ hconv
  intro n
  set r := (n : ℝ) + 1
  have hr : 0 < r := by positivity
  have hyd := yosidaApprox_on_domain A r hr (hres r hr) x
  show -r • A.resolvent (↑r : ℂ) (hres r hr) (A.toFun x) - A.toFun x =
    yosidaApprox A r hr (hres r hr) (↑x : H) - A.toFun x
  congr 1
  rw [hyd]
  rw [neg_smul]
  exact congrArg Neg.neg ((Complex.coe_smul r _).symm)

private lemma norm_one_clm_le_one : ‖(1 : H →L[ℂ] H)‖ ≤ 1 := by
  rw [ContinuousLinearMap.one_def]; exact ContinuousLinearMap.norm_id_le

theorem norm_exp_le_exp_norm_clm (B : H →L[ℂ] H) :
    ‖(exp B : H →L[ℂ] H)‖ ≤ Real.exp ‖B‖ := by
  rw [show (exp B : H →L[ℂ] H) = ∑' n : ℕ, ((↑n.factorial)⁻¹ : ℂ) • B ^ n from
    congr_fun (exp_eq_tsum ℂ) B]
  apply tsum_of_norm_bounded (by rw [Real.exp_eq_exp_ℝ]; exact expSeries_div_hasSum_exp ‖B‖)
  intro n
  rw [norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right
    (by cases n with
      | zero => simp [norm_one_clm_le_one]
      | succ n => exact norm_pow_le' B n.succ_pos)
    (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma norm_exp_smul_one_le (c : ℝ) :
    ‖(exp ((c : ℝ) • (1 : H →L[ℂ] H)) : H →L[ℂ] H)‖ ≤ Real.exp c := by
  have halg : (c : ℝ) • (1 : H →L[ℂ] H) = algebraMap ℂ (H →L[ℂ] H) (↑c : ℂ) := by
    ext x; show c • x = (↑c : ℂ) • x; exact (Complex.coe_smul c x).symm
  rw [halg, ← algebraMap_exp_comm (𝔸 := H →L[ℂ] H) (↑c : ℂ)]
  calc ‖algebraMap ℂ (H →L[ℂ] H) (exp (↑c : ℂ))‖
      ≤ ‖exp (↑c : ℂ)‖ := by
        apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
        intro x; rw [ContinuousLinearMap.algebraMap_apply]; exact norm_smul_le _ _
    _ = Real.exp c := by rw [← Complex.exp_eq_exp_ℂ]; exact Complex.norm_exp_ofReal c

theorem yosida_exp_contraction (A : UnboundedOperator H)
    (r : ℝ) (hr : 0 < r)
    (hr_res : (↑r : ℂ) ∈ A.resolventSet)
    (hr_bound : ‖A.resolvent (↑r : ℂ) hr_res‖ ≤ r⁻¹)
    (t : ℝ) (ht : 0 ≤ t) :
    ‖exp (t • yosidaApprox A r hr hr_res)‖ ≤ 1 := by
  set R := A.resolvent (↑r : ℂ) hr_res
  set B₁ : H →L[ℂ] H := -(t * r ^ 2) • R
  set B₂ : H →L[ℂ] H := -(t * r) • (1 : H →L[ℂ] H)
  have htAr : t • yosidaApprox A r hr hr_res = B₁ + B₂ := by
    have hdef : yosidaApprox A r hr hr_res = -(r ^ 2 • R) - r • (1 : H →L[ℂ] H) := rfl
    rw [hdef, smul_sub, smul_neg, smul_smul, smul_smul, sub_eq_add_neg]
    simp only [neg_smul, B₁, B₂]
  have hcomm : Commute B₁ B₂ := by
    show B₁ * B₂ = B₂ * B₁
    ext x
    simp only [B₁, B₂, ContinuousLinearMap.mul_apply]
    change -(t * r ^ 2) • R (-(t * r) • x) = -(t * r) • (-(t * r ^ 2) • R x)
    conv_lhs =>
      rw [show (-(t * r) • x : H) = ((-(t * r) : ℝ) : ℂ) • x from (Complex.coe_smul _ _).symm]
      rw [R.map_smul, show ((-(t * r) : ℝ) : ℂ) • R x = -(t * r) • R x from Complex.coe_smul _ _]
    rw [smul_comm]
  rw [htAr, exp_add_of_commute hcomm]
  have hB₁_bound : ‖exp B₁‖ ≤ Real.exp (t * r) :=
    calc ‖exp B₁‖ ≤ Real.exp ‖B₁‖ := norm_exp_le_exp_norm_clm B₁
      _ ≤ Real.exp (t * r) := by
          apply Real.exp_le_exp_of_le
          show ‖-(t * r ^ 2) • R‖ ≤ t * r
          rw [norm_smul, Real.norm_eq_abs, abs_neg,
            abs_of_nonneg (mul_nonneg ht (sq_nonneg r))]
          calc t * r ^ 2 * ‖R‖ ≤ t * r ^ 2 * r⁻¹ :=
                mul_le_mul_of_nonneg_left hr_bound (mul_nonneg ht (sq_nonneg r))
            _ = t * r := by field_simp
  have hB₂_bound : ‖exp B₂‖ ≤ Real.exp (-(t * r)) :=
    norm_exp_smul_one_le (-(t * r))
  calc ‖exp B₁ * exp B₂‖
      ≤ ‖exp B₁‖ * ‖exp B₂‖ := norm_mul_le _ _
    _ ≤ Real.exp (t * r) * Real.exp (-(t * r)) :=
        mul_le_mul hB₁_bound hB₂_bound (norm_nonneg _) (Real.exp_nonneg _)
    _ = 1 := by rw [← Real.exp_add]; simp

private theorem resolvent_commute (A : UnboundedOperator H)
    {z w : ℂ} (hz : z ∈ A.resolventSet) (hw : w ∈ A.resolventSet) :
    Commute (A.resolvent z hz) (A.resolvent w hw) := by
  by_cases hzw : z = w
  · subst hzw; exact Commute.refl _
  ·
    have hRI_zw := UnboundedOperator.resolvent_identity hz hw
    have hRI_wz := UnboundedOperator.resolvent_identity hw hz
    have hzw_ne : z - w ≠ 0 := sub_ne_zero.mpr hzw
    set Rz := (A.resolvent z hz : H →L[ℂ] H)
    set Rw := (A.resolvent w hw : H →L[ℂ] H)
    show Rz.comp Rw = Rw.comp Rz
    have h1 : Rz.comp Rw = (z - w)⁻¹ • (Rz - Rw) := by
      rw [hRI_zw, smul_smul, inv_mul_cancel₀ hzw_ne, one_smul]
    have h2 : Rw.comp Rz = (w - z)⁻¹ • (Rw - Rz) := by
      rw [hRI_wz, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr (Ne.symm hzw)),
        one_smul]
    rw [h1, h2, show w - z = -(z - w) from by ring, inv_neg,
      show Rw - Rz = -(Rz - Rw) from by abel, neg_smul_neg]

private theorem exp_diff_bound_of_contraction_commute
    (B C : H →L[ℂ] H)
    (hB_contr : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • B)‖ ≤ 1)
    (hC_contr : ∀ (s : ℝ), 0 ≤ s → ‖exp (s • C)‖ ≤ 1)
    (hcomm : Commute B C)
    (t : ℝ) (ht : 0 ≤ t) (x : H) :
    ‖exp (t • B) x - exp (t • C) x‖ ≤ t * ‖(B - C) x‖ := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [zero_smul, exp_zero, ContinuousLinearMap.one_apply, sub_self, norm_zero]
  set G : ℝ → H →L[ℂ] H := fun s => (exp ((t - s) • B)).comp (exp (s • C))
  set g : ℝ → H := fun s => G s x
  have hg0 : g 0 = exp (t • B) x := by
    simp [g, G, sub_zero, zero_smul, exp_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply]
  have hgt : g t = exp (t • C) x := by
    simp [g, G, sub_self, zero_smul, exp_zero, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.one_apply]
  set g' : ℝ → H := fun s => (exp ((t - s) • B)).comp (exp (s • C)) ((C - B) x)
  have hg_deriv : ∀ s ∈ Set.uIcc 0 t, HasDerivAt g (g' s) s := by
    intro s _
    set F : ℝ → H →L[ℂ] H := fun s => (exp ((t - s) • B)) * (exp (s • C)) with hF_def
    have hgF : ∀ u, g u = F u x := by
      intro u; simp [g, G, F, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply]
    have hQ : HasDerivAt (fun u => exp (u • C)) (exp (s • C) * C) s :=
      hasDerivAt_exp_smul_const C s
    have hP_inner : HasDerivAt (fun u => exp (u • B)) (exp ((t - s) • B) * B) (t - s) :=
      hasDerivAt_exp_smul_const B (t - s)
    have hts_deriv : HasDerivAt (fun u : ℝ => t - u) (-1) s := by
      have : HasDerivAt (fun u : ℝ => t - u) (0 - 1) s :=
        hasDerivAt_const s t |>.sub (hasDerivAt_id s)
      simp at this; exact this
    have hP : HasDerivAt (fun u => exp ((t - u) • B)) ((-1 : ℝ) • (exp ((t - s) • B) * B)) s :=
      hP_inner.scomp s hts_deriv
    simp only [neg_one_smul, neg_mul] at hP
    have hF_deriv : HasDerivAt F
        (-(exp ((t - s) • B) * B) * exp (s • C) + exp ((t - s) • B) * (exp (s • C) * C)) s :=
      hP.mul hQ
    have hBexpC : Commute B (exp (s • C)) := (hcomm.smul_right s).exp_right
    set F_deriv_target : H →L[ℂ] H :=
      exp ((t - s) • B) * exp (s • C) * (C - B) with hFdt_def
    have hF_deriv_eq : -(exp ((t - s) • B) * B) * exp (s • C) +
        exp ((t - s) • B) * (exp (s • C) * C) = F_deriv_target := by
      simp only [F_deriv_target]
      have hBexpC_eq : B * exp (s • C) = exp (s • C) * B :=
        hBexpC.eq
      have lhs1 : -(exp ((t - s) • B) * B) * exp (s • C) =
          -(exp ((t - s) • B) * (exp (s • C) * B)) := by
        rw [neg_mul]
        congr 1
        rw [mul_assoc, hBexpC_eq]
      rw [lhs1]
      rw [← mul_assoc (exp ((t - s) • B)) (exp (s • C)) B]
      rw [← mul_assoc (exp ((t - s) • B)) (exp (s • C)) C]
      rw [mul_sub]
      abel
    rw [hF_deriv_eq] at hF_deriv
    have hg_eq : g = fun u => F u x := funext hgF
    have hg'_eq : g' s = F_deriv_target x := by
      simp only [g', F_deriv_target, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.mul_apply]
    rw [hg_eq, hg'_eq]
    have heval : HasDerivAt (fun u => F u x) (F_deriv_target x) s := by
      have := hF_deriv.hasFDerivAt
      have heval_ℂ : HasFDerivAt (ContinuousLinearMap.apply ℂ H x)
          (ContinuousLinearMap.apply ℂ H x) (F s) :=
        (ContinuousLinearMap.apply ℂ H x).hasFDerivAt
      have heval_ℝ := heval_ℂ.restrictScalars ℝ
      have hcomp := heval_ℝ.comp_hasDerivAt s hF_deriv
      simp only [ContinuousLinearMap.coe_restrictScalars',
        ContinuousLinearMap.apply_apply] at hcomp
      exact hcomp
    exact heval
  have hg'_cont : Continuous g' := by
    have hexp_cont : Continuous (exp : (H →L[ℂ] H) → (H →L[ℂ] H)) := by
      have := @continuousOn_exp ℂ (H →L[ℂ] H) _ _ _ _
      rw [expSeries_radius_eq_top, Metric.eball_top_eq_univ] at this
      exact continuousOn_univ.mp this
    have hexpB : Continuous (fun s : ℝ => exp ((t - s) • B)) :=
      hexp_cont.comp ((continuous_const.sub continuous_id).smul continuous_const)
    have hexpC : Continuous (fun s : ℝ => exp (s • C)) :=
      hexp_cont.comp (continuous_id.smul continuous_const)
    exact hexpB.clm_apply (hexpC.clm_apply continuous_const)
  have hftc : ∫ s in (0 : ℝ)..t, g' s = g t - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hg_deriv s hs)
      hg'_cont.continuousOn.intervalIntegrable
  have hg'_bound : ∀ s ∈ Set.uIcc 0 t, ‖g' s‖ ≤ ‖(B - C) x‖ := by
    intro s hs
    simp only [Set.uIcc_of_le ht, Set.mem_Icc] at hs
    have hs_nn : 0 ≤ s := hs.1
    have hts_nn : 0 ≤ t - s := by linarith [hs.2]
    calc ‖g' s‖
        = ‖exp ((t - s) • B) (exp (s • C) ((C - B) x))‖ := rfl
      _ ≤ ‖exp ((t - s) • B)‖ * ‖exp (s • C) ((C - B) x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖exp ((t - s) • B)‖ * (‖exp (s • C)‖ * ‖(C - B) x‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _)
            (norm_nonneg _)
      _ ≤ 1 * (1 * ‖(C - B) x‖) :=
          mul_le_mul (hB_contr _ hts_nn)
            (mul_le_mul_of_nonneg_right (hC_contr _ hs_nn) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = ‖(C - B) x‖ := by ring
      _ = ‖(B - C) x‖ := by
          have : (C - B) x = -((B - C) x) := by
            simp only [ContinuousLinearMap.sub_apply]; abel
          rw [this, norm_neg]
  rw [show exp (t • B) x - exp (t • C) x = -(g t - g 0) from by
    rw [hg0, hgt]; abel]
  rw [norm_neg, ← hftc]
  calc ‖∫ s in (0 : ℝ)..t, g' s‖
      ≤ ‖(B - C) x‖ * |t - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const
          (fun s hs => hg'_bound s (Set.uIoc_subset_uIcc hs))
    _ = t * ‖(B - C) x‖ := by rw [sub_zero, abs_of_pos ht_pos, mul_comm]

private theorem yosida_exp_diff_bound_on_domain (A : UnboundedOperator H)
    (hres : ∀ (r : ℝ), 0 < r → (r : ℂ) ∈ A.resolventSet)
    (hres_bound : ∀ (r : ℝ) (hr : 0 < r),
      ‖A.resolvent (↑r : ℂ) (hres r hr)‖ ≤ r⁻¹)
    (m n : ℕ) (t : ℝ) (ht : 0 ≤ t) (x : H) :
    ‖exp (t • yosidaApprox A ((m : ℝ) + 1) (by positivity) (hres ((m : ℝ) + 1) (by positivity))) x -
     exp (t • yosidaApprox A ((n : ℝ) + 1) (by positivity) (hres ((n : ℝ) + 1) (by positivity))) x‖ ≤
    t * ‖yosidaApprox A ((m : ℝ) + 1) (by positivity) (hres ((m : ℝ) + 1) (by positivity)) x -
         yosidaApprox A ((n : ℝ) + 1) (by positivity) (hres ((n : ℝ) + 1) (by positivity)) x‖ := by
  set B := yosidaApprox A ((m : ℝ) + 1) (by positivity) (hres ((m : ℝ) + 1) (by positivity))
  set C := yosidaApprox A ((n : ℝ) + 1) (by positivity) (hres ((n : ℝ) + 1) (by positivity))
  exact exp_diff_bound_of_contraction_commute B C
    (fun s hs => yosida_exp_contraction A _ (by positivity) _ (hres_bound _ (by positivity)) s hs)
    (fun s hs => yosida_exp_contraction A _ (by positivity) _ (hres_bound _ (by positivity)) s hs)
    (by
      change Commute B C
      simp only [B, C, yosidaApprox]
      rw [commute_iff_eq]
      set m₁ : ℝ := (m : ℝ) + 1
      set n₁ : ℝ := (n : ℝ) + 1
      set Rm := A.resolvent (↑m₁ : ℂ) (hres m₁ (by positivity))
      set Rn := A.resolvent (↑n₁ : ℂ) (hres n₁ (by positivity))
      have hRC := resolvent_commute A (hres m₁ (by positivity)) (hres n₁ (by positivity))
      rw [commute_iff_eq] at hRC
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, neg_sub]
      simp only [mul_smul_comm, smul_mul_assoc]
      rw [hRC]
      simp only [mul_one, one_mul]
      module
      )
    t ht x

theorem yosida_exp_cauchy (A : UnboundedOperator H)
    (hres : ∀ (r : ℝ), 0 < r → (r : ℂ) ∈ A.resolventSet)
    (hres_bound : ∀ (r : ℝ) (hr : 0 < r),
      ‖A.resolvent (↑r : ℂ) (hres r hr)‖ ≤ r⁻¹)
    (t : ℝ) (ht : 0 ≤ t) (x : H) :
    CauchySeq (fun n : ℕ =>
      exp (t • yosidaApprox A ((n : ℝ) + 1)
        (by positivity) (hres ((n : ℝ) + 1) (by positivity))) x) := by
  set E := fun n : ℕ => exp (t • yosidaApprox A ((n : ℝ) + 1)
    (by positivity) (hres ((n : ℝ) + 1) (by positivity))) with hE_def
  have hE_contr : ∀ n : ℕ, ‖E n‖ ≤ 1 := by
    intro n
    exact yosida_exp_contraction A ((n : ℝ) + 1) (by positivity)
      (hres ((n : ℝ) + 1) (by positivity))
      (hres_bound ((n : ℝ) + 1) (by positivity)) t ht
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have hε3 : (0 : ℝ) < ε / 3 := by linarith
  have hdense := A.domain_dense
  rw [dense_iff_closure_eq] at hdense
  have hx_approx : ∃ y : A.domain, ‖x - (↑y : H)‖ < ε / 3 := by
    have hmem : x ∈ closure (A.domain : Set H) := by rw [hdense]; exact Set.mem_univ x
    rw [Metric.mem_closure_iff] at hmem
    obtain ⟨z, hz_mem, hz_dist⟩ := hmem (ε / 3) hε3
    exact ⟨⟨z, hz_mem⟩, by rw [← dist_eq_norm]; exact (dist_comm x z ▸ hz_dist)⟩
  obtain ⟨y, hy_close⟩ := hx_approx
  by_cases ht0 : t = 0
  ·
    refine ⟨0, fun n _ => ?_⟩
    simp only [hE_def, ht0, zero_smul, exp_zero, ContinuousLinearMap.one_apply]
    simp [dist_self]; exact hε
  have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  have hconv_y := yosida_approx_converges_on_domain A hres hres_bound y
  have hAy_cauchy : CauchySeq (fun n : ℕ =>
      yosidaApprox A ((n : ℝ) + 1) (by positivity)
        (hres ((n : ℝ) + 1) (by positivity)) (↑y : H)) := by
    have hAy_tendsto : Filter.Tendsto (fun n : ℕ =>
        yosidaApprox A ((n : ℝ) + 1) (by positivity)
          (hres ((n : ℝ) + 1) (by positivity)) (↑y : H))
        Filter.atTop (nhds (A.toFun y)) := by
      rw [show nhds (A.toFun y) = nhds (0 + A.toFun y) by simp]
      exact Filter.Tendsto.add
        (show Filter.Tendsto (fun n : ℕ =>
          yosidaApprox A ((n : ℝ) + 1) (by positivity)
            (hres ((n : ℝ) + 1) (by positivity)) (↑y : H) - A.toFun y)
          Filter.atTop (nhds 0) from hconv_y)
        tendsto_const_nhds |>.congr (fun n => by simp [sub_add_cancel])
    exact hAy_tendsto.cauchySeq
  have hε3t : (0 : ℝ) < ε / (3 * t) := div_pos hε (by positivity)
  rw [Metric.cauchySeq_iff'] at hAy_cauchy
  obtain ⟨N, hN⟩ := hAy_cauchy (ε / (3 * t)) hε3t
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  calc ‖E n x - E N x‖
      = ‖(E n x - E n (↑y : H)) + (E n (↑y : H) - E N (↑y : H)) + (E N (↑y : H) - E N x)‖ := by
        congr 1; abel
    _ ≤ ‖E n x - E n (↑y : H)‖ + ‖E n (↑y : H) - E N (↑y : H)‖ +
        ‖E N (↑y : H) - E N x‖ := by
        have h1 := norm_add_le (E n x - E n (↑y : H)) (E n (↑y : H) - E N (↑y : H))
        linarith [norm_add_le ((E n x - E n (↑y : H)) + (E n (↑y : H) - E N (↑y : H)))
          (E N (↑y : H) - E N x)]
    _ ≤ ‖x - (↑y : H)‖ + t * ‖yosidaApprox A (↑n + 1) (by positivity) (hres (↑n + 1) (by positivity)) (↑y : H) -
            yosidaApprox A (↑N + 1) (by positivity) (hres (↑N + 1) (by positivity)) (↑y : H)‖ +
        ‖x - (↑y : H)‖ := by
        apply add_le_add
        apply add_le_add
        ·
          rw [show E n x - E n (↑y : H) = E n (x - (↑y : H)) from by
            rw [map_sub]]
          calc ‖E n (x - (↑y : H))‖ ≤ ‖E n‖ * ‖x - (↑y : H)‖ :=
                (E n).le_opNorm _
            _ ≤ 1 * ‖x - (↑y : H)‖ := mul_le_mul_of_nonneg_right (hE_contr n) (norm_nonneg _)
            _ = ‖x - (↑y : H)‖ := one_mul _
        ·
          exact yosida_exp_diff_bound_on_domain A hres hres_bound n N t ht (↑y : H)
        ·
          rw [show E N (↑y : H) - E N x = E N ((↑y : H) - x) from by
            rw [map_sub]]
          calc ‖E N ((↑y : H) - x)‖ ≤ ‖E N‖ * ‖(↑y : H) - x‖ :=
                (E N).le_opNorm _
            _ ≤ 1 * ‖(↑y : H) - x‖ := mul_le_mul_of_nonneg_right (hE_contr N) (norm_nonneg _)
            _ = ‖(↑y : H) - x‖ := one_mul _
            _ = ‖x - (↑y : H)‖ := norm_sub_rev _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        apply add_lt_add
        apply add_lt_add
        · exact hy_close
        ·
          have hAN := hN n hn
          rw [dist_eq_norm] at hAN
          calc t * ‖yosidaApprox A (↑n + 1) _ _ (↑y : H) -
                    yosidaApprox A (↑N + 1) _ _ (↑y : H)‖
              < t * (ε / (3 * t)) := by
                apply mul_lt_mul_of_pos_left hAN ht_pos
            _ = ε / 3 := by field_simp
        · exact hy_close
    _ = ε := by ring

theorem hille_yosida_reverse (A : UnboundedOperator H)
    (_hclosed : A.IsClosed)
    (hres : ∀ (r : ℝ), 0 < r → (r : ℂ) ∈ A.resolventSet)
    (hres_bound : ∀ (r : ℝ) (hr : 0 < r),
      ‖A.resolvent (↑r : ℂ) (hres r hr)‖ ≤ r⁻¹) :
    ∃ (S : C0Semigroup H), S.IsContraction ∧
      (S.generator.graph : Set (H × H)) = (A.graph : Set (H × H)) := by
  set YA : (n : ℕ) → H →L[ℂ] H := fun n =>
    yosidaApprox A ((n : ℝ) + 1) (by positivity) (hres ((n : ℝ) + 1) (by positivity))
  set E : (n : ℕ) → (t : ℝ) → H →L[ℂ] H := fun n t => exp (t • YA n)
  have hcauchy : ∀ (t : ℝ) (ht : 0 ≤ t) (x : H),
      CauchySeq (fun n => E n t x) :=
    fun t ht x => yosida_exp_cauchy A hres hres_bound t ht x
  have hlim_exists : ∀ (t : ℝ) (ht : 0 ≤ t) (x : H),
      ∃ y : H, Tendsto (fun n => E n t x) atTop (nhds y) :=
    fun t ht x => (hcauchy t ht x).tendsto_limUnder |> fun h => ⟨_, h⟩
  have hE_contr : ∀ (n : ℕ) (t : ℝ) (ht : 0 ≤ t), ‖E n t‖ ≤ 1 :=
    fun n t ht => yosida_exp_contraction A ((n : ℝ) + 1) (by positivity)
      (hres ((n : ℝ) + 1) (by positivity))
      (hres_bound ((n : ℝ) + 1) (by positivity)) t ht
  set Tlim : ∀ (t : ℝ), 0 ≤ t → H → H :=
    fun t ht x => limUnder atTop (fun n => E n t x)
  have hTlim_tendsto : ∀ (t : ℝ) (ht : 0 ≤ t) (x : H),
      Tendsto (fun n => E n t x) atTop (nhds (Tlim t ht x)) :=
    fun t ht x => (hcauchy t ht x).tendsto_limUnder
  have hTlim_add : ∀ (t : ℝ) (ht : 0 ≤ t) (x y : H),
      Tlim t ht (x + y) = Tlim t ht x + Tlim t ht y := by
    intro t ht x y
    have h1 := hTlim_tendsto t ht (x + y)
    have h2 := (hTlim_tendsto t ht x).add (hTlim_tendsto t ht y)
    have heq : (fun n => E n t (x + y)) = fun n => E n t x + E n t y := by
      ext n; exact map_add (E n t) x y
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hTlim_smul : ∀ (t : ℝ) (ht : 0 ≤ t) (c : ℂ) (x : H),
      Tlim t ht (c • x) = c • Tlim t ht x := by
    intro t ht c x
    have h1 := hTlim_tendsto t ht (c • x)
    have h2 := (hTlim_tendsto t ht x).const_smul c
    have heq : (fun n => E n t (c • x)) = fun n => c • E n t x := by
      ext n; exact map_smul (E n t) c x
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  have hTlim_bound : ∀ (t : ℝ) (ht : 0 ≤ t) (x : H),
      ‖Tlim t ht x‖ ≤ ‖x‖ := by
    intro t ht x
    apply le_of_tendsto (continuous_norm.continuousAt.tendsto.comp (hTlim_tendsto t ht x))
    apply eventually_atTop.mpr
    exact ⟨0, fun n _ => calc ‖E n t x‖ ≤ ‖E n t‖ * ‖x‖ := (E n t).le_opNorm x
      _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hE_contr n t ht) (norm_nonneg _)
      _ = ‖x‖ := one_mul _⟩
  set Tlm : ∀ (t : ℝ), 0 ≤ t → H →ₗ[ℂ] H := fun t ht =>
    { toFun := Tlim t ht
      map_add' := hTlim_add t ht
      map_smul' := hTlim_smul t ht }
  set Tcl : ∀ (t : ℝ), 0 ≤ t → H →L[ℂ] H := fun t ht =>
    LinearMap.mkContinuous (Tlm t ht) 1
      (fun x => by rw [one_mul]; exact hTlim_bound t ht x)
  have hTcl_eq : ∀ (t : ℝ) (ht : 0 ≤ t) (x : H),
      Tcl t ht x = Tlim t ht x := fun _ _ _ => rfl
  have hTcl_tendsto : ∀ (t : ℝ) (ht : 0 ≤ t) (x : H),
      Tendsto (fun n => E n t x) atTop (nhds (Tcl t ht x)) := by
    intro t ht x
    have : Tcl t ht x = Tlim t ht x := hTcl_eq t ht x
    rw [this]; exact hTlim_tendsto t ht x
  have hTcl_contr : ∀ (t : ℝ) (ht : 0 ≤ t), ‖Tcl t ht‖ ≤ 1 := by
    intro t ht
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x; rw [one_mul]; exact hTlim_bound t ht x
  have hT_zero : Tcl 0 (le_refl 0) = ContinuousLinearMap.id ℂ H := by
    ext x
    show Tlim 0 (le_refl 0) x = x
    have h := hTlim_tendsto 0 (le_refl 0) x
    have heq : (fun n => E n 0 x) = fun _ => x := by
      ext n; simp [E, zero_smul, exp_zero, ContinuousLinearMap.one_apply]
    rw [heq] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  have hT_add : ∀ (s t : { r : ℝ // 0 ≤ r }),
      Tcl (s.val + t.val) (add_nonneg s.property t.property) =
      (Tcl s.val s.property).comp (Tcl t.val t.property) := by
    intro s t
    ext x
    have hEadd : ∀ n, E n (s.val + t.val) = (E n s.val).comp (E n t.val) := by
      intro n
      ext y
      show exp ((s.val + t.val) • YA n) y = (exp (s.val • YA n)) ((exp (t.val • YA n)) y)
      rw [add_smul]
      have hcomm_ya : Commute (s.val • YA n) (t.val • YA n) := by
        show s.val • YA n * (t.val • YA n) = t.val • YA n * (s.val • YA n)
        ext v; simp only [ContinuousLinearMap.mul_apply,
          ContinuousLinearMap.smul_apply]
        conv_lhs =>
          rw [← Complex.coe_smul s.val ((YA n) (t.val • (YA n) v)),
              ← Complex.coe_smul t.val ((YA n) v), map_smul,
              Complex.coe_smul t.val, Complex.coe_smul s.val]
        conv_rhs =>
          rw [← Complex.coe_smul t.val ((YA n) (s.val • (YA n) v)),
              ← Complex.coe_smul s.val ((YA n) v), map_smul,
              Complex.coe_smul s.val, Complex.coe_smul t.val]
        rw [smul_comm]
      rw [← ContinuousLinearMap.mul_apply, ← exp_add_of_commute hcomm_ya]
    have hEadd_x : ∀ n, E n (s.val + t.val) x = E n s.val (E n t.val x) := by
      intro n; rw [hEadd n]; rfl
    have h_lhs := hTcl_tendsto (s.val + t.val) (add_nonneg s.property t.property) x
    rw [show (fun n => E n (s.val + t.val) x) = fun n => E n s.val (E n t.val x) from
      funext hEadd_x] at h_lhs
    set y := Tcl t.val t.property x
    have hEt_lim := hTcl_tendsto t.val t.property x
    have hEs_lim := hTcl_tendsto s.val s.property y
    have h_conv : Tendsto (fun n => E n s.val (E n t.val x)) atTop (nhds (Tcl s.val s.property y)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hε2 : (0 : ℝ) < ε / 2 := by linarith
      rw [Metric.tendsto_atTop] at hEs_lim
      obtain ⟨N₁, hN₁⟩ := hEs_lim (ε / 2) hε2
      rw [Metric.tendsto_atTop] at hEt_lim
      obtain ⟨N₂, hN₂⟩ := hEt_lim (ε / 2) hε2
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      rw [dist_eq_norm]
      calc ‖E n s.val (E n t.val x) - Tcl s.val s.property y‖
          = ‖(E n s.val (E n t.val x) - E n s.val y) +
              (E n s.val y - Tcl s.val s.property y)‖ := by congr 1; abel
        _ ≤ ‖E n s.val (E n t.val x) - E n s.val y‖ +
              ‖E n s.val y - Tcl s.val s.property y‖ := norm_add_le _ _
        _ = ‖E n s.val (E n t.val x - y)‖ +
              ‖E n s.val y - Tcl s.val s.property y‖ := by rw [map_sub]
        _ ≤ ‖E n t.val x - y‖ +
              ‖E n s.val y - Tcl s.val s.property y‖ := by
            gcongr
            calc ‖E n s.val (E n t.val x - y)‖
                ≤ ‖E n s.val‖ * ‖E n t.val x - y‖ := (E n s.val).le_opNorm _
              _ ≤ 1 * ‖E n t.val x - y‖ :=
                  mul_le_mul_of_nonneg_right (hE_contr n s.val s.property) (norm_nonneg _)
              _ = ‖E n t.val x - y‖ := one_mul _
        _ < ε / 2 + ε / 2 := by
            apply add_lt_add
            · rw [← dist_eq_norm]; exact hN₂ n (le_of_max_le_right hn)
            · rw [← dist_eq_norm]; exact hN₁ n (le_of_max_le_left hn)
        _ = ε := by ring
    exact tendsto_nhds_unique h_lhs h_conv
  have hTcl_EN_bound : ∀ (y : A.domain) (N : ℕ) (t : ℝ) (ht : 0 ≤ t),
      ‖Tcl t ht (↑y : H) - E N t (↑y : H)‖ ≤
        t * ‖A.toFun y - YA N (↑y : H)‖ := by
    intro y N t ht
    have hbd : ∀ m : ℕ,
        ‖E m t (↑y : H) - E N t (↑y : H)‖ ≤
          t * ‖YA m (↑y : H) - YA N (↑y : H)‖ :=
      fun m => yosida_exp_diff_bound_on_domain
        A hres hres_bound m N t ht (↑y : H)
    have hlim_lhs : Tendsto
        (fun m => ‖E m t (↑y : H) - E N t (↑y : H)‖)
        atTop (nhds ‖Tcl t ht (↑y : H) - E N t (↑y : H)‖) :=
      (continuous_norm.tendsto _).comp
        ((hTcl_tendsto t ht (↑y : H)).sub tendsto_const_nhds)
    have hYA_lim : Tendsto (fun m => YA m (↑y : H))
        atTop (nhds (A.toFun y)) := by
      have h1 : Tendsto
          (fun m => YA m (↑y : H) - A.toFun y + A.toFun y)
          atTop (nhds (0 + A.toFun y)) :=
        (yosida_approx_converges_on_domain
          A hres hres_bound y).add tendsto_const_nhds
      simp only [sub_add_cancel, zero_add] at h1
      exact h1
    have hlim_rhs : Tendsto
        (fun m => t * ‖YA m (↑y : H) - YA N (↑y : H)‖)
        atTop (nhds (t * ‖A.toFun y - YA N (↑y : H)‖)) :=
      tendsto_const_nhds.mul
        ((continuous_norm.tendsto _).comp
          (hYA_lim.sub tendsto_const_nhds))
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hbd
  have hT_strong_cont : ∀ (x : H),
      Continuous (fun t : { r : ℝ // 0 ≤ r } => Tcl t.val t.property x) := by
    intro x
    have hTcl_EN_bound : ∀ (y : A.domain) (N : ℕ) (t : ℝ) (ht : 0 ≤ t),
        ‖Tcl t ht (↑y : H) - E N t (↑y : H)‖ ≤
          t * ‖A.toFun y - YA N (↑y : H)‖ := by
      intro y N t ht
      have hbd : ∀ m : ℕ,
          ‖E m t (↑y : H) - E N t (↑y : H)‖ ≤
            t * ‖YA m (↑y : H) - YA N (↑y : H)‖ :=
        fun m => yosida_exp_diff_bound_on_domain A hres hres_bound m N t ht (↑y : H)
      have hlim_lhs : Tendsto (fun m => ‖E m t (↑y : H) - E N t (↑y : H)‖)
          atTop (nhds ‖Tcl t ht (↑y : H) - E N t (↑y : H)‖) :=
        (continuous_norm.tendsto _).comp
          ((hTcl_tendsto t ht (↑y : H)).sub tendsto_const_nhds)
      have hconv_y := yosida_approx_converges_on_domain A hres hres_bound y
      have hYA_lim : Tendsto (fun m => YA m (↑y : H)) atTop (nhds (A.toFun y)) := by
        have h1 : Tendsto (fun m => YA m (↑y : H) - A.toFun y + A.toFun y)
            atTop (nhds (0 + A.toFun y)) := hconv_y.add tendsto_const_nhds
        simp only [sub_add_cancel, zero_add] at h1
        exact h1
      have hlim_rhs : Tendsto (fun m => t * ‖YA m (↑y : H) - YA N (↑y : H)‖)
          atTop (nhds (t * ‖A.toFun y - YA N (↑y : H)‖)) :=
        tendsto_const_nhds.mul
          ((continuous_norm.tendsto _).comp (hYA_lim.sub tendsto_const_nhds))
      exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hbd
    have hE_cont : ∀ (n : ℕ),
        Continuous (fun t : { r : ℝ // 0 ≤ r } => E n t.val x) := by
      intro n
      have h1 : Continuous (fun t : { r : ℝ // 0 ≤ r } => t.val • YA n) :=
        continuous_subtype_val.smul continuous_const
      have h2 : Continuous (fun t : { r : ℝ // 0 ≤ r } => exp (t.val • YA n)) :=
        exp_continuous.comp h1
      exact h2.clm_apply continuous_const
    rw [Metric.continuous_iff]
    intro t₀ ε hε
    have hε12 : (0 : ℝ) < ε / 12 := by linarith
    have hdense := A.domain_dense
    rw [dense_iff_closure_eq] at hdense
    have hx_approx : ∃ y : A.domain, ‖x - (↑y : H)‖ < ε / 12 := by
      have hmem : x ∈ closure (A.domain : Set H) := by rw [hdense]; exact Set.mem_univ x
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨z, hz_mem, hz_dist⟩ := hmem (ε / 12) hε12
      exact ⟨⟨z, hz_mem⟩, by rw [← dist_eq_norm]; exact dist_comm x z ▸ hz_dist⟩
    obtain ⟨y, hy_close⟩ := hx_approx
    set K := t₀.val + 1 with hK_def
    have hK_pos : (0 : ℝ) < K := by linarith [t₀.property]
    have hconv_y := yosida_approx_converges_on_domain A hres hres_bound y
    have hYA_diff_lim : Tendsto (fun n => ‖A.toFun y - YA n (↑y : H)‖) atTop (nhds 0) := by
      have h1 : Tendsto (fun n => YA n (↑y : H) - A.toFun y) atTop (nhds 0) := hconv_y
      have h2 : Tendsto (fun n => ‖YA n (↑y : H) - A.toFun y‖) atTop (nhds 0) :=
        tendsto_norm_zero.comp h1
      convert h2 using 1
      ext n; exact norm_sub_rev _ _
    rw [Metric.tendsto_atTop] at hYA_diff_lim
    obtain ⟨N, hN⟩ := hYA_diff_lim (ε / (6 * K)) (by positivity)
    have hN_bound : ‖A.toFun y - YA N (↑y : H)‖ < ε / (6 * K) := by
      have := hN N (le_refl N)
      rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
    have hEN_cont := Metric.continuous_iff.mp (hE_cont N) t₀ (ε / 3) (by linarith)
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hEN_cont
    refine ⟨min δ₁ 1, lt_min hδ₁_pos one_pos, fun t ht_dist => ?_⟩
    have ht_lt_δ₁ : dist t t₀ < δ₁ := lt_of_lt_of_le ht_dist (min_le_left _ _)
    have ht_lt_1 : dist t t₀ < 1 := lt_of_lt_of_le ht_dist (min_le_right _ _)
    have ht_le_K : t.val ≤ K := by
      have := Subtype.dist_eq t t₀
      rw [Real.dist_eq] at this
      have habs : |t.val - t₀.val| < 1 := by rw [← this]; exact ht_lt_1
      linarith [abs_sub_lt_iff.mp habs]
    rw [dist_eq_norm]
    calc ‖Tcl t.val t.property x - Tcl t₀.val t₀.property x‖
        = ‖(Tcl t.val t.property x - E N t.val x) +
            (E N t.val x - E N t₀.val x) +
            (E N t₀.val x - Tcl t₀.val t₀.property x)‖ := by congr 1; abel
      _ ≤ ‖Tcl t.val t.property x - E N t.val x‖ +
            ‖E N t.val x - E N t₀.val x‖ +
            ‖E N t₀.val x - Tcl t₀.val t₀.property x‖ := by
          linarith [norm_add_le (Tcl t.val t.property x - E N t.val x)
                      (E N t.val x - E N t₀.val x),
                    norm_add_le ((Tcl t.val t.property x - E N t.val x) +
                      (E N t.val x - E N t₀.val x))
                      (E N t₀.val x - Tcl t₀.val t₀.property x)]
      _ < ε / 3 + ε / 3 + ε / 3 := by
          apply add_lt_add
          apply add_lt_add
          ·
            calc ‖Tcl t.val t.property x - E N t.val x‖
                = ‖(Tcl t.val t.property (x - ↑y) + Tcl t.val t.property (↑y : H) -
                    E N t.val (↑y : H) - E N t.val (x - ↑y))‖ := by
                  congr 1
                  rw [map_sub (Tcl t.val t.property), map_sub (E N t.val)]
                  abel
              _ = ‖Tcl t.val t.property (x - ↑y) -
                    E N t.val (x - ↑y) +
                    (Tcl t.val t.property (↑y : H) - E N t.val (↑y : H))‖ := by
                  congr 1; abel
              _ ≤ ‖Tcl t.val t.property (x - ↑y) - E N t.val (x - ↑y)‖ +
                    ‖Tcl t.val t.property (↑y : H) - E N t.val (↑y : H)‖ :=
                  norm_add_le _ _
              _ ≤ (‖Tcl t.val t.property (x - ↑y)‖ + ‖E N t.val (x - ↑y)‖) +
                    ‖Tcl t.val t.property (↑y : H) - E N t.val (↑y : H)‖ := by
                  gcongr; exact norm_sub_le _ _
              _ ≤ (‖x - ↑y‖ + ‖x - ↑y‖) +
                    (t.val * ‖A.toFun y - YA N (↑y : H)‖) := by
                  gcongr
                  · calc ‖Tcl t.val t.property (x - ↑y)‖
                        ≤ ‖Tcl t.val t.property‖ * ‖x - ↑y‖ :=
                          (Tcl t.val t.property).le_opNorm _
                      _ ≤ 1 * ‖x - ↑y‖ :=
                          mul_le_mul_of_nonneg_right (hTcl_contr t.val t.property) (norm_nonneg _)
                      _ = ‖x - ↑y‖ := one_mul _
                  · calc ‖E N t.val (x - ↑y)‖
                        ≤ ‖E N t.val‖ * ‖x - ↑y‖ := (E N t.val).le_opNorm _
                      _ ≤ 1 * ‖x - ↑y‖ :=
                          mul_le_mul_of_nonneg_right (hE_contr N t.val t.property)
                            (norm_nonneg _)
                      _ = ‖x - ↑y‖ := one_mul _
                  · exact hTcl_EN_bound y N t.val t.property
              _ < (ε / 12 + ε / 12) + K * (ε / (6 * K)) := by
                  apply add_lt_add
                  · exact add_lt_add hy_close hy_close
                  · calc t.val * ‖A.toFun y - YA N (↑y : H)‖
                        ≤ K * ‖A.toFun y - YA N (↑y : H)‖ :=
                          mul_le_mul_of_nonneg_right ht_le_K (norm_nonneg _)
                      _ < K * (ε / (6 * K)) :=
                          mul_lt_mul_of_pos_left hN_bound hK_pos
              _ = ε / 3 := by
                  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
                  field_simp; ring
          ·
            rw [← dist_eq_norm]
            exact hδ₁ t ht_lt_δ₁
          ·
            rw [norm_sub_rev]
            calc ‖Tcl t₀.val t₀.property x - E N t₀.val x‖
                = ‖(Tcl t₀.val t₀.property (x - ↑y) -
                    E N t₀.val (x - ↑y)) +
                    (Tcl t₀.val t₀.property (↑y : H) -
                      E N t₀.val (↑y : H))‖ := by
                  congr 1
                  rw [map_sub (Tcl t₀.val t₀.property),
                      map_sub (E N t₀.val)]
                  abel
              _ ≤ ‖Tcl t₀.val t₀.property (x - ↑y) -
                    E N t₀.val (x - ↑y)‖ +
                    ‖Tcl t₀.val t₀.property (↑y : H) -
                      E N t₀.val (↑y : H)‖ := norm_add_le _ _
              _ ≤ (‖x - ↑y‖ + ‖x - ↑y‖) +
                    (t₀.val * ‖A.toFun y - YA N (↑y : H)‖) := by
                  gcongr
                  · calc ‖Tcl t₀.val t₀.property (x - ↑y) -
                          E N t₀.val (x - ↑y)‖
                        ≤ ‖Tcl t₀.val t₀.property (x - ↑y)‖ +
                            ‖E N t₀.val (x - ↑y)‖ := norm_sub_le _ _
                      _ ≤ ‖x - ↑y‖ + ‖x - ↑y‖ := by
                          gcongr
                          · calc ‖Tcl t₀.val t₀.property (x - ↑y)‖
                                ≤ ‖Tcl t₀.val t₀.property‖ * ‖x - ↑y‖ :=
                                  (Tcl t₀.val t₀.property).le_opNorm _
                              _ ≤ 1 * ‖x - ↑y‖ :=
                                  mul_le_mul_of_nonneg_right
                                    (hTcl_contr t₀.val t₀.property)
                                    (norm_nonneg _)
                              _ = ‖x - ↑y‖ := one_mul _
                          · calc ‖E N t₀.val (x - ↑y)‖
                                ≤ ‖E N t₀.val‖ * ‖x - ↑y‖ :=
                                  (E N t₀.val).le_opNorm _
                              _ ≤ 1 * ‖x - ↑y‖ :=
                                  mul_le_mul_of_nonneg_right
                                    (hE_contr N t₀.val t₀.property)
                                    (norm_nonneg _)
                              _ = ‖x - ↑y‖ := one_mul _
                  · exact hTcl_EN_bound y N t₀.val t₀.property
              _ < (ε / 12 + ε / 12) +
                    K * (ε / (6 * K)) := by
                  apply add_lt_add
                  · exact add_lt_add hy_close hy_close
                  · calc t₀.val * ‖A.toFun y - YA N (↑y : H)‖
                        ≤ K * ‖A.toFun y - YA N (↑y : H)‖ := by
                          apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
                          linarith [t₀.property]
                      _ < K * (ε / (6 * K)) :=
                          mul_lt_mul_of_pos_left hN_bound hK_pos
              _ = ε / 3 := by
                  have hK_ne : K ≠ 0 := ne_of_gt hK_pos
                  field_simp; ring
      _ = ε := by ring
  refine ⟨{
    T := fun t => Tcl t.val t.property
    map_zero := hT_zero
    map_add := hT_add
    strong_continuity := hT_strong_cont
  }, ?_, ?_⟩
  · intro t
    exact hTcl_contr t.val t.property
  ·
    set S : C0Semigroup H := {
      T := fun t => Tcl t.val t.property
      map_zero := hT_zero
      map_add := hT_add
      strong_continuity := hT_strong_cont
    } with hS_def
    have hA_sub_G :
        (A.graph : Set (H × H)) ⊆ (S.generator.graph : Set (H × H)) := by
      intro p hp
      obtain ⟨xA, hxA⟩ := hp
      set v := (↑xA : H)
      set Av := A.toFun xA
      have hgen_lim : Tendsto
          (fun t : ℝ => if h : 0 ≤ t then
            (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ v - v) else 0)
          (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds Av) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hconv := yosida_approx_converges_on_domain
          A hres hres_bound xA
        rw [Metric.tendsto_atTop] at hconv
        obtain ⟨N, hN⟩ := hconv (ε / 3) (by linarith)
        specialize hN N (le_refl N)
        rw [dist_zero_right] at hN
        have hderiv_met : Tendsto
            (fun h : ℝ => h⁻¹ • (E N h v - v))
            (nhdsWithin (0 : ℝ) (Ioi 0))
            (nhds ((YA N) v)) := by
          have hd : HasDerivAt (fun u : ℝ => exp (u • YA N))
              (exp ((0 : ℝ) • YA N) * YA N) (0 : ℝ) :=
            hasDerivAt_exp_smul_const (YA N) (0 : ℝ)
          rw [zero_smul, exp_zero, one_mul] at hd
          have hslope := hd.tendsto_slope_zero_right
          simp only [zero_add, zero_smul, exp_zero] at hslope
          have eval_cont : Continuous (fun (f : H →L[ℂ] H) => f v) :=
            (ContinuousLinearMap.apply ℂ H v).continuous
          have hslope_v := (eval_cont.continuousAt).tendsto.comp hslope
          convert hslope_v using 1
          funext h
          simp only [Function.comp_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.sub_apply, one_apply_eq_self]
          rfl
        rw [Metric.tendsto_nhdsWithin_nhds] at hderiv_met
        obtain ⟨δ, hδ_pos, hδ⟩ := hderiv_met (ε / 3) (by linarith)
        refine ⟨δ, hδ_pos, fun h hh hdist => ?_⟩
        have hh_pos : 0 < h := mem_Ioi.mp hh
        rw [dif_pos (le_of_lt hh_pos)]
        rw [dist_eq_norm]
        calc ‖(h⁻¹ : ℝ) • (S.T ⟨h, le_of_lt hh_pos⟩ v - v)
                - Av‖
            = ‖((h⁻¹ : ℝ) • (Tcl h (le_of_lt hh_pos) v - v))
                - Av‖ := by rfl
          _ ≤ ‖(h⁻¹ : ℝ) •
                (Tcl h (le_of_lt hh_pos) v - E N h v)‖ +
              ‖(h⁻¹ : ℝ) • (E N h v - v) - (YA N) v‖ +
              ‖(YA N) v - Av‖ := by
              calc ‖(h⁻¹ : ℝ) •
                    (Tcl h (le_of_lt hh_pos) v - v) - Av‖
                  = ‖(h⁻¹ : ℝ) •
                      (Tcl h (le_of_lt hh_pos) v - E N h v) +
                    ((h⁻¹ : ℝ) • (E N h v - v) - (YA N) v) +
                    ((YA N) v - Av)‖ := by
                    congr 1
                    have : (h⁻¹ : ℝ) •
                        (Tcl h (le_of_lt hh_pos) v - v) =
                      (h⁻¹ : ℝ) •
                        (Tcl h (le_of_lt hh_pos) v - E N h v) +
                      (h⁻¹ : ℝ) • (E N h v - v) := by
                      rw [smul_sub, smul_sub, smul_sub]
                      abel
                    rw [this]; abel
                _ ≤ ‖(h⁻¹ : ℝ) •
                      (Tcl h (le_of_lt hh_pos) v - E N h v) +
                    ((h⁻¹ : ℝ) • (E N h v - v) - (YA N) v)‖ +
                    ‖(YA N) v - Av‖ := norm_add_le _ _
                _ ≤ ‖(h⁻¹ : ℝ) •
                      (Tcl h (le_of_lt hh_pos) v - E N h v)‖ +
                    ‖(h⁻¹ : ℝ) • (E N h v - v) - (YA N) v‖ +
                    ‖(YA N) v - Av‖ := by
                    gcongr; exact norm_add_le _ _
          _ < ε / 3 + ε / 3 + ε / 3 := by
              have h1 : ‖(h⁻¹ : ℝ) •
                  (Tcl h (le_of_lt hh_pos) v - E N h v)‖
                  < ε / 3 := by
                rw [norm_smul, Real.norm_eq_abs,
                    abs_inv, abs_of_pos hh_pos]
                have hbound := hTcl_EN_bound xA N h
                  (le_of_lt hh_pos)
                calc h⁻¹ * ‖Tcl h (le_of_lt hh_pos) v -
                      E N h v‖
                    ≤ h⁻¹ * (h * ‖Av - YA N v‖) := by
                      gcongr
                  _ = ‖Av - YA N v‖ := by
                      rw [inv_mul_cancel_left₀ (ne_of_gt hh_pos)]
                  _ = ‖YA N v - Av‖ := by rw [norm_sub_rev]
                  _ < ε / 3 := hN
              have h2 : ‖(h⁻¹ : ℝ) • (E N h v - v) -
                  (YA N) v‖ < ε / 3 := by
                have hh' := hδ hh (by
                  rw [Real.dist_eq, sub_zero]
                  rwa [Real.dist_eq, sub_zero] at hdist)
                rw [dist_eq_norm] at hh'
                exact hh'
              have h3 : ‖(YA N) v - Av‖ < ε / 3 := hN
              linarith
          _ = ε := by ring
      have hmem : v ∈ (S.generator.domain : Set H) :=
        ⟨Av, hgen_lim⟩
      have hval : S.generator.toFun ⟨v, hmem⟩ = Av := by
        exact tendsto_nhds_unique
          (⟨v, hmem⟩ : S.generator.domain).property.choose_spec
          hgen_lim
      rw [← hxA]
      exact ⟨⟨v, hmem⟩, Prod.ext rfl hval⟩
    have hG_sub_A :
        (S.generator.graph : Set (H × H)) ⊆ (A.graph : Set (H × H)) := by
      have hG_diss : ∀ (x : S.generator.domain),
          ((@inner ℂ H _ (S.generator.toFun x) (↑x : H)) : ℂ).re ≤ 0 := by
        intro ⟨x, hx_mem⟩
        have hquot_le : ∀ (h : ℝ) (hh : 0 < h),
            ((@inner ℂ H _
              ((h⁻¹ : ℝ) • (S.T ⟨h, le_of_lt hh⟩ x - x))
              x) : ℂ).re ≤ 0 := by
          intro h hh
          have hval := S.T ⟨h, le_of_lt hh⟩ x - x
          suffices hsuff : h⁻¹ * ((@inner ℂ H _
              (S.T ⟨h, le_of_lt hh⟩ x - x) x) : ℂ).re ≤ 0 by
            convert hsuff using 1
            set w := S.T ⟨h, le_of_lt hh⟩ x - x
            have hsmul_eq : (h⁻¹ : ℝ) • w =
                ((↑h : ℂ))⁻¹ • w := by
              rw [← Complex.ofReal_inv]
              exact (algebraMap_smul ℂ (h⁻¹ : ℝ) w).symm
            rw [hsmul_eq, inner_smul_left, map_inv₀, Complex.conj_ofReal,
                ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
                Complex.ofReal_im, zero_mul, sub_zero]
          apply mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt hh))
          rw [inner_sub_left, Complex.sub_re]
          have hcs := norm_inner_le_norm (𝕜 := ℂ) (S.T ⟨h, le_of_lt hh⟩ x) x
          have hcontr := hTcl_contr h (le_of_lt hh)
          have hTx_norm : ‖S.T ⟨h, le_of_lt hh⟩ x‖ ≤ ‖x‖ :=
            calc ‖S.T ⟨h, le_of_lt hh⟩ x‖
                ≤ ‖S.T ⟨h, le_of_lt hh⟩‖ * ‖x‖ :=
                  (S.T ⟨h, le_of_lt hh⟩).le_opNorm x
              _ ≤ 1 * ‖x‖ := by gcongr
              _ = ‖x‖ := one_mul _
          have hre_le : ((@inner ℂ H _
              (S.T ⟨h, le_of_lt hh⟩ x) x) : ℂ).re
              ≤ ‖x‖ * ‖x‖ := by
            calc ((@inner ℂ H _
                  (S.T ⟨h, le_of_lt hh⟩ x) x) : ℂ).re
                ≤ ‖(@inner ℂ H _
                    (S.T ⟨h, le_of_lt hh⟩ x) x)‖ :=
                  Complex.re_le_norm _
              _ ≤ ‖S.T ⟨h, le_of_lt hh⟩ x‖ * ‖x‖ :=
                  norm_inner_le_norm _ _
              _ ≤ ‖x‖ * ‖x‖ := by gcongr
          have hxx : ((@inner ℂ H _ x x) : ℂ).re = ‖x‖ * ‖x‖ := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
            simp [Complex.ofReal_re, sq]
          linarith
        have inner_x_cont : Continuous (fun w : H =>
            ((@inner ℂ H _ w x) : ℂ).re) := by
          exact Complex.continuous_re.comp (continuous_id.inner continuous_const)
        have hGx_eq : S.generator.toFun ⟨x, hx_mem⟩ = hx_mem.choose := rfl
        suffices h : ((@inner ℂ H _ hx_mem.choose x) : ℂ).re ≤ 0 by
          exact h
        apply le_of_tendsto
          (inner_x_cont.continuousAt.tendsto.comp hx_mem.choose_spec)
        rw [Filter.eventually_iff_exists_mem]
        exact ⟨Ioi 0, self_mem_nhdsWithin, fun h hh => by
          simp only [Function.comp_def, dif_pos (le_of_lt (mem_Ioi.mp hh))]
          exact hquot_le h (mem_Ioi.mp hh)⟩
      have hG_inj : ∀ (r : ℝ) (hr : 0 < r),
          Function.Injective (S.generator.shiftByScalar (↑r : ℂ)) := by
        intro r hr x y hxy
        have hdiff : S.generator.shiftByScalar (↑r : ℂ) (x - y) = 0 := by
          rw [map_sub]; exact sub_eq_zero.mpr hxy
        by_cases hne : (↑(x - y) : H) = 0
        · exact Subtype.ext (sub_eq_zero.mp (by
            rw [S.generator.domain.coe_sub] at hne; exact hne))
        · exfalso
          have hshift : S.generator.shiftByScalar (↑r : ℂ) (x - y)
              = S.generator.toFun (x - y) - (↑r : ℂ) • (↑(x - y) : H) := rfl
          have hre : ((@inner ℂ H _
              (S.generator.shiftByScalar (↑r : ℂ) (x - y))
              (↑(x - y) : H)) : ℂ).re
              = ((@inner ℂ H _ (S.generator.toFun (x - y))
                  (↑(x - y) : H)) : ℂ).re
                - r * ‖(↑(x - y) : H)‖ ^ 2 := by
            rw [hshift, inner_sub_left, Complex.sub_re]
            congr 1
            rw [inner_smul_left, Complex.conj_ofReal,
                inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
            change ((↑r : ℂ) * (↑(‖(↑(x - y) : H)‖) : ℂ) ^ 2).re
                = r * ‖(↑(x - y) : H)‖ ^ 2
            have h1 : ((↑(‖(↑(x - y) : H)‖) : ℂ) ^ 2 : ℂ) =
                ((↑(‖(↑(x - y) : H)‖ ^ 2) : ℂ) : ℂ) := by push_cast; ring
            rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
          have hle : ((@inner ℂ H _
              (S.generator.shiftByScalar (↑r : ℂ) (x - y))
              (↑(x - y) : H)) : ℂ).re
              ≤ -(r * ‖(↑(x - y) : H)‖ ^ 2) := by
            rw [hre]; linarith [hG_diss (x - y)]
          rw [hdiff] at hle
          simp only [inner_zero_left, Complex.zero_re] at hle
          have hpos : 0 < r * ‖(↑(x - y) : H)‖ ^ 2 := by
            exact mul_pos hr (sq_pos_of_pos (norm_pos_iff.mpr hne))
          linarith
      have hA_surj : ∀ (r : ℝ) (hr : 0 < r),
          Function.Surjective (A.shiftByScalar (↑r : ℂ)) :=
        fun r hr => (hres r hr).1.2
      intro p hp
      obtain ⟨xG, hxG⟩ := hp
      set r : ℝ := 1 with hr_def
      have hr_pos : (0 : ℝ) < r := by norm_num
      set y := S.generator.shiftByScalar (↑r : ℂ) xG
      obtain ⟨zA, hzA⟩ := hA_surj r hr_pos y
      have hzA_in_A_graph : ((↑zA : H), A.toFun zA) ∈
          (A.graph : Set (H × H)) :=
        ⟨zA, rfl⟩
      have hzA_in_G_graph := hA_sub_G hzA_in_A_graph
      obtain ⟨zG, hzG_eq⟩ := hzA_in_G_graph
      have hzG_coe : (↑zG : H) = (↑zA : H) :=
        congr_arg Prod.fst hzG_eq
      have hGzG_eq_AzA : S.generator.toFun zG = A.toFun zA :=
        congr_arg Prod.snd hzG_eq
      have hG_shift_zG : S.generator.shiftByScalar (↑r : ℂ) zG = y := by
        show S.generator.toFun zG - (↑r : ℂ) • (↑zG : H) = y
        rw [hGzG_eq_AzA, hzG_coe]
        exact hzA
      have hzG_eq_xG : zG = xG :=
        hG_inj r hr_pos hG_shift_zG
      rw [← hxG]
      refine ⟨zA, Prod.ext ?_ ?_⟩
      · exact hzG_coe.symm.trans (congr_arg Subtype.val hzG_eq_xG)
      · rw [← hGzG_eq_AzA, congr_arg S.generator.toFun hzG_eq_xG]
    exact Set.Subset.antisymm hG_sub_A hA_sub_G

theorem dissipative_shiftByScalar_norm_bound
    (A : UnboundedOperator H)
    (hdiss : ∀ (x : A.domain), ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0)
    (r : ℝ) (hr : 0 < r) (x : A.domain) :
    r * ‖(↑x : H)‖ ≤ ‖A.shiftByScalar (↑r : ℂ) x‖ := by
  by_cases hx : (↑x : H) = 0
  · simp [hx]
  ·
    have hshift : A.shiftByScalar (↑r : ℂ) x = A.toFun x - (↑r : ℂ) • (↑x : H) :=
      rfl
    have hre : ((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H)) : ℂ).re
        = ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re - r * ‖(↑x : H)‖ ^ 2 := by
      rw [hshift, inner_sub_left, Complex.sub_re]
      congr 1
      rw [inner_smul_left, Complex.conj_ofReal]
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      change ((↑r : ℂ) * (↑(‖(↑x : H)‖) : ℂ) ^ 2).re = r * ‖(↑x : H)‖ ^ 2
      have h1 : ((↑(‖(↑x : H)‖) : ℂ) ^ 2 : ℂ) = ((↑(‖(↑x : H)‖ ^ 2) : ℂ) : ℂ) := by
        push_cast; ring
      rw [h1, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hle : ((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H)) : ℂ).re
        ≤ -(r * ‖(↑x : H)‖ ^ 2) := by
      rw [hre]; linarith [hdiss x]
    have hnonpos : ((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H)) : ℂ).re ≤ 0 := by
      have h1 : 0 ≤ r * ‖(↑x : H)‖ ^ 2 := mul_nonneg hr.le (sq_nonneg _)
      linarith
    have habs_re : r * ‖(↑x : H)‖ ^ 2
        ≤ |(((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H)) : ℂ).re)| := by
      rw [abs_of_nonpos hnonpos]
      linarith
    have hcs : |(((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H)) : ℂ).re)|
        ≤ ‖A.shiftByScalar (↑r : ℂ) x‖ * ‖(↑x : H)‖ := by
      calc |(((@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H)) : ℂ).re)|
          ≤ ‖(@inner ℂ H _ (A.shiftByScalar (↑r : ℂ) x) (↑x : H))‖ :=
            Complex.abs_re_le_norm _
        _ ≤ ‖A.shiftByScalar (↑r : ℂ) x‖ * ‖(↑x : H)‖ :=
            norm_inner_le_norm _ _
    have hxne : ‖(↑x : H)‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hxpos : 0 < ‖(↑x : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxne)
    have hchain : r * ‖(↑x : H)‖ ^ 2 ≤ ‖A.shiftByScalar (↑r : ℂ) x‖ * ‖(↑x : H)‖ :=
      le_trans habs_re hcs
    have hchain' : r * ‖(↑x : H)‖ * ‖(↑x : H)‖ ≤ ‖A.shiftByScalar (↑r : ℂ) x‖ * ‖(↑x : H)‖ := by
      rw [sq] at hchain; linarith
    exact le_of_mul_le_mul_right hchain' hxpos

theorem dissipative_shiftByScalar_injective
    (A : UnboundedOperator H)
    (hdiss : ∀ (x : A.domain), ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0)
    (r : ℝ) (hr : 0 < r) :
    Function.Injective (A.shiftByScalar (↑r : ℂ)) := by
  intro x y hxy
  have hdiff : A.shiftByScalar (↑r : ℂ) (x - y) = 0 := by
    rw [map_sub]; exact sub_eq_zero.mpr hxy
  have hbound := dissipative_shiftByScalar_norm_bound A hdiss r hr (x - y)
  rw [hdiff, norm_zero] at hbound
  have hnorm : ‖(↑(x - y) : H)‖ = 0 := by
    nlinarith [norm_nonneg (↑(x - y) : H)]
  rw [norm_eq_zero] at hnorm
  have hsub_coe : (↑(x - y) : H) = (↑x : H) - (↑y : H) := A.domain.coe_sub x y
  rw [hsub_coe] at hnorm
  exact Subtype.ext (sub_eq_zero.mp hnorm)

theorem dissipative_surjective_resolvent
    (A : UnboundedOperator H)
    (hclosed : A.IsClosed)
    (hdiss : ∀ (x : A.domain), ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0)
    (r : ℝ) (hr : 0 < r)
    (hsurj : Function.Surjective (A.shiftByScalar (↑r : ℂ))) :
    (↑r : ℂ) ∈ A.resolventSet := by
  have hinj := dissipative_shiftByScalar_injective A hdiss r hr
  have hbij : Function.Bijective (A.shiftByScalar (↑r : ℂ)) := ⟨hinj, hsurj⟩
  have hR := A.closed_bijective_boundedInverse (↑r : ℂ) hclosed hinj hsurj
  exact ⟨hbij, hR⟩

theorem dissipative_resolvent_norm_le
    (A : UnboundedOperator H)
    (hdiss : ∀ (x : A.domain), ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0)
    (r : ℝ) (hr : 0 < r)
    (hr_res : (↑r : ℂ) ∈ A.resolventSet) :
    ‖A.resolvent (↑r : ℂ) hr_res‖ ≤ r⁻¹ := by
  set R := A.resolvent (↑r : ℂ) hr_res
  have R_spec := hr_res.2.choose_spec
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity : (0 : ℝ) ≤ r⁻¹)
  intro y
  obtain ⟨x, hx_shift, hR_eq⟩ := R_spec y
  have hbound := dissipative_shiftByScalar_norm_bound A hdiss r hr x
  rw [hx_shift] at hbound
  have hRy : ‖R y‖ = ‖(↑x : H)‖ := by rw [show R y = ↑x from hR_eq]
  rw [hRy]
  rwa [le_inv_mul_iff₀ hr]

theorem resolventSet_mem_of_dist_lt
    (A : UnboundedOperator H)
    (z₀ : ℂ) (hz₀ : z₀ ∈ A.resolventSet)
    (w : ℂ) (hw : ‖w - z₀‖ * ‖A.resolvent z₀ hz₀‖ < 1) :
    w ∈ A.resolventSet := by
  have hopen := @UnboundedOperator.resolventSet_isOpen _ _ _ _ A
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε_pos, hball⟩ := hopen z₀ hz₀
  set R₀ := A.resolvent z₀ hz₀ with hR₀_def
  have R₀_spec := hz₀.2.choose_spec
  have hnorm : ‖(w - z₀) • R₀‖ < 1 := by rwa [norm_smul]
  set S := (w - z₀) • R₀ with hS_def
  have hunit : IsUnit (1 - S) := isUnit_one_sub_of_norm_lt_one hnorm
  obtain ⟨u, hu⟩ := hunit
  set R_w := (↑u⁻¹ : H →L[ℂ] H).comp R₀ with hR_w_def
  have hu_inv : ∀ v : H, (↑u : H →L[ℂ] H) ((↑u⁻¹ : H →L[ℂ] H) v) = v := by
    intro v; show ((↑u : H →L[ℂ] H) * ↑u⁻¹) v = v; simp [u.mul_inv]
  have hu_inv' : ∀ v : H, (↑u⁻¹ : H →L[ℂ] H) ((↑u : H →L[ℂ] H) v) = v := by
    intro v; show ((↑u⁻¹ : H →L[ℂ] H) * ↑u) v = v; simp [u.inv_mul]
  have hu_eq : (↑u : H →L[ℂ] H) = 1 - S := hu
  have hR_w_fp : ∀ y : H, R_w y = R₀ (y + (w - z₀) • R_w y) := by
    intro y
    have h1 : (↑u : H →L[ℂ] H) (R_w y) = R₀ y := by
      simp only [hR_w_def, ContinuousLinearMap.comp_apply]; exact hu_inv (R₀ y)
    rw [hu_eq] at h1
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply,
      hS_def, ContinuousLinearMap.smul_apply] at h1
    rw [map_add, map_smul]
    exact sub_eq_iff_eq_add.mp h1
  have hinj₀ := hz₀.1.1
  have hsurj : ∀ y : H, ∃ x₀ : A.domain,
      A.shiftByScalar w x₀ = y ∧ R_w y = (↑x₀ : H) := by
    intro y
    obtain ⟨x₀, hx₀_shift, hR₀_eq⟩ := R₀_spec (y + (w - z₀) • R_w y)
    have hRx₀ : R_w y = (↑x₀ : H) := (hR_w_fp y).trans hR₀_eq
    refine ⟨x₀, ?_, hRx₀⟩
    simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hx₀_shift ⊢
    rw [hRx₀] at hx₀_shift
    have h := sub_eq_iff_eq_add.mp hx₀_shift
    rw [h, sub_smul]; abel
  constructor
  · constructor
    ·
      intro a b hab
      have hsub : A.shiftByScalar w (a - b) = 0 := by rw [map_sub, hab, sub_self]
      have hrel : A.shiftByScalar z₀ (a - b) = (w - z₀) • (↑(a - b) : H) := by
        simp only [UnboundedOperator.shiftByScalar, LinearMap.coe_mk, AddHom.coe_mk] at hsub ⊢
        have : A.toFun (a - b) = w • (↑(a - b) : H) := sub_eq_zero.mp hsub
        rw [this, sub_smul]
      obtain ⟨xab, hxab_shift, hxab_R⟩ := R₀_spec (A.shiftByScalar z₀ (a - b))
      change R₀ (A.shiftByScalar z₀ (a - b)) = ↑xab at hxab_R
      have hxab_eq : xab = a - b := hinj₀ (by rw [hxab_shift])
      have hfp : (↑(a - b) : H) = S (↑(a - b) : H) := by
        have h1 : (↑xab : H) = ↑(a - b) := congr_arg Subtype.val hxab_eq
        have h2 : R₀ ((w - z₀) • (↑(a - b) : H)) = ↑(a - b) := by
          rw [← hrel, hxab_R, h1]
        rw [hS_def, ContinuousLinearMap.smul_apply, ← map_smul R₀ (w - z₀), h2]
      have hzero : (↑u : H →L[ℂ] H) (↑(a - b) : H) = 0 := by
        rw [hu_eq]; simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
        exact sub_eq_zero.mpr hfp
      have hcoe : (↑(a - b) : H) = 0 := by rw [← hu_inv' (↑(a - b) : H), hzero, map_zero]
      rw [Submodule.coe_sub] at hcoe
      exact Subtype.ext (sub_eq_zero.mp hcoe)
    · intro y; exact ⟨(hsurj y).choose, (hsurj y).choose_spec.1⟩
  · exact ⟨R_w, fun y => ⟨(hsurj y).choose, (hsurj y).choose_spec⟩⟩

theorem dissipative_resolvent_doubling
    (A : UnboundedOperator H)
    (hdiss : ∀ (x : A.domain), ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0)
    (s : ℝ) (hs : 0 < s) (hs_res : (↑s : ℂ) ∈ A.resolventSet)
    (s' : ℝ) (hs' : 0 < s') (hs'_lt : s' < 2 * s) :
    (↑s' : ℂ) ∈ A.resolventSet := by
  apply resolventSet_mem_of_dist_lt A (↑s : ℂ) hs_res (↑s' : ℂ)
  have hdist : ‖(↑s' : ℂ) - (↑s : ℂ)‖ = |s' - s| := by
    rw [← Complex.ofReal_sub]; exact Complex.norm_real (s' - s)
  rw [hdist]
  have habs_lt : |s' - s| < s := by
    rw [abs_lt]; constructor <;> linarith
  have hnorm := dissipative_resolvent_norm_le A hdiss s hs hs_res
  calc |s' - s| * ‖A.resolvent (↑s) hs_res‖
      ≤ |s' - s| * s⁻¹ := by
        apply mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
    _ < s * s⁻¹ := by
        apply mul_lt_mul_of_pos_right habs_lt (inv_pos.mpr hs)
    _ = 1 := mul_inv_cancel₀ (ne_of_gt hs)

theorem contraction_semigroup_generator_dissipative
    (S : C0Semigroup H) (hcontr : S.IsContraction) :
    ∀ (x : S.generator.domain),
      ((@inner ℂ H _ (S.generator.toFun x) (↑x : H)) : ℂ).re ≤ 0 := by
  intro x
  set v := (↑x : H) with hv_def
  set Av := S.generator.toFun x with hAv_def
  have hlim := x.property.choose_spec
  have hre_cont : Continuous (fun y : H => ((@inner ℂ H _ y v) : ℂ).re) :=
    Complex.continuous_re.comp (continuous_id.inner continuous_const)
  have hre_lim : Tendsto
      (fun t : ℝ => ((@inner ℂ H _
        (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ v - v) else 0) v) : ℂ).re)
      (nhdsWithin (0 : ℝ) (Ioi 0))
      (nhds ((@inner ℂ H _ Av v) : ℂ).re) :=
    (hre_cont.continuousAt.tendsto.comp hlim)
  have hle_evt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
      ((@inner ℂ H _
        (if h : 0 ≤ t then (t⁻¹ : ℝ) • (S.T ⟨t, h⟩ v - v) else 0)
        v) : ℂ).re ≤ 0 := by
    apply eventually_nhdsWithin_of_forall
    intro t ht
    have ht_pos : 0 < t := mem_Ioi.mp ht
    simp only [dif_pos (le_of_lt ht_pos)]
    rw [show (t⁻¹ : ℝ) • (S.T ⟨t, le_of_lt ht_pos⟩ v - v)
        = (↑(t⁻¹ : ℝ) : ℂ) • (S.T ⟨t, le_of_lt ht_pos⟩ v - v) from
        (Complex.coe_smul t⁻¹ _).symm]
    rw [inner_smul_left, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [inner_sub_left, Complex.sub_re]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    apply mul_nonpos_of_nonneg_of_nonpos (le_of_lt (inv_pos.mpr ht_pos))
    have hcontr_t := hcontr ⟨t, le_of_lt ht_pos⟩
    have hTv_bound : ‖S.T ⟨t, le_of_lt ht_pos⟩ v‖ ≤ ‖v‖ :=
      calc ‖S.T ⟨t, le_of_lt ht_pos⟩ v‖
          ≤ ‖S.T ⟨t, le_of_lt ht_pos⟩‖ * ‖v‖ := (S.T ⟨t, le_of_lt ht_pos⟩).le_opNorm v
        _ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hcontr_t (norm_nonneg _)
        _ = ‖v‖ := one_mul _
    have hcs : ((@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ v) v) : ℂ).re ≤ ‖v‖ ^ 2 :=
      calc ((@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ v) v) : ℂ).re
          ≤ ‖(@inner ℂ H _ (S.T ⟨t, le_of_lt ht_pos⟩ v) v : ℂ)‖ := Complex.re_le_norm _
        _ ≤ ‖S.T ⟨t, le_of_lt ht_pos⟩ v‖ * ‖v‖ := norm_inner_le_norm _ _
        _ ≤ ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right hTv_bound (norm_nonneg _)
        _ = ‖v‖ ^ 2 := by ring
    apply sub_nonpos.mpr
    calc (⟪(S.T ⟨t, le_of_lt ht_pos⟩) v, v⟫_ℂ).re
        ≤ ‖v‖ ^ 2 := hcs
      _ = ((↑‖v‖ : ℂ) ^ 2).re := by
          rw [show ((↑‖v‖ : ℂ) ^ 2 : ℂ) = ((↑(‖v‖ ^ 2) : ℂ) : ℂ) from by
            push_cast; ring]
          exact (Complex.ofReal_re _).symm
  exact le_of_tendsto hre_lim hle_evt

theorem dissipative_of_graph_eq
    (A B : UnboundedOperator H)
    (hgraph : (A.graph : Set (H × H)) = (B.graph : Set (H × H)))
    (hdiss_A : ∀ (x : A.domain),
      ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0) :
    ∀ (x : B.domain),
      ((@inner ℂ H _ (B.toFun x) (↑x : H)) : ℂ).re ≤ 0 := by
  intro x
  have hx_in_graph : ((↑x : H), B.toFun x) ∈ (B.graph : Set (H × H)) :=
    ⟨x, rfl⟩
  rw [← hgraph] at hx_in_graph
  obtain ⟨x', hx'⟩ := hx_in_graph
  have hval_eq : (↑x' : H) = (↑x : H) := congr_arg Prod.fst hx'
  have hfun_eq : A.toFun x' = B.toFun x := congr_arg Prod.snd hx'
  rw [← hfun_eq, ← hval_eq]
  exact hdiss_A x'

theorem hille_yosida :
    ∀ (A : UnboundedOperator H),
    (∃ (S : C0Semigroup H), S.IsContraction ∧
      (S.generator.graph : Set (H × H)) = (A.graph : Set (H × H))) ↔
    (A.IsClosed ∧
     ∀ (r : ℝ), 0 < r → ∃ (hr_res : (r : ℂ) ∈ A.resolventSet),
       ‖A.resolvent (↑r : ℂ) hr_res‖ ≤ r⁻¹) := by
  intro A
  constructor
  ·
    intro ⟨S, hcontr, hgraph⟩
    have hfwd := hille_yosida_forward A S hcontr hgraph
    refine ⟨hfwd.1, fun r hr => ?_⟩
    have hr_res := hfwd.2 r hr
    refine ⟨hr_res, ?_⟩
    have hdiss_gen := contraction_semigroup_generator_dissipative S hcontr
    have hdiss_A := dissipative_of_graph_eq S.generator A hgraph hdiss_gen
    exact dissipative_resolvent_norm_le A hdiss_A r hr hr_res
  ·
    intro ⟨hclosed, hbundle⟩
    exact hille_yosida_reverse A hclosed
      (fun r hr => (hbundle r hr).choose)
      (fun r hr => (hbundle r hr).choose_spec)

theorem lumer_phillips :
    ∀ (A : UnboundedOperator H),
    (∃ (S : C0Semigroup H), S.IsContraction ∧
      (S.generator.graph : Set (H × H)) = (A.graph : Set (H × H))) ↔
    (A.IsClosed ∧
     (∀ (x : A.domain), ((@inner ℂ H _ (A.toFun x) (↑x : H)) : ℂ).re ≤ 0) ∧
     ∃ (r : ℝ), 0 < r ∧ Function.Surjective (A.shiftByScalar (↑r : ℂ))) := by
  intro A
  constructor
  ·
    intro ⟨S, hcontr, hgraph⟩
    have hhy := (hille_yosida A).mp ⟨S, hcontr, hgraph⟩
    have hdiss_gen := contraction_semigroup_generator_dissipative S hcontr
    have hdiss_A := dissipative_of_graph_eq S.generator A hgraph hdiss_gen
    refine ⟨hhy.1, hdiss_A, ?_⟩
    ·
      obtain ⟨_, hres⟩ := hhy
      refine ⟨1, one_pos, ?_⟩
      have h1_res := (hres 1 one_pos).choose
      exact h1_res.1.2
  ·
    intro ⟨hclosed, hdiss, r₀, hr₀, hsurj₀⟩
    apply (hille_yosida A).mpr
    refine ⟨hclosed, fun r hr => ?_⟩
    have hr₀_res : (↑r₀ : ℂ) ∈ A.resolventSet :=
      dissipative_surjective_resolvent A hclosed hdiss r₀ hr₀ hsurj₀
    have hseq : ∀ (n : ℕ), (↑(r₀ * (3/2 : ℝ)^n) : ℂ) ∈ A.resolventSet := by
      intro n
      induction n with
      | zero => simp; exact hr₀_res
      | succ n ih =>
        set s_n := r₀ * (3/2 : ℝ)^n with hs_n_def
        set s_next := r₀ * (3/2 : ℝ)^(n+1) with hs_next_def
        have hs_n_pos : 0 < s_n := mul_pos hr₀ (pow_pos (by norm_num : (0:ℝ) < 3/2) n)
        have hs_next_pos : 0 < s_next := mul_pos hr₀ (pow_pos (by norm_num : (0:ℝ) < 3/2) (n+1))
        have hs_next_eq : s_next = s_n * (3/2) := by
          simp only [hs_next_def, hs_n_def, pow_succ]; ring
        have hs_next_lt : s_next < 2 * s_n := by
          rw [hs_next_eq]; nlinarith
        exact dissipative_resolvent_doubling A hdiss s_n hs_n_pos ih s_next hs_next_pos hs_next_lt
    have harch : ∃ (n : ℕ), r < 2 * (r₀ * (3/2 : ℝ)^n) := by
      obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / (2 * r₀)) (show (1 : ℝ) < 3/2 from by norm_num)
      refine ⟨n, ?_⟩
      rw [div_lt_iff₀ (by linarith : (0:ℝ) < 2 * r₀)] at hn
      nlinarith
    obtain ⟨n, hn⟩ := harch
    set s_n := r₀ * (3/2 : ℝ)^n with hs_n_def
    have hs_n_pos : 0 < s_n := mul_pos hr₀ (pow_pos (by norm_num : (0:ℝ) < 3/2) n)
    have hr_res := dissipative_resolvent_doubling A hdiss s_n hs_n_pos (hseq n) r hr hn
    exact ⟨hr_res, dissipative_resolvent_norm_le A hdiss r hr hr_res⟩

end PhysProof

namespace PhysProof
assert_no_sorry contraction_semigroup_generator_dissipative
assert_no_sorry dissipative_of_graph_eq
assert_no_sorry hille_yosida
assert_no_sorry lumer_phillips
assert_no_sorry hille_yosida_forward
assert_no_sorry yosidaApprox_on_domain
assert_no_sorry yosida_exp_contraction
assert_no_sorry yosida_exp_cauchy
assert_no_sorry yosida_exp_diff_bound_on_domain
assert_no_sorry yosida_approx_converges_on_domain
assert_no_sorry yosida_approx_identity
assert_no_sorry exp_diff_bound_of_contraction_commute
assert_no_sorry hille_yosida_reverse
end PhysProof
