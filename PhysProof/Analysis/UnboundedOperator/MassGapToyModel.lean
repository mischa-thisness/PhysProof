import PhysProof.Analysis.UnboundedOperator.UnboundedMultiplicationSpectrum
import PhysProof.Analysis.UnboundedOperator.PositionOperatorSpectrum
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.L2Space

/-! Mass-gap toy model (MassGapToyModel) — A multiplication operator on L²(ℝ) with an exact spectral gap: for the symbol g(x) = 0 on x ≤ 0 and x + Δ on x > 0, proves σ = {0} ∪. -/

open MeasureTheory Complex Set Metric
open scoped ENNReal InnerProductSpace ComplexConjugate

namespace PhysProof

namespace UnboundedOperator

noncomputable def gapSymbolReal (Δ : ℝ) : ℝ → ℝ := fun x => if x ≤ 0 then 0 else x + Δ

noncomputable def gapSymbol (Δ : ℝ) : ℝ → ℂ := fun x => ((gapSymbolReal Δ x : ℝ) : ℂ)

def gapSet (Δ : ℝ) : Set ℂ := {(0 : ℂ)} ∪ {z : ℂ | z.im = 0 ∧ Δ ≤ z.re}

theorem gapSymbolReal_measurable (Δ : ℝ) : Measurable (gapSymbolReal Δ) := by
  unfold gapSymbolReal
  exact Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (measurable_id.add_const Δ)

theorem gapSymbol_measurable (Δ : ℝ) : Measurable (gapSymbol Δ) :=
  Complex.measurable_ofReal.comp (gapSymbolReal_measurable Δ)

theorem gapSymbol_mem (Δ : ℝ) (x : ℝ) : gapSymbol Δ x ∈ gapSet Δ := by
  unfold gapSet
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq]
  by_cases hx : x ≤ 0
  · left; simp [gapSymbol, gapSymbolReal, if_pos hx]
  · right
    simp only [gapSymbol, gapSymbolReal, if_neg hx, Complex.ofReal_im, Complex.ofReal_re, true_and]
    linarith [not_le.mp hx]

theorem isClosed_gapSet (Δ : ℝ) : _root_.IsClosed (gapSet Δ) := by
  refine _root_.IsClosed.union isClosed_singleton ?_
  rw [Set.setOf_and]
  exact _root_.IsClosed.inter (isClosed_eq Complex.continuous_im continuous_const)
    (isClosed_le continuous_const Complex.continuous_re)

theorem essRange_gapSymbol (Δ : ℝ) (_hΔ : 0 < Δ) :
    essRange (gapSymbol Δ) (volume : Measure ℝ) = gapSet Δ := by
  ext z
  constructor
  ·
    intro hz
    by_contra hznot
    have hne : (gapSet Δ).Nonempty := ⟨0, Or.inl rfl⟩
    have hd : 0 < Metric.infDist z (gapSet Δ) :=
      (Metric.infDist_pos_iff_notMem_closure hne).mp
        (by rw [(isClosed_gapSet Δ).closure_eq]; exact hznot)
    have hempty : {x : ℝ | dist (gapSymbol Δ x) z < Metric.infDist z (gapSet Δ)} = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [dist_comm]
      exact Metric.infDist_le_dist_of_mem (gapSymbol_mem Δ x)
    exact hz _ hd (by rw [hempty, measure_empty])
  ·
    intro hz ε hε
    simp only [gapSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hz
    rcases hz with hz0 | ⟨hzim, hzre⟩
    ·
      subst hz0
      apply ne_of_gt
      calc (0 : ℝ≥0∞) < volume (Set.Ioo (-1 : ℝ) 0) := by
            rw [Real.volume_Ioo]; simp
        _ ≤ volume {x : ℝ | dist (gapSymbol Δ x) 0 < ε} := by
            apply measure_mono
            intro x hx
            simp only [Set.mem_Ioo] at hx
            simp only [Set.mem_setOf_eq]
            have hx0 : x ≤ 0 := le_of_lt hx.2
            have hval : gapSymbol Δ x = 0 := by
              simp [gapSymbol, gapSymbolReal, if_pos hx0]
            rw [hval]; simpa using hε
    ·
      apply ne_of_gt
      calc (0 : ℝ≥0∞) < volume (Set.Ioo (z.re - Δ) (z.re - Δ + ε)) := by
            rw [Real.volume_Ioo]; simp [hε]
        _ ≤ volume {x : ℝ | dist (gapSymbol Δ x) z < ε} := by
            apply measure_mono
            intro x hx
            simp only [Set.mem_Ioo] at hx
            simp only [Set.mem_setOf_eq]
            have hx0 : (0 : ℝ) < x := lt_of_le_of_lt (by linarith) hx.1
            have hxnotle : ¬ x ≤ 0 := not_le.mpr hx0
            have hval : gapSymbol Δ x = Complex.ofReal (x + Δ) := by
              simp [gapSymbol, gapSymbolReal, if_neg hxnotle]
            have hsub : (Complex.ofReal (x + Δ)) - z = Complex.ofReal (x + Δ - z.re) := by
              apply Complex.ext <;> simp [hzim]
            rw [hval, Complex.dist_eq, hsub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
            constructor <;> linarith [hx.1, hx.2]

noncomputable def gappedOperator (Δ : ℝ) : UnboundedOperator (Lp ℂ 2 (volume : Measure ℝ)) :=
  unbdMulUO (μ := (volume : Measure ℝ)) (gapSymbol_measurable Δ)

theorem gappedOperator_spectrum (Δ : ℝ) (hΔ : 0 < Δ) :
    (gappedOperator Δ).spectrum = gapSet Δ := by
  rw [gappedOperator, unbdMulUO_spectrum, essRange_gapSymbol Δ hΔ]

theorem gappedOperator_has_gap (Δ : ℝ) (hΔ : 0 < Δ) :
    (0 : ℂ) ∈ (gappedOperator Δ).spectrum ∧
      ∀ z : ℂ, z.im = 0 → 0 < z.re → z.re < Δ → z ∉ (gappedOperator Δ).spectrum := by
  rw [gappedOperator_spectrum Δ hΔ]
  refine ⟨Or.inl rfl, ?_⟩
  intro z _ hzpos hzlt hmem
  rcases hmem with h0 | ⟨_, hre⟩
  · rw [Set.mem_singleton_iff] at h0; subst h0; simp at hzpos
  · linarith

theorem gappedOperator_zero_mem_pointSpectrum (Δ : ℝ) :
    (0 : ℂ) ∈ (gappedOperator Δ).pointSpectrum := by
  change (0 : ℂ) ∈ (unbdMulUO (μ := (volume : Measure ℝ)) (gapSymbol_measurable Δ)).pointSpectrum
  set S : Set ℝ := Set.Ioo (-1 : ℝ) 0 with hSdef
  have hSmeas : MeasurableSet S := measurableSet_Ioo
  have hSlt : volume S ≠ ∞ := by rw [hSdef, Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  set xLp : Lp ℂ 2 volume := indicatorConstLp 2 hSmeas hSlt (1 : ℂ) with hxdef
  have hxcoe : (xLp : ℝ → ℂ) =ᵐ[volume] S.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hφx : (fun a => gapSymbol Δ a * (xLp : ℝ → ℂ) a) =ᵐ[volume] (0 : ℝ → ℂ) := by
    filter_upwards [hxcoe] with a ha
    rw [ha]
    by_cases haS : a ∈ S
    · rw [Set.indicator_of_mem haS]
      have ha0 : a ≤ 0 := le_of_lt haS.2
      simp [gapSymbol, gapSymbolReal, if_pos ha0]
    · rw [Set.indicator_of_notMem haS]; simp
  have hmem : xLp ∈ unbdMulDomain (gapSymbol Δ) := by
    rw [mem_unbdMulDomain]; exact (memLp_congr_ae hφx).mpr MemLp.zero
  have hμSpos : (0 : ℝ) < (volume S).toReal := by
    rw [hSdef, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  have hxne : xLp ≠ 0 := by
    have hnpos : 0 < ‖xLp‖ := by
      rw [hxdef, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
      exact Real.rpow_pos_of_pos hμSpos _
    exact fun h => by rw [h, norm_zero] at hnpos; exact lt_irrefl 0 hnpos
  refine ⟨⟨xLp, hmem⟩, fun h => hxne (Subtype.ext_iff.mp h), ?_⟩
  apply Lp.ext
  filter_upwards [unbdMulUO_shiftByScalar_coeFn (gapSymbol_measurable Δ) 0 ⟨xLp, hmem⟩, hφx,
    Lp.coeFn_zero ℂ 2 volume] with a hsa hφa h0a
  rw [hsa, sub_zero, h0a]
  simpa using hφa

theorem gappedOperator_pointSpectrum_subset_zero (Δ : ℝ) :
    (gappedOperator Δ).pointSpectrum ⊆ {(0 : ℂ)} := by
  intro z hz
  have hmem := unbdMulUO_pointSpectrum_subset (gapSymbol_measurable Δ) hz
  simp only [Set.mem_setOf_eq] at hmem
  rw [Set.mem_singleton_iff]
  by_contra hz0
  apply hmem
  by_cases hzim : z.im = 0
  · have hsub : {x : ℝ | gapSymbol Δ x = z} ⊆ {z.re - Δ} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      have hxre : gapSymbolReal Δ x = z.re := by
        have := congrArg Complex.re hx
        simpa [gapSymbol, Complex.ofReal_re] using this
      rw [Set.mem_singleton_iff]
      by_cases hx0 : x ≤ 0
      · rw [gapSymbolReal, if_pos hx0] at hxre
        exact absurd (show z = 0 by apply Complex.ext <;> simp [hzim, ← hxre]) hz0
      · rw [gapSymbolReal, if_neg hx0] at hxre; linarith
    exact measure_mono_null hsub Real.volume_singleton
  · have hempty : {x : ℝ | gapSymbol Δ x = z} = (∅ : Set ℝ) := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h; apply hzim
      have := congrArg Complex.im h
      simpa [gapSymbol, Complex.ofReal_im] using this.symm
    rw [hempty, measure_empty]

theorem gappedOperator_pointSpectrum (Δ : ℝ) :
    (gappedOperator Δ).pointSpectrum = {(0 : ℂ)} :=
  Set.Subset.antisymm (gappedOperator_pointSpectrum_subset_zero Δ)
    (Set.singleton_subset_iff.mpr (gappedOperator_zero_mem_pointSpectrum Δ))

theorem gappedOperator_continuousSpectrum_subset (Δ : ℝ) (hΔ : 0 < Δ) :
    (gappedOperator Δ).continuousSpectrum ⊆ {z : ℂ | z.im = 0 ∧ Δ ≤ z.re} := by
  intro z hz
  obtain ⟨hnotpoint, _, hnotsurj⟩ := hz
  have hspec : z ∈ (gappedOperator Δ).spectrum := fun hres => hnotsurj hres.1.2
  rw [gappedOperator_spectrum Δ hΔ] at hspec
  simp only [gapSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq] at hspec
  rcases hspec with h0 | h1
  · subst h0; exact absurd (gappedOperator_zero_mem_pointSpectrum Δ) hnotpoint
  · exact h1

theorem gappedOperator_isClosed (Δ : ℝ) : (gappedOperator Δ).IsClosed :=
  unbdMulUO_isClosed (gapSymbol_measurable Δ)
    (Filter.Eventually.of_forall (fun x => by simp [gapSymbol]))

private lemma norm_gapSymbol_le_on_Icc (Δ : ℝ) (hΔ : 0 < Δ) (n : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (-(n : ℝ)) n) : ‖gapSymbol Δ x‖ ≤ (n : ℝ) + Δ := by
  simp only [gapSymbol, gapSymbolReal, Complex.norm_real, Real.norm_eq_abs]
  by_cases hx0 : x ≤ 0
  · rw [if_pos hx0]; simp only [abs_zero]; positivity
  · rw [if_neg hx0]
    have hxpos : 0 < x := not_le.mp hx0
    rw [abs_of_pos (by linarith)]
    have hxn : x ≤ (n : ℝ) := hx.2
    linarith

private lemma gappedOperator_range_orthogonal_eq_zero (Δ : ℝ) (hΔ : 0 < Δ) (z : ℂ) (hzim : z.im = 0)
    (hzne : z ≠ 0) (y : Lp ℂ 2 (volume : Measure ℝ))
    (hy : ∀ v : (gappedOperator Δ).domain,
      ⟪(gappedOperator Δ).shiftByScalar z v, y⟫_ℂ = (0 : ℂ)) :
    y = 0 := by
  set h : ℝ → ℂ := fun x => (starRingEnd ℂ) (gapSymbol Δ x - z) * (y : ℝ → ℂ) x with hhdef
  have hconj_meas : Measurable (fun x => (starRingEnd ℂ) (gapSymbol Δ x - z)) :=
    RCLike.continuous_conj.measurable.comp ((gapSymbol_measurable Δ).sub measurable_const)
  have hh_meas : AEMeasurable h (volume : Measure ℝ) :=
    (hconj_meas.aemeasurable).mul (Lp.aestronglyMeasurable y).aemeasurable
  have hwindow : ∀ n : ℕ,
      (Set.Icc (-(n : ℝ)) n).indicator h =ᵐ[(volume : Measure ℝ)] 0 := by
    intro n
    set W : Set ℝ := Set.Icc (-(n : ℝ)) n with hWdef
    have hWmeas : MeasurableSet W := measurableSet_Icc
    have hWfin : (volume : Measure ℝ) W ≠ ∞ := by
      rw [hWdef, Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hyOnW : IntegrableOn (y : ℝ → ℂ) W (volume : Measure ℝ) :=
      integrableOn_Lp_of_measure_ne_top y (by norm_num) hWfin
    have hbddOnW : ∀ᵐ x ∂(volume.restrict W),
        ‖(starRingEnd ℂ) (gapSymbol Δ x - z)‖ ≤ (n : ℝ) + Δ + ‖z‖ := by
      rw [ae_restrict_iff' hWmeas]
      filter_upwards with x hxW
      rw [RCLike.norm_conj]
      calc ‖gapSymbol Δ x - z‖ ≤ ‖gapSymbol Δ x‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ ((n : ℝ) + Δ) + ‖z‖ := by linarith [norm_gapSymbol_le_on_Icc Δ hΔ n hxW]
    have hhIntW : IntegrableOn h W (volume : Measure ℝ) := by
      rw [hhdef, IntegrableOn]
      exact hyOnW.bdd_mul (hconj_meas.aestronglyMeasurable.restrict) hbddOnW
    have hhInt : Integrable ((Set.Icc (-(n : ℝ)) n).indicator h) (volume : Measure ℝ) :=
      hhIntW.integrable_indicator hWmeas
    have hzero : ∀ s : Set ℝ, MeasurableSet s → (volume : Measure ℝ) s < ∞ →
        ∫ x in s, (Set.Icc (-(n : ℝ)) n).indicator h x ∂(volume : Measure ℝ) = 0 := by
      intro s hs _
      rw [setIntegral_indicator hWmeas]
      set S : Set ℝ := s ∩ W with hSdef
      have hSmeas : MeasurableSet S := hs.inter hWmeas
      have hSfin : (volume : Measure ℝ) S ≠ ∞ :=
        ne_top_of_le_ne_top hWfin (measure_mono Set.inter_subset_right)
      set xS : Lp ℂ 2 (volume : Measure ℝ) := indicatorConstLp 2 hSmeas hSfin (1 : ℂ) with hxSdef
      have hxScoe : (xS : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)] S.indicator (fun _ => (1 : ℂ)) :=
        indicatorConstLp_coeFn
      have hxSdom : xS ∈ unbdMulDomain (gapSymbol Δ) := by
        refine mem_unbdMulDomain_of_ae_le_mul (C := (n : ℝ) + Δ) (gapSymbol_measurable Δ) xS ?_
        filter_upwards [hxScoe] with x hx
        rw [hx]
        by_cases hxS : x ∈ S
        · rw [Set.indicator_of_mem hxS, norm_mul, norm_one, mul_one, mul_one]
          exact norm_gapSymbol_le_on_Icc Δ hΔ n (Set.inter_subset_right hxS)
        · rw [Set.indicator_of_notMem hxS]; simp
      have hinner :
          ⟪(unbdMulUO (μ := (volume : Measure ℝ)) (gapSymbol_measurable Δ)).shiftByScalar z
              ⟨xS, hxSdom⟩, y⟫_ℂ = ∫ a, S.indicator h a ∂(volume : Measure ℝ) := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [unbdMulUO_shiftByScalar_coeFn (gapSymbol_measurable Δ) z ⟨xS, hxSdom⟩,
          hxScoe] with a hsa hxa
        rw [hsa, RCLike.inner_apply']
        by_cases haS : a ∈ S
        · rw [Set.indicator_of_mem haS]
          rw [show (xS : ℝ → ℂ) a = (1 : ℂ) by rw [hxa, Set.indicator_of_mem haS]]
          rw [hhdef]; simp [map_sub]
        · rw [Set.indicator_of_notMem haS]
          rw [show (xS : ℝ → ℂ) a = (0 : ℂ) by rw [hxa, Set.indicator_of_notMem haS]]
          simp
      rw [integral_indicator hSmeas] at hinner
      rw [← hinner]
      exact hy ⟨xS, hxSdom⟩
    exact Integrable.ae_eq_zero_of_forall_setIntegral_eq_zero hhInt hzero
  have hcover : ⋃ n : ℕ, Set.Icc (-(n : ℝ)) (n : ℝ) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_Icc, Set.mem_univ, iff_true]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, ⟨by linarith [neg_abs_le x], by linarith [le_abs_self x]⟩⟩
  have hae : h =ᵐ[(volume : Measure ℝ)] 0 := by
    have hrestrict : ∀ n : ℕ, h =ᵐ[volume.restrict (Set.Icc (-(n : ℝ)) n)] 0 := by
      intro n
      have h1 : (Set.Icc (-(n : ℝ)) n).indicator h
          =ᵐ[volume.restrict (Set.Icc (-(n : ℝ)) n)] h :=
        indicator_ae_eq_restrict measurableSet_Icc.nullMeasurableSet
      have h2 : (Set.Icc (-(n : ℝ)) n).indicator h
          =ᵐ[volume.restrict (Set.Icc (-(n : ℝ)) n)] 0 :=
        ae_restrict_of_ae (hwindow n)
      exact h1.symm.trans h2
    have := (ae_eq_restrict_iUnion_iff (fun n : ℕ => Set.Icc (-(n : ℝ)) (n : ℝ)) h 0).mpr hrestrict
    rwa [hcover, Measure.restrict_univ] at this
  rw [Lp.eq_zero_iff_ae_eq_zero]
  have hnull : (volume : Measure ℝ) {x : ℝ | gapSymbol Δ x = z} = 0 := by
    have hsub : {x : ℝ | gapSymbol Δ x = z} ⊆ {z.re - Δ} := by
      intro x hx
      simp only [Set.mem_setOf_eq] at hx
      have hxre : gapSymbolReal Δ x = z.re := by
        have := congrArg Complex.re hx
        simpa [gapSymbol, Complex.ofReal_re] using this
      rw [Set.mem_singleton_iff]
      by_cases hx0 : x ≤ 0
      ·
        rw [gapSymbolReal, if_pos hx0] at hxre
        exact absurd (show z = 0 by apply Complex.ext <;> simp [hzim, ← hxre]) hzne
      · rw [gapSymbolReal, if_neg hx0] at hxre; linarith
    exact measure_mono_null hsub Real.volume_singleton
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ),
    (measure_eq_zero_iff_ae_notMem.mp hnull)] with x hx _hx0 hxnotlevel
  rw [hhdef] at hx
  have hxz : (starRingEnd ℂ) (gapSymbol Δ x - z) * (y : ℝ → ℂ) x = 0 := hx
  rw [Pi.zero_apply]
  by_contra hyne
  apply hxnotlevel
  show gapSymbol Δ x = z
  have hconj0 : (starRingEnd ℂ) (gapSymbol Δ x - z) = 0 := by
    rcases mul_eq_zero.mp hxz with hc | hc
    · exact hc
    · exact absurd hc hyne
  have hsub0 : gapSymbol Δ x - z = 0 := by
    have := congrArg (starRingEnd ℂ) hconj0
    simpa using this
  exact sub_eq_zero.mp hsub0

theorem gappedOperator_continuousSpectrum (Δ : ℝ) (hΔ : 0 < Δ) :
    (gappedOperator Δ).continuousSpectrum = {z : ℂ | z.im = 0 ∧ Δ ≤ z.re} := by
  refine Set.Subset.antisymm (gappedOperator_continuousSpectrum_subset Δ hΔ) ?_
  rintro z ⟨hzim, hzre⟩
  have hzne : z ≠ 0 := by
    intro h; rw [h] at hzre; simp at hzre; linarith
  refine ⟨?_, ?_, ?_⟩
  ·
    rw [gappedOperator_pointSpectrum]
    simp only [Set.mem_singleton_iff]
    exact hzne
  ·
    rw [dense_iff_closure_eq]
    set K := LinearMap.range ((gappedOperator Δ).shiftByScalar z)
    have hK_orth : Kᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro yv hyv
      refine gappedOperator_range_orthogonal_eq_zero Δ hΔ z hzim hzne yv (fun v => ?_)
      exact (K.mem_orthogonal yv).mp hyv _ (LinearMap.mem_range.mpr ⟨v, rfl⟩)
    have hcl_orth : K.topologicalClosureᗮ = ⊥ := by
      rw [Submodule.orthogonal_closure]; exact hK_orth
    haveI : CompleteSpace K.topologicalClosure := isClosed_closure.completeSpace_coe
    have hcl_top : K.topologicalClosure = ⊤ := Submodule.orthogonal_eq_bot_iff.mp hcl_orth
    have h := SetLike.ext'_iff.mp hcl_top
    simp only [Submodule.topologicalClosure_coe, Submodule.top_coe] at h
    exact h
  ·
    intro hsurj
    have hinj : Function.Injective ((gappedOperator Δ).shiftByScalar z) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      by_contra hvne
      have : z ∈ (gappedOperator Δ).pointSpectrum := ⟨v, hvne, hv⟩
      rw [gappedOperator_pointSpectrum, Set.mem_singleton_iff] at this
      exact hzne this
    have hres : z ∈ (gappedOperator Δ).resolventSet :=
      ⟨⟨hinj, hsurj⟩,
        closed_bijective_boundedInverse (gappedOperator Δ) z (gappedOperator_isClosed Δ) hinj hsurj⟩
    have hspec : z ∈ (gappedOperator Δ).spectrum := by
      rw [gappedOperator_spectrum Δ hΔ]
      exact Or.inr ⟨hzim, hzre⟩
    exact hspec hres

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.essRange_gapSymbol
assert_no_sorry UnboundedOperator.gappedOperator_spectrum
assert_no_sorry UnboundedOperator.gappedOperator_has_gap
assert_no_sorry UnboundedOperator.gappedOperator_zero_mem_pointSpectrum
assert_no_sorry UnboundedOperator.gappedOperator_pointSpectrum
assert_no_sorry UnboundedOperator.gappedOperator_continuousSpectrum_subset
assert_no_sorry UnboundedOperator.gappedOperator_isClosed
assert_no_sorry UnboundedOperator.gappedOperator_continuousSpectrum
end PhysProof
