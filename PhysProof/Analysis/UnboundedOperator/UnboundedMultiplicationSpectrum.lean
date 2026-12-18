import PhysProof.Analysis.UnboundedOperator.UnboundedMultiplicationSelfAdjoint
import PhysProof.Analysis.UnboundedOperator.ContinuousMultiplicationOnL2
import PhysProof.Analysis.UnboundedOperator.Closure
import PhysProof.Analysis.UnboundedOperator.Spectrum
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Topology.Sequences

/-! Unbounded Multiplication Spectrum — Bridges the maximal multiplication operator into the in-house UnboundedOperator framework (unbdMulUO, via ofLinearPMap) and proves its spectrum equals the essential range. -/

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace PhysProof

namespace UnboundedOperator

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

noncomputable def unbdMulUO {φ : α → ℂ} (hφ : Measurable φ) : UnboundedOperator (Lp ℂ 2 μ) :=
  ofLinearPMap (unbdMulOp φ) (unbdMulDomain_dense hφ)

@[simp] lemma unbdMulUO_domain {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulUO (μ := μ) hφ).domain = unbdMulDomain φ := rfl

lemma unbdMulUO_shiftByScalar_coeFn {φ : α → ℂ} (hφ : Measurable φ) (z : ℂ)
    (g : (unbdMulUO (μ := μ) hφ).domain) :
    ⇑((unbdMulUO (μ := μ) hφ).shiftByScalar z g) =ᵐ[μ]
      fun x => (φ x - z) * ((g : Lp ℂ 2 μ) : α → ℂ) x := by
  have e : (unbdMulUO (μ := μ) hφ).shiftByScalar z g
      = (unbdMulOp φ) g - z • (g : Lp ℂ 2 μ) := rfl
  rw [e]
  filter_upwards [Lp.coeFn_sub ((unbdMulOp φ) g) (z • (g : Lp ℂ 2 μ)),
    Lp.coeFn_smul z (g : Lp ℂ 2 μ), unbdMulOp_coeFn g] with x h1 h2 h3
  simp only [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul, h3]
  ring

lemma exists_measurableSet_subset_pos_lt_top [SigmaFinite μ] {A : Set α}
    (hA : MeasurableSet A) (hpos : μ A ≠ 0) :
    ∃ S, MeasurableSet S ∧ S ⊆ A ∧ 0 < μ S ∧ μ S < ∞ := by
  have hne : ∃ n, μ (A ∩ spanningSets μ n) ≠ 0 := by
    by_contra h
    apply hpos
    have hcov : A = ⋃ n, A ∩ spanningSets μ n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    rw [hcov]
    refine measure_iUnion_null (fun n => ?_)
    by_contra hn2
    exact h ⟨n, hn2⟩
  obtain ⟨n, hn⟩ := hne
  refine ⟨A ∩ spanningSets μ n, hA.inter (measurableSet_spanningSets μ n),
    Set.inter_subset_left, pos_iff_ne_zero.mpr hn, ?_⟩
  exact lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top μ n)

theorem unbdMulUO_spectrum_subset {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulUO (μ := μ) hφ).spectrum ⊆ essRange φ μ := by
  intro z hz
  by_contra hznot
  apply hz
  obtain ⟨δ, hδ0, hδle⟩ := exists_ae_le_of_notMem_essRange hznot
  have hne : ∀ᵐ x ∂μ, φ x - z ≠ 0 := by
    filter_upwards [hδle] with x hx h
    rw [h, norm_zero] at hx; linarith
  have hρmeas : Measurable (fun x => (φ x - z)⁻¹) := (hφ.sub measurable_const).inv
  have hρbound : ∀ᵐ x ∂μ, ‖(φ x - z)⁻¹‖ ≤ δ⁻¹ := by
    filter_upwards [hδle] with x hx
    rw [norm_inv, ← one_div, ← one_div]
    exact one_div_le_one_div_of_le hδ0 hx
  have hρ0 : (0 : ℝ) ≤ δ⁻¹ := by positivity
  set R₀ : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := mulL2 hρmeas hρbound hρ0 with hR₀
  have hR₀coe : ∀ y : Lp ℂ 2 μ,
      (R₀ y : α → ℂ) =ᵐ[μ] fun x => (φ x - z)⁻¹ * (y : α → ℂ) x :=
    fun y => mulL2_coeFn hρmeas hρbound hρ0 y
  have hmem : ∀ y : Lp ℂ 2 μ, R₀ y ∈ unbdMulDomain (μ := μ) φ := by
    intro y
    rw [mem_unbdMulDomain]
    have hbound : MemLp (fun x => (1 + z * (φ x - z)⁻¹) * (y : α → ℂ) x) 2 μ := by
      refine MemLp.of_le_mul (c := 1 + ‖z‖ * δ⁻¹) (Lp.memLp y)
        (((measurable_const.add (measurable_const.mul hρmeas)).aestronglyMeasurable).mul
          (Lp.aestronglyMeasurable y)) ?_
      filter_upwards [hρbound] with x hx
      rw [norm_mul]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖1 + z * (φ x - z)⁻¹‖
          ≤ ‖(1 : ℂ)‖ + ‖z * (φ x - z)⁻¹‖ := norm_add_le _ _
        _ = 1 + ‖z‖ * ‖(φ x - z)⁻¹‖ := by rw [norm_one, norm_mul]
        _ ≤ 1 + ‖z‖ * δ⁻¹ := by
            have := mul_le_mul_of_nonneg_left hx (norm_nonneg z); linarith
    refine (memLp_congr_ae ?_).mpr hbound
    filter_upwards [hR₀coe y, hne] with x hcx hnx
    rw [hcx]
    field_simp
    ring
  have hpre : ∀ y : Lp ℂ 2 μ,
      (unbdMulUO (μ := μ) hφ).shiftByScalar z ⟨R₀ y, hmem y⟩ = y := by
    intro y
    apply Lp.ext
    filter_upwards [unbdMulUO_shiftByScalar_coeFn hφ z ⟨R₀ y, hmem y⟩, hR₀coe y, hne]
      with x hsx hrx hnx
    rw [hsx]
    change (φ x - z) * (R₀ y : α → ℂ) x = (y : α → ℂ) x
    rw [hrx]
    field_simp
  refine ⟨⟨?_, fun y => ⟨⟨R₀ y, hmem y⟩, hpre y⟩⟩, R₀, fun y => ⟨⟨R₀ y, hmem y⟩, hpre y, rfl⟩⟩
  rw [injective_iff_map_eq_zero]
  intro g hg
  have hg0 : (g : Lp ℂ 2 μ) = 0 := by
    rw [Lp.eq_zero_iff_ae_eq_zero]
    have h1 := unbdMulUO_shiftByScalar_coeFn hφ z g
    rw [hg] at h1
    filter_upwards [h1, Lp.coeFn_zero ℂ 2 μ, hne] with x hx h0 hnx
    rw [h0] at hx
    rcases mul_eq_zero.mp hx.symm with h | h
    · exact absurd h hnx
    · simpa using h
  exact Subtype.ext hg0

theorem unbdMulUO_essRange_subset_spectrum [SigmaFinite μ] {φ : α → ℂ} (hφ : Measurable φ) :
    essRange φ μ ⊆ (unbdMulUO (μ := μ) hφ).spectrum := by
  intro z hz
  simp only [UnboundedOperator.spectrum, Set.mem_compl_iff]
  intro hres
  obtain ⟨hbij, R, hRspec⟩ := hres
  have hRg : ∀ g : (unbdMulUO (μ := μ) hφ).domain,
      (g : Lp ℂ 2 μ) = R ((unbdMulUO (μ := μ) hφ).shiftByScalar z g) := by
    intro g
    obtain ⟨x', hx'eq, hRx'⟩ := hRspec ((unbdMulUO (μ := μ) hφ).shiftByScalar z g)
    have hxg : x' = g := hbij.injective hx'eq
    rw [hRx', hxg]
  have hbnd : ∀ g : (unbdMulUO (μ := μ) hφ).domain,
      ‖(g : Lp ℂ 2 μ)‖ ≤ ‖R‖ * ‖(unbdMulUO (μ := μ) hφ).shiftByScalar z g‖ := by
    intro g
    calc ‖(g : Lp ℂ 2 μ)‖
        = ‖R ((unbdMulUO (μ := μ) hφ).shiftByScalar z g)‖ := by rw [← hRg g]
      _ ≤ ‖R‖ * ‖(unbdMulUO (μ := μ) hφ).shiftByScalar z g‖ := R.le_opNorm _
  set ε : ℝ := 1 / (‖R‖ + 1) with hεdef
  have hε0 : 0 < ε := by positivity
  have hRε : ‖R‖ * ε < 1 := by
    rw [hεdef, mul_one_div, div_lt_one (by positivity)]; linarith [norm_nonneg R]
  have hSne : μ {x | dist (φ x) z < ε} ≠ 0 := hz ε hε0
  have hSmeas0 : MeasurableSet {x | dist (φ x) z < ε} :=
    measurableSet_lt (hφ.dist measurable_const) measurable_const
  obtain ⟨S, hSmeas, hSsub, hSpos, hSlt⟩ :=
    exists_measurableSet_subset_pos_lt_top hSmeas0 hSne
  set ψ : Lp ℂ 2 μ := indicatorConstLp 2 hSmeas hSlt.ne (1 : ℂ) with hψdef
  have hψcoe : (ψ : α → ℂ) =ᵐ[μ] S.indicator (fun _ => (1 : ℂ)) := indicatorConstLp_coeFn
  have hμSpos : 0 < μ.real S := by
    rw [measureReal_def]; exact ENNReal.toReal_pos hSpos.ne' hSlt.ne
  have hψpos : 0 < ‖ψ‖ := by
    rw [hψdef, norm_indicatorConstLp (by norm_num) (by norm_num), norm_one, one_mul]
    exact Real.rpow_pos_of_pos hμSpos _
  have hψdom : ψ ∈ unbdMulDomain (μ := μ) φ := by
    refine mem_unbdMulDomain_of_ae_le_mul (C := ‖z‖ + ε) hφ ψ ?_
    filter_upwards [hψcoe] with x hx
    rw [hx]
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS, norm_mul, norm_one, mul_one, mul_one]
      have hxA : ‖φ x - z‖ < ε := by rw [← dist_eq_norm]; exact hSsub hxS
      calc ‖φ x‖ = ‖(φ x - z) + z‖ := by rw [sub_add_cancel]
        _ ≤ ‖φ x - z‖ + ‖z‖ := norm_add_le _ _
        _ ≤ ‖z‖ + ε := by linarith
    · rw [Set.indicator_of_notMem hxS]; simp
  have hshiftbnd : ‖(unbdMulUO (μ := μ) hφ).shiftByScalar z ⟨ψ, hψdom⟩‖ ≤ ε * ‖ψ‖ := by
    have hae : ∀ᵐ x ∂μ,
        ‖(⇑((unbdMulUO (μ := μ) hφ).shiftByScalar z ⟨ψ, hψdom⟩)) x‖ ≤ ε * ‖(ψ : α → ℂ) x‖ := by
      filter_upwards [unbdMulUO_shiftByScalar_coeFn hφ z ⟨ψ, hψdom⟩, hψcoe] with x hsx hψx
      rw [hsx, hψx]
      by_cases hxS : x ∈ S
      · rw [Set.indicator_of_mem hxS, norm_mul, norm_one, mul_one, mul_one]
        have hxA : ‖φ x - z‖ < ε := by rw [← dist_eq_norm]; exact hSsub hxS
        linarith
      · rw [Set.indicator_of_notMem hxS]; simp
    rw [Lp.norm_def, Lp.norm_def]
    refine le_trans (ENNReal.toReal_mono ?_ (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable _) hae 2)) ?_
    · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp ψ).eLpNorm_ne_top
    · rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hε0.le]
  have hcontra : ‖(ψ : Lp ℂ 2 μ)‖ < ‖(ψ : Lp ℂ 2 μ)‖ :=
    calc ‖(ψ : Lp ℂ 2 μ)‖
        ≤ ‖R‖ * ‖(unbdMulUO (μ := μ) hφ).shiftByScalar z ⟨ψ, hψdom⟩‖ := hbnd ⟨ψ, hψdom⟩
      _ ≤ ‖R‖ * (ε * ‖ψ‖) := mul_le_mul_of_nonneg_left hshiftbnd (norm_nonneg R)
      _ = ‖R‖ * ε * ‖ψ‖ := by ring
      _ < 1 * ‖ψ‖ := mul_lt_mul_of_pos_right hRε hψpos
      _ = ‖ψ‖ := one_mul _
  exact absurd hcontra (lt_irrefl _)

theorem unbdMulUO_spectrum [SigmaFinite μ] {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulUO (μ := μ) hφ).spectrum = essRange φ μ :=
  Set.Subset.antisymm (unbdMulUO_spectrum_subset hφ) (unbdMulUO_essRange_subset_spectrum hφ)

theorem unbdMulUO_isClosed {φ : α → ℂ} (hφ : Measurable φ)
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x) :
    (unbdMulUO (μ := μ) hφ).IsClosed := by
  have hcl : (unbdMulOp (μ := μ) φ).IsClosed := (unbdMulOp_isSelfAdjoint hφ hreal).isClosed
  have hd : Dense ((unbdMulOp (μ := μ) φ).domain : Set (Lp ℂ 2 μ)) :=
    unbdMulDomain_dense hφ
  change _root_.IsClosed ((ofLinearPMap (unbdMulOp φ) hd).graph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
  rw [ofLinearPMap_graph]
  exact hcl

theorem unbdMulUO_isSelfAdjoint {φ : α → ℂ} (hφ : Measurable φ)
    (hreal : ∀ᵐ x ∂μ, (starRingEnd ℂ) (φ x) = φ x) :
    (unbdMulUO (μ := μ) hφ).IsSelfAdjoint := by
  have h := ofLinearPMap_isSelfAdjoint (f := unbdMulOp (μ := μ) φ)
    (unbdMulDomain_dense hφ) (unbdMulOp_isSelfAdjoint hφ hreal)
  exact h

theorem unbdMulUO_isClosed_of_measurable {φ : α → ℂ} (hφ : Measurable φ) :
    (unbdMulUO (μ := μ) hφ).IsClosed := by
  have hd : Dense ((unbdMulOp (μ := μ) φ).domain : Set (Lp ℂ 2 μ)) :=
    unbdMulDomain_dense hφ
  change _root_.IsClosed ((ofLinearPMap (unbdMulOp φ) hd).graph : Set (Lp ℂ 2 μ × Lp ℂ 2 μ))
  rw [ofLinearPMap_graph]
  apply IsSeqClosed.isClosed
  intro p q hmem hpq
  have hfL : Filter.Tendsto (fun n => (p n).1) Filter.atTop (nhds q.1) :=
    (continuous_fst.tendsto q).comp hpq
  have hgL : Filter.Tendsto (fun n => (p n).2) Filter.atTop (nhds q.2) :=
    (continuous_snd.tendsto q).comp hpq
  have hrel : ∀ n, (⇑((p n).2) : α → ℂ) =ᵐ[μ] (fun x => φ x * ((p n).1 : α → ℂ) x) := by
    intro n
    obtain ⟨y, hy1, hy2⟩ := (LinearPMap.mem_graph_iff _).1 (hmem n)
    rw [← hy2, ← hy1]
    exact unbdMulOp_coeFn y
  have hfm := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hfL
  obtain ⟨a, ha_mono, ha_ae⟩ := hfm.exists_seq_tendsto_ae
  have hgL_a : Filter.Tendsto (fun k => (p (a k)).2) Filter.atTop (nhds q.2) :=
    hgL.comp ha_mono.tendsto_atTop
  have hgm := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hgL_a
  obtain ⟨b, hb_mono, hb_ae⟩ := hgm.exists_seq_tendsto_ae
  set c : ℕ → ℕ := fun k => a (b k) with hc
  have hf_ae : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => (⇑((p (c k)).1) : α → ℂ) x) Filter.atTop
      (nhds ((⇑q.1 : α → ℂ) x)) := by
    filter_upwards [ha_ae] with x hx
    exact hx.comp hb_mono.tendsto_atTop
  have hg_ae : ∀ᵐ x ∂μ, Filter.Tendsto (fun k => (⇑((p (c k)).2) : α → ℂ) x) Filter.atTop
      (nhds ((⇑q.2 : α → ℂ) x)) := hb_ae
  have hrel_c : ∀ᵐ x ∂μ, ∀ k,
      (⇑((p (c k)).2) : α → ℂ) x = φ x * (⇑((p (c k)).1) : α → ℂ) x := by
    rw [MeasureTheory.ae_all_iff]; intro k; exact hrel (c k)
  have hgf : (⇑q.2 : α → ℂ) =ᵐ[μ] (fun x => φ x * (⇑q.1 : α → ℂ) x) := by
    filter_upwards [hf_ae, hg_ae, hrel_c] with x hxf hxg hxrel
    have hmul : Filter.Tendsto (fun k => φ x * (⇑((p (c k)).1) : α → ℂ) x) Filter.atTop
        (nhds (φ x * (⇑q.1 : α → ℂ) x)) := hxf.const_mul (φ x)
    have hxg' : Filter.Tendsto (fun k => φ x * (⇑((p (c k)).1) : α → ℂ) x) Filter.atTop
        (nhds ((⇑q.2 : α → ℂ) x)) := hxg.congr (fun k => hxrel k)
    exact tendsto_nhds_unique hxg' hmul
  have hmemf : q.1 ∈ unbdMulDomain (μ := μ) φ := by
    rw [mem_unbdMulDomain]
    exact (MeasureTheory.memLp_congr_ae hgf).1 (Lp.memLp q.2)
  exact (LinearPMap.mem_graph_iff _).2
    ⟨⟨q.1, hmemf⟩, rfl, Lp.ext ((unbdMulOp_coeFn ⟨q.1, hmemf⟩).trans hgf.symm)⟩

end UnboundedOperator

end PhysProof

namespace PhysProof
assert_no_sorry UnboundedOperator.unbdMulUO_shiftByScalar_coeFn
assert_no_sorry UnboundedOperator.exists_measurableSet_subset_pos_lt_top
assert_no_sorry UnboundedOperator.unbdMulUO_spectrum_subset
assert_no_sorry UnboundedOperator.unbdMulUO_essRange_subset_spectrum
assert_no_sorry UnboundedOperator.unbdMulUO_spectrum
assert_no_sorry UnboundedOperator.unbdMulUO_isClosed
assert_no_sorry UnboundedOperator.unbdMulUO_isClosed_of_measurable
assert_no_sorry UnboundedOperator.unbdMulUO_isSelfAdjoint
end PhysProof
