import PhysProof.Foundations.Pregeometry.FourDimensionalDAlembertian
import PhysProof.Foundations.Pregeometry.FourDimensionalIntervalVolume
import PhysProof.Foundations.Pregeometry.PoissonLayerMean
import PhysProof.Util.AssertPureKernel

/-! Mean flat 3+1D Benincasa–Dowker operator — Over Poisson sprinklings it tends to `-∂t² + Δ` at the origin; means only, fluctuations are not treated. -/

noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff ENNReal NNReal

namespace PhysProof.Pregeometry.FourDimensionalLayer

open PoissonLayerMean FourDimensionalInterval

def box4 (T : ℝ) : Set Mink4 := Icc (-T) 0 ×ˢ closedBall (0 : Space3) T

theorem measurableSet_box4 (T : ℝ) : MeasurableSet (box4 T) :=
  measurableSet_Icc.prod measurableSet_closedBall

instance isFiniteMeasure_box4 (T : ℝ) :
    IsFiniteMeasure ((volume : Measure Mink4).restrict (box4 T)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact (isCompact_Icc.prod (isCompact_closedBall (0 : Space3) T)).measure_lt_top⟩

theorem pastInterval_subset_box4 {T : ℝ} {y : Mink4} (h : -T ≤ y.1) :
    pastInterval (-y.1) y.2 ⊆ box4 T := by
  rintro z ⟨h1, h2⟩
  have h3 := norm_nonneg (z.2 - y.2)
  have h4 := norm_nonneg z.2
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_closedBall_zero_iff]
  linarith

instance neZero_box4 (T : ℝ) [hF : Fact (0 < T)] :
    NeZero ((volume : Measure Mink4).restrict (box4 T)) := by
  have hT : 0 < T := hF.out
  refine ⟨fun h => ?_⟩
  have h1 : (volume : Measure Mink4) (box4 T) = 0 := Measure.restrict_eq_zero.1 h
  have hsub : pastInterval T (0 : Space3) ⊆ box4 T := by
    have h2 := pastInterval_subset_box4 (T := T) (y := ((-T, 0) : Mink4)) le_rfl
    simpa only [neg_neg] using h2
  have h3 := measure_mono_null hsub h1
  rw [volume_pastInterval (by rw [norm_zero]; exact hT.le), norm_zero,
    ENNReal.ofReal_eq_zero] at h3
  have h4 : 0 < Real.pi / 24 * (T ^ 2 - 0 ^ 2) ^ 2 := by
    have h5 : T ^ 2 - 0 ^ 2 = T ^ 2 := by ring
    rw [h5]
    have := Real.pi_pos
    positivity
  exact absurd h3 (not_le.2 h4)

theorem volume_point4 (y : Mink4) : (volume : Measure Mink4) {y} = 0 := by
  rw [Measure.volume_eq_prod, show ({y} : Set Mink4) = {y.1} ×ˢ {y.2} from by simp,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

theorem betweenTip_eq (y : Mink4) :
    betweenTip (d := 3) 0 y = pastInterval (-y.1) y.2 \ ({y} ∪ {0}) := by
  ext z
  have e1 : z.1 - y.1 = z.1 + -y.1 := sub_eq_add_neg _ _
  have e2 : ‖(0 : Mink4).2 - z.2‖ = ‖z.2‖ := by
    change ‖(0 : Space3) - z.2‖ = ‖z.2‖
    rw [zero_sub, norm_neg]
  have e3 : (0 : Mink4).1 - z.1 = -z.1 := zero_sub z.1
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩
    unfold CausalLE at h2 h4
    rw [e1] at h2
    rw [e2, e3] at h4
    exact ⟨⟨h2, h4⟩, fun h => h.elim (fun h => h1 h) fun h => h3 h⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨fun h => h3 (Or.inl h), ?_⟩, fun h => h3 (Or.inr h), ?_⟩
    · unfold CausalLE
      rw [e1]
      exact h1
    · unfold CausalLE
      rw [e2, e3]
      exact h2

theorem volume_betweenTip {T : ℝ} {y : Mink4} (hT : -T ≤ y.1) (hy : y ∈ pastCone4) :
    ((volume : Measure Mink4).restrict (box4 T)).real (betweenTip (d := 3) 0 y) =
      intervalVol4 y := by
  have hnull : (volume : Measure Mink4) ({y} ∪ {0}) = 0 :=
    measure_union_null (volume_point4 y) (volume_point4 0)
  have hsub : betweenTip (d := 3) 0 y ⊆ box4 T := by
    rw [betweenTip_eq]
    exact sdiff_subset.trans (pastInterval_subset_box4 hT)
  rw [measureReal_def, Measure.restrict_eq_self _ hsub, betweenTip_eq, measure_sdiff_null hnull,
    volume_pastInterval hy, ENNReal.toReal_ofReal (by have := Real.pi_pos; positivity), neg_sq,
    intervalVol4]

def bdWeight4 (k : ℕ) : ℝ := if h : k < 4 then bdCoefficient4 ⟨k, h⟩ else 0

theorem layerK4_eq_range (ξ : ℝ) :
    (∑ k ∈ Finset.range 4, bdWeight4 k * (ξ ^ k / (k.factorial : ℝ))) * Real.exp (-ξ) =
      layerK4 ξ := by
  rw [layerK4_eq_layers, Finset.sum_range, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [bdWeight4, dite_eq_left i.isLt]
  ring

def bdSample4 (f : Mink4 → ℝ) (ρ : ℝ) (θ : ℕ × (ℕ → Mink4)) : ℝ :=
  4 * √ρ / √6 * (-f 0 + ∑ k ∈ Finset.range 4, bdWeight4 k * pastLayerSum (d := 3) 0 f k θ)

theorem mem_causalPast_zero {y : Mink4} (hy : y ≠ 0) :
    y ∈ causalPast (d := 3) 0 ↔ y ∈ pastCone4 := by
  have e2 : ‖(0 : Mink4).2 - y.2‖ = ‖y.2‖ := by
    change ‖(0 : Space3) - y.2‖ = ‖y.2‖
    rw [zero_sub, norm_neg]
  have e3 : (0 : Mink4).1 - y.1 = -y.1 := zero_sub y.1
  have h : CausalLE (d := 3) y 0 ↔ y ∈ pastCone4 := by
    unfold CausalLE
    rw [e2, e3]
    rfl
  exact ⟨fun hh => h.1 hh.2, fun hh => ⟨hy, h.2 hh⟩⟩

theorem layer_integral_eq {f : Mink4 → ℝ} {T : ℝ} (hs : tsupport f ⊆ closedBall 0 T) (ρ : ℝ) :
    (∫ y in causalPast (d := 3) 0, f y * ((∑ k ∈ Finset.range 4, bdWeight4 k *
      ((ρ * ((volume : Measure Mink4).restrict (box4 T)).real (betweenTip (d := 3) 0 y)) ^ k /
        (k.factorial : ℝ))) *
      Real.exp (-(ρ * ((volume : Measure Mink4).restrict (box4 T)).real
        (betweenTip (d := 3) 0 y)))) ∂(volume : Measure Mink4).restrict (box4 T)) =
      ∫ y in pastCone4, f y * layerK4 (ρ * intervalVol4 y) := by
  have hP := measurableSet_causalPast (d := 3) 0
  simp only [layerK4_eq_range]
  rw [Measure.restrict_restrict hP, ← integral_indicator (hP.inter (measurableSet_box4 T)),
    ← integral_indicator isClosed_pastCone4.measurableSet]
  refine integral_congr_ae ?_
  have hne : ∀ᵐ y : Mink4, y ≠ 0 := compl_mem_ae_iff.2 (volume_point4 0)
  filter_upwards [hne] with y hy
  by_cases hc : y ∈ pastCone4
  · rw [indicator_of_mem hc]
    by_cases hb : y ∈ box4 T
    · rw [indicator_of_mem (show y ∈ causalPast (d := 3) 0 ∩ box4 T from
        ⟨(mem_causalPast_zero hy).2 hc, hb⟩), volume_betweenTip hb.1.1 hc]
    · rw [indicator_of_notMem (fun h : y ∈ causalPast (d := 3) 0 ∩ box4 T => hb h.2)]
      have h0 : f y = 0 := by
        refine image_eq_zero_of_notMem_tsupport fun hmem => hb ?_
        have h1 := hs hmem
        rw [mem_closedBall_zero_iff, Prod.norm_def] at h1
        have h2 := (le_max_left _ _).trans h1
        have h3 := (le_max_right _ _).trans h1
        have h4 : ‖y.2‖ ≤ -y.1 := hc
        rw [Real.norm_eq_abs] at h2
        exact ⟨⟨(abs_le.1 h2).1, by linarith [norm_nonneg y.2]⟩, mem_closedBall_zero_iff.2 h3⟩
      rw [h0, zero_mul]
  · rw [indicator_of_notMem hc,
      indicator_of_notMem (fun h : y ∈ causalPast (d := 3) 0 ∩ box4 T =>
        hc ((mem_causalPast_zero hy).1 h.1))]

theorem expected_bdSample4 {f : Mink4 → ℝ} (hf : Continuous f) {T : ℝ} [Fact (0 < T)]
    (hs : tsupport f ⊆ closedBall 0 T) (ρ : ℝ≥0) :
    (∫ θ, bdSample4 f ρ θ ∂PoissonSpatial.finiteVolumeLaw ρ
      ((volume : Measure Mink4).restrict (box4 T))) = flatMean4 f ρ := by
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Mink4) T)
      ((subset_tsupport f).trans hs)
  have hint : Integrable f ((volume : Measure Mink4).restrict (box4 T)) :=
    (hf.integrable_of_hasCompactSupport hc).restrict
  have hP := measurableSet_causalPast (d := 3) 0
  have hk : ∀ k ∈ Finset.range 4, Integrable (fun θ => bdWeight4 k * pastLayerSum (d := 3) 0 f k θ)
      (PoissonSpatial.finiteVolumeLaw ρ ((volume : Measure Mink4).restrict (box4 T))) :=
    fun k _ => (integrable_layerSum_finiteVolume (measurableSet_betweenTip (d := 3) 0)
      (hf.measurable.indicator hP) ρ _ (hint.indicator hP) k).const_mul _
  have hprob : IsProbabilityMeasure (PoissonSpatial.finiteVolumeLaw ρ
      ((volume : Measure Mink4).restrict (box4 T))) := by infer_instance
  simp only [bdSample4]
  rw [integral_const_mul, integral_add (integrable_const _) (integrable_finsetSum _ hk),
    integral_const, probReal_univ, one_smul,
    expected_minkowski_layerCombination (d := 3) 0 hf.measurable ρ _ hint 4 bdWeight4,
    layer_integral_eq hs, flatMean4]

theorem tendsto_expected_bdSample4 {f : Mink4 → ℝ} (hf : ContDiff ℝ ∞ f) {T : ℝ} [Fact (0 < T)]
    (hs : tsupport f ⊆ closedBall 0 T) :
    Tendsto (fun ρ : ℝ≥0 => ∫ θ, bdSample4 f ρ θ ∂PoissonSpatial.finiteVolumeLaw ρ
      ((volume : Measure Mink4).restrict (box4 T))) atTop (𝓝 (minkowskiBox4 f)) := by
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Mink4) T)
      ((subset_tsupport f).trans hs)
  simp only [expected_bdSample4 hf.continuous hs]
  exact (tendsto_flatMean4 hf hc).comp (NNReal.tendsto_coe_atTop.2 tendsto_id)

end PhysProof.Pregeometry.FourDimensionalLayer

assert_no_sorry PhysProof.Pregeometry.FourDimensionalLayer.tendsto_expected_bdSample4
assert_pure_kernel PhysProof.Pregeometry.FourDimensionalLayer.expected_bdSample4
assert_pure_kernel PhysProof.Pregeometry.FourDimensionalLayer.tendsto_expected_bdSample4
assert_pure_kernel PhysProof.Pregeometry.FourDimensionalLayer.tendsto_flatMean4
assert_pure_kernel PhysProof.Pregeometry.FourDimensionalInterval.volume_pastInterval
