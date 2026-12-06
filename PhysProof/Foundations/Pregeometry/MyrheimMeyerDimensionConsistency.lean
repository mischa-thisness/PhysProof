import PhysProof.Foundations.Pregeometry.MyrheimMeyerGammaRatio

/-! An actual inverse estimator and two-dimensional consistency — Positive observed directed-pair over squared-count ratios are clipped to the analytic range at one quarter. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace PhysProof.MyrheimMeyerDimensionConsistency
open MyrheimMeyerGammaRatio

theorem clipped_inverse_exists (r : ℝ) (hr : 0 < r) :
    ∃! d : ℝ, 2 ≤ d ∧ ratio d = min r (1/4) :=
  existsUnique_dimension (lt_min hr (by norm_num)) (min_le_right _ _)

def positiveEstimate (r : ℝ) (hr : 0 < r) : ℝ := (clipped_inverse_exists r hr).choose

theorem positiveEstimate_spec (r : ℝ) (hr : 0 < r) :
    2 ≤ positiveEstimate r hr ∧ ratio (positiveEstimate r hr) = min r (1/4) :=
  (clipped_inverse_exists r hr).choose_spec.1

def estimate (r : ℝ) : Option ℝ :=
  if hr : 0 < r then some (positiveEstimate r hr) else none

theorem estimate_none_iff (r : ℝ) : estimate r = none ↔ r ≤ 0 := by
  by_cases hr : 0 < r
  · simp [estimate, hr, not_le.mpr hr]
  · simp [estimate, hr, le_of_not_gt hr]

theorem estimate_some_iff (r d : ℝ) : estimate r = some d ↔
    0 < r ∧ 2 ≤ d ∧ ratio d = min r (1/4) := by
  constructor
  · intro h
    by_cases hr : 0 < r
    · simp only [estimate, dif_pos hr, Option.some.injEq] at h
      exact ⟨hr, h ▸ positiveEstimate_spec r hr⟩
    · simp [estimate, hr] at h
  · rintro ⟨hr,hd,he⟩
    have hs := positiveEstimate_spec r hr
    have hu : positiveEstimate r hr = d := ratio_strictAnti.injOn hs.1 hd (hs.2.trans he.symm)
    simp [estimate, hr, hu]

theorem estimate_ratio {d : ℝ} (hd : 2 ≤ d) : estimate (ratio d) = some d := by
  apply (estimate_some_iff _ _).2
  have hle : ratio d ≤ 1/4 := by
    simpa [ratio_two] using ratio_strictAnti.antitoneOn (by simp : (2:ℝ) ∈ Ici 2) hd hd
  exact ⟨ratio_pos (by linarith),hd,(min_eq_left hle).symm⟩

theorem estimate_above_cap {r : ℝ} (hr : 1 / 4 ≤ r) : estimate r = some 2 := by
  apply (estimate_some_iff _ _).2
  exact ⟨by linarith,by norm_num,by rw [min_eq_right hr,ratio_two]⟩

theorem estimate_lt_of_ratio_lt {r u : ℝ} (hu : 2 < u) (hr : ratio u < r) :
    ∃ d : ℝ, estimate r = some d ∧ 2 ≤ d ∧ d < u := by
  have hpos := ratio_pos (by linarith : 0 < u)
  have hr0 : 0 < r := hpos.trans hr
  let d := positiveEstimate r hr0
  have hs := positiveEstimate_spec r hr0
  have hcap : ratio u < 1/4 := by
    simpa [ratio_two] using ratio_strictAnti (by simp : (2:ℝ) ∈ Ici 2) hu.le hu
  refine ⟨d,(estimate_some_iff r d).2 ⟨hr0,hs⟩,hs.1,?_⟩
  by_contra hn
  have hdu : u ≤ d := le_of_not_gt hn
  have hf := ratio_strictAnti.antitoneOn hu.le hs.1 hdu
  rw [hs.2] at hf
  exact (not_lt_of_ge hf) (lt_min hr hcap)

theorem lt_estimate_of_lt_ratio {r d u : ℝ} (hu : 2 ≤ u)
    (hd : estimate r = some d) (hr : r < ratio u) : u < d := by
  have hs := (estimate_some_iff r d).1 hd
  by_contra hn
  have hdu : d ≤ u := le_of_not_gt hn
  have hf := ratio_strictAnti.antitoneOn hs.2.1 hu hdu
  rw [hs.2.2] at hf
  exact (not_lt_of_ge (hf.trans (min_le_left _ _))) hr

theorem estimate_consistent {α : Type*} {l : Filter α} (r : α → ℝ) {d : ℝ}
    (hd : 2 ≤ d) (hr : Tendsto r l (𝓝 (ratio d))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ a in l, ∃ e : ℝ, estimate (r a) = some e ∧ |e-d| < ε := by
  intro ε hε
  have hu : ratio (d+ε) < ratio d :=
    ratio_strictAnti hd (by change 2 ≤ d+ε; linarith) (by linarith)
  have hev : ∀ᶠ a in l, ratio (d+ε) < r a := hr.eventually (lt_mem_nhds hu)
  by_cases hlo : d-ε < 2
  · filter_upwards [hev] with a ha
    obtain ⟨e,he,he2,heu⟩ := estimate_lt_of_ratio_lt (by linarith) ha
    refine ⟨e,he,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith
  · have hlo2 : 2 ≤ d-ε := le_of_not_gt hlo
    have hl : ratio d < ratio (d-ε) :=
      ratio_strictAnti hlo2 hd (by linarith)
    have hel : ∀ᶠ a in l, r a < ratio (d-ε) := hr.eventually (gt_mem_nhds hl)
    filter_upwards [hev,hel] with a ha hb
    obtain ⟨e,he,he2,heu⟩ := estimate_lt_of_ratio_lt (by linarith) ha
    have helow := lt_estimate_of_lt_ratio hlo2 he hb
    refine ⟨e,he,abs_lt.mpr ⟨?_,?_⟩⟩ <;> linarith

theorem ae_dimension_consistency (D : MyrheimMeyerDiamondTransport.Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∃ d : ℝ,
        estimate (MyrheimMeyerStrongLaw.prefixCount n ω/(n:ℝ)^2) = some d ∧ |d-2| < ε := by
  filter_upwards [ae_normalized_count_tendsto_ratio_two D] with ω hω
  exact estimate_consistent _ (by norm_num) hω

theorem ae_eventually_estimate_exists (D : MyrheimMeyerDiamondTransport.Diamond) :
    ∀ᵐ ω ∂Pregeometry.PoissonSpatial.placementLaw D.law,
      ∀ᶠ n : ℕ in atTop, ∃ d : ℝ,
        estimate (MyrheimMeyerStrongLaw.prefixCount n ω/(n:ℝ)^2) = some d := by
  filter_upwards [ae_dimension_consistency D] with ω hω
  filter_upwards [hω 1 (by norm_num)] with n hn
  obtain ⟨d,hd,_⟩ := hn
  exact ⟨d,hd⟩

theorem estimate_quarter : estimate (1/4) = some 2 := estimate_above_cap le_rfl

theorem estimate_twentieth : estimate (1/20) = some 4 := by
  simpa [ratio_four] using estimate_ratio (show (2:ℝ) ≤ 4 by norm_num)

theorem estimate_zero : estimate 0 = none := (estimate_none_iff 0).2 le_rfl

theorem estimate_negative : estimate (-1) = none := (estimate_none_iff (-1)).2 (by norm_num)

theorem estimate_overshoot : estimate (1/2) = some 2 := estimate_above_cap (by norm_num)

theorem empty_sample_no_estimate (ω : ℕ → MyrheimMeyerTwoDimensional.Event) :
    estimate (MyrheimMeyerStrongLaw.prefixCount 0 ω/(0:ℝ)^2) = none := by
  simpa only [zero_pow (by decide : 2 ≠ 0),div_zero] using estimate_zero

example : estimate (1/20) ≠ some 2 := by rw [estimate_twentieth]; norm_num
example : estimate (1/4) = some 2 ∧ estimate 0 = none := ⟨estimate_quarter,estimate_zero⟩

assert_pure_kernel clipped_inverse_exists
assert_pure_kernel positiveEstimate
assert_pure_kernel positiveEstimate_spec
assert_pure_kernel estimate
assert_pure_kernel estimate_none_iff
assert_pure_kernel estimate_some_iff
assert_pure_kernel estimate_ratio
assert_pure_kernel estimate_above_cap
assert_pure_kernel estimate_lt_of_ratio_lt
assert_pure_kernel lt_estimate_of_lt_ratio
assert_pure_kernel estimate_consistent
assert_pure_kernel ae_dimension_consistency
assert_pure_kernel ae_eventually_estimate_exists
assert_pure_kernel estimate_quarter
assert_pure_kernel estimate_twentieth
assert_pure_kernel estimate_zero
assert_pure_kernel estimate_negative
assert_pure_kernel estimate_overshoot
assert_pure_kernel empty_sample_no_estimate
end PhysProof.MyrheimMeyerDimensionConsistency
