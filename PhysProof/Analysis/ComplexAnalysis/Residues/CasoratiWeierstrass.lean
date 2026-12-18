import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PhysProof.Util.AssertPureKernel

/-! Casorati Weierstrass — Formalizes the setting where let `f: ℂ → ℂ` be complex differentiable at every point of a punctured neighbourhood of `p`, stated in Mathlib's style as `hd: ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z`. -/

noncomputable section
open Set Filter Function Metric Bornology
open scoped Topology

namespace PhysProof.CasoratiWeierstrass

variable {f : ℂ → ℂ} {p : ℂ}

theorem meromorphicAt_of_isBoundedUnder
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z)
    (hb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun z => ‖f z‖) :
    MeromorphicAt f p := by
  classical
  have hb' : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun z => ‖f z - f p‖ := by
    obtain ⟨C, hC⟩ := hb
    refine ⟨C + ‖f p‖, ?_⟩
    rw [eventually_map] at hC ⊢
    filter_upwards [hC] with z hz
    exact (norm_sub_le _ _).trans (by linarith)
  have hlim :=
    Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under hd hb'
  have hFc : ContinuousAt (update f p (limUnder (𝓝[≠] p) f)) p :=
    continuousAt_update_same.2 hlim
  have hFd : ∀ᶠ z in 𝓝[≠] p,
      DifferentiableAt ℂ (update f p (limUnder (𝓝[≠] p) f)) z := by
    filter_upwards [hd, self_mem_nhdsWithin] with z hz hzp
    exact hz.congr_of_eventuallyEq
      ((eventually_ne_nhds hzp).mono fun w hw => update_of_ne hw _ _)
  exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hFd
    hFc).meromorphicAt.congr (eventually_nhdsWithin_of_forall fun z hz => update_of_ne hz _ _)

theorem casorati_weierstrass
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z) (hm : ¬ MeromorphicAt f p) :
    ∀ U ∈ 𝓝[≠] p, Dense (f '' U) := by
  intro U hU
  by_contra hD
  rw [Metric.dense_iff] at hD
  push Not at hD
  obtain ⟨w, ε, hε, hball⟩ := hD
  have hfar : ∀ z ∈ U, ε ≤ ‖f z - w‖ := by
    intro z hz
    by_contra h
    push Not at h
    have hmem : f z ∈ ball w ε ∩ f '' U :=
      ⟨by rwa [mem_ball, dist_eq_norm], mem_image_of_mem f hz⟩
    rw [hball] at hmem
    exact hmem
  have hgd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (fun z => (f z - w)⁻¹) z := by
    filter_upwards [hd, hU] with z hz hzU
    refine (hz.sub_const w).inv fun h => ?_
    have := hfar z hzU
    rw [h, norm_zero] at this
    linarith
  have hgb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun z => ‖(f z - w)⁻¹‖ := by
    refine ⟨ε⁻¹, ?_⟩
    rw [eventually_map]
    filter_upwards [hU] with z hz
    rw [norm_inv]
    exact inv_anti₀ hε (hfar z hz)
  have hgm := meromorphicAt_of_isBoundedUnder hgd hgb
  apply hm
  have hfeq : f = fun z => w + ((f z - w)⁻¹)⁻¹ := by
    funext z
    simp
  rw [hfeq]
  exact (MeromorphicAt.const w p).add hgm.inv

theorem tendsto_nhds_iff_meromorphicAt_order_nonneg
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z) :
    (∃ c, Tendsto f (𝓝[≠] p) (𝓝 c)) ↔ MeromorphicAt f p ∧ 0 ≤ meromorphicOrderAt f p := by
  constructor
  · rintro ⟨c, hc⟩
    have hm : MeromorphicAt f p := meromorphicAt_of_isBoundedUnder hd hc.norm.isBoundedUnder_le
    exact ⟨hm, (tendsto_nhds_iff_meromorphicOrderAt_nonneg hm).1 ⟨c, hc⟩⟩
  · rintro ⟨hm, ho⟩
    exact tendsto_nhds_of_meromorphicOrderAt_nonneg hm ho

theorem tendsto_cobounded_iff_meromorphicAt_order_neg
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z) :
    Tendsto f (𝓝[≠] p) (cobounded ℂ) ↔ MeromorphicAt f p ∧ meromorphicOrderAt f p < 0 := by
  constructor
  · intro h
    have h1 : ∀ᶠ z in 𝓝[≠] p, 1 ≤ ‖f z‖ :=
      (tendsto_norm_cobounded_atTop.comp h).eventually_ge_atTop 1
    have hgd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ (fun z => (f z)⁻¹) z := by
      filter_upwards [hd, h1] with z hz h1z
      exact hz.inv (norm_pos_iff.1 (by linarith))
    have hgb : IsBoundedUnder (· ≤ ·) (𝓝[≠] p) fun z => ‖(f z)⁻¹‖ := by
      refine ⟨1, ?_⟩
      rw [eventually_map]
      filter_upwards [h1] with z hz
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ hz
    have hm : MeromorphicAt f p :=
      MeromorphicAt.inv_iff.1 (meromorphicAt_of_isBoundedUnder hgd hgb)
    exact ⟨hm, (tendsto_cobounded_iff_meromorphicOrderAt_neg hm).1 h⟩
  · rintro ⟨hm, ho⟩
    exact (tendsto_cobounded_iff_meromorphicOrderAt_neg hm).2 ho

theorem exists_not_dense_image_of_meromorphicAt (hm : MeromorphicAt f p) :
    ∃ U ∈ 𝓝[≠] p, ¬ Dense (f '' U) := by
  rcases le_or_gt 0 (meromorphicOrderAt f p) with ho | ho
  · obtain ⟨c, hc⟩ := tendsto_nhds_of_meromorphicOrderAt_nonneg hm ho
    refine ⟨f ⁻¹' ball c 1, hc (ball_mem_nhds c one_pos), fun hD => ?_⟩
    obtain ⟨y, hy1, z, hz, rfl⟩ := Metric.dense_iff.1 hD (c + 2) 1 one_pos
    rw [mem_ball] at hy1
    rw [mem_preimage, mem_ball] at hz
    have h2 : dist c (c + 2) < 2 := by
      calc dist c (c + 2) ≤ dist (f z) c + dist (f z) (c + 2) := dist_triangle_left _ _ _
        _ < 1 + 1 := add_lt_add hz hy1
        _ = 2 := by norm_num
    rw [dist_eq_norm] at h2
    norm_num at h2
  · have h := (tendsto_cobounded_iff_meromorphicOrderAt_neg hm).2 ho
    refine ⟨{z | 1 ≤ ‖f z‖}, (tendsto_norm_cobounded_atTop.comp h).eventually_ge_atTop 1,
      fun hD => ?_⟩
    obtain ⟨y, hy1, z, hz, rfl⟩ := Metric.dense_iff.1 hD 0 1 one_pos
    rw [mem_ball, dist_zero_right] at hy1
    exact absurd (hz : 1 ≤ ‖f z‖) (not_le.2 hy1)

theorem dense_image_iff_not_meromorphicAt
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z) :
    (∀ U ∈ 𝓝[≠] p, Dense (f '' U)) ↔ ¬ MeromorphicAt f p := by
  refine ⟨fun hD hm => ?_, casorati_weierstrass hd⟩
  obtain ⟨U, hU, hnd⟩ := exists_not_dense_image_of_meromorphicAt hm
  exact hnd (hD U hU)

theorem isolatedSingularity_trichotomy
    (hd : ∀ᶠ z in 𝓝[≠] p, DifferentiableAt ℂ f z) :
    ((∃ c, Tendsto f (𝓝[≠] p) (𝓝 c)) ∧ ¬ Tendsto f (𝓝[≠] p) (cobounded ℂ) ∧
        ¬ ∀ U ∈ 𝓝[≠] p, Dense (f '' U)) ∨
      (¬ (∃ c, Tendsto f (𝓝[≠] p) (𝓝 c)) ∧ Tendsto f (𝓝[≠] p) (cobounded ℂ) ∧
        ¬ ∀ U ∈ 𝓝[≠] p, Dense (f '' U)) ∨
      (¬ (∃ c, Tendsto f (𝓝[≠] p) (𝓝 c)) ∧ ¬ Tendsto f (𝓝[≠] p) (cobounded ℂ) ∧
        ∀ U ∈ 𝓝[≠] p, Dense (f '' U)) := by
  rw [tendsto_nhds_iff_meromorphicAt_order_nonneg hd,
    tendsto_cobounded_iff_meromorphicAt_order_neg hd, dense_image_iff_not_meromorphicAt hd]
  by_cases hm : MeromorphicAt f p
  · rcases le_or_gt 0 (meromorphicOrderAt f p) with ho | ho
    · exact Or.inl ⟨⟨hm, ho⟩, fun h => (not_lt.2 ho) h.2, not_not.2 hm⟩
    · exact Or.inr (Or.inl ⟨fun h => (not_le.2 ho) h.2, ⟨hm, ho⟩, not_not.2 hm⟩)
  · exact Or.inr (Or.inr ⟨fun h => hm h.1, fun h => hm h.1, hm⟩)

section Controls

private theorem tendsto_ofReal_nhdsWithin {s : Set ℝ} (hs : (0 : ℝ) ∉ s) :
    Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[s] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun x hx => ?_⟩
  · have := (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := s))
    simpa using this
  · simp only [mem_compl_iff, mem_singleton_iff, Complex.ofReal_eq_zero]
    exact fun h => hs (h ▸ hx)

private theorem norm_exp_inv_ofReal (x : ℝ) :
    ‖Complex.exp ((x : ℂ)⁻¹)‖ = Real.exp x⁻¹ := by
  rw [Complex.norm_exp, ← Complex.ofReal_inv, Complex.ofReal_re]

theorem not_exists_tendsto_nhds_exp_inv :
    ¬ ∃ c, Tendsto (fun z : ℂ => Complex.exp z⁻¹) (𝓝[≠] 0) (𝓝 c) := by
  rintro ⟨c, hc⟩
  have h1 : Tendsto (fun x : ℝ => ‖Complex.exp ((x : ℂ)⁻¹)‖) (𝓝[>] 0) (𝓝 ‖c‖) :=
    (hc.comp (tendsto_ofReal_nhdsWithin (by simp))).norm
  have h2 : Tendsto (fun x : ℝ => ‖Complex.exp ((x : ℂ)⁻¹)‖) (𝓝[>] 0) atTop := by
    simp only [norm_exp_inv_ofReal]
    exact Real.tendsto_exp_atTop.comp tendsto_inv_nhdsGT_zero
  exact not_tendsto_atTop_of_tendsto_nhds h1 h2

theorem not_tendsto_cobounded_exp_inv :
    ¬ Tendsto (fun z : ℂ => Complex.exp z⁻¹) (𝓝[≠] 0) (cobounded ℂ) := by
  intro hc
  have h1 : Tendsto (fun x : ℝ => ‖Complex.exp ((x : ℂ)⁻¹)‖) (𝓝[<] 0) atTop :=
    tendsto_norm_cobounded_atTop.comp (hc.comp (tendsto_ofReal_nhdsWithin (by simp)))
  have h2 : Tendsto (fun x : ℝ => ‖Complex.exp ((x : ℂ)⁻¹)‖) (𝓝[<] 0) (𝓝 0) := by
    simp only [norm_exp_inv_ofReal]
    exact Real.tendsto_exp_atBot.comp tendsto_inv_nhdsLT_zero
  exact not_tendsto_atTop_of_tendsto_nhds h2 h1

theorem not_meromorphicAt_exp_inv : ¬ MeromorphicAt (fun z : ℂ => Complex.exp z⁻¹) 0 := by
  intro hm
  rcases le_or_gt 0 (meromorphicOrderAt (fun z : ℂ => Complex.exp z⁻¹) 0) with ho | ho
  · exact not_exists_tendsto_nhds_exp_inv (tendsto_nhds_of_meromorphicOrderAt_nonneg hm ho)
  · exact not_tendsto_cobounded_exp_inv ((tendsto_cobounded_iff_meromorphicOrderAt_neg hm).2 ho)

theorem dense_image_exp_inv :
    ∀ U ∈ 𝓝[≠] (0 : ℂ), Dense ((fun z : ℂ => Complex.exp z⁻¹) '' U) :=
  casorati_weierstrass (eventually_nhdsWithin_of_forall fun _ hz => (differentiableAt_inv hz).cexp)
    not_meromorphicAt_exp_inv

theorem inv_pole :
    MeromorphicAt (fun z : ℂ => z⁻¹) 0 ∧ meromorphicOrderAt (fun z : ℂ => z⁻¹) 0 < 0 :=
  (tendsto_cobounded_iff_meromorphicAt_order_neg
    (eventually_nhdsWithin_of_forall fun _ hz => differentiableAt_inv hz)).1
    tendsto_inv₀_nhdsNE_zero

theorem inv_mem_pole_branch :
    ¬ (∃ c, Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (𝓝 c)) ∧
      Tendsto (fun z : ℂ => z⁻¹) (𝓝[≠] 0) (cobounded ℂ) ∧
      ¬ ∀ U ∈ 𝓝[≠] (0 : ℂ), Dense ((fun z : ℂ => z⁻¹) '' U) := by
  have hd : ∀ᶠ z in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ (fun z : ℂ => z⁻¹) z :=
    eventually_nhdsWithin_of_forall fun _ hz => differentiableAt_inv hz
  rw [tendsto_nhds_iff_meromorphicAt_order_nonneg hd, dense_image_iff_not_meromorphicAt hd]
  exact ⟨fun h => (not_le.2 inv_pole.2) h.2, tendsto_inv₀_nhdsNE_zero, not_not.2 inv_pole.1⟩

theorem halfPlaneIndicator_in_no_branch :
    ¬ MeromorphicAt (fun z : ℂ => if 0 < z.re then (1 : ℂ) else 0) 0 ∧
      ¬ (∃ c, Tendsto (fun z : ℂ => if 0 < z.re then (1 : ℂ) else 0) (𝓝[≠] 0) (𝓝 c)) ∧
      ¬ Tendsto (fun z : ℂ => if 0 < z.re then (1 : ℂ) else 0) (𝓝[≠] 0) (cobounded ℂ) ∧
      (¬ ∀ U ∈ 𝓝[≠] (0 : ℂ), Dense ((fun z : ℂ => if 0 < z.re then (1 : ℂ) else 0) '' U)) ∧
      ¬ ∀ᶠ z in 𝓝[≠] (0 : ℂ),
        DifferentiableAt ℂ (fun z : ℂ => if 0 < z.re then (1 : ℂ) else 0) z := by
  set g : ℂ → ℂ := fun z => if 0 < z.re then (1 : ℂ) else 0
  have hpos : ∀ᶠ x : ℝ in 𝓝[>] 0, g (x : ℂ) = 1 :=
    eventually_nhdsWithin_of_forall fun x hx => by simp [g, mem_Ioi.1 hx]
  have hneg : ∀ᶠ x : ℝ in 𝓝[<] 0, g (x : ℂ) = 0 :=
    eventually_nhdsWithin_of_forall fun x hx => by simp [g, not_lt.2 (mem_Iio.1 hx).le]
  have hpos' := tendsto_ofReal_nhdsWithin (s := Ioi 0) (by simp)
  have hneg' := tendsto_ofReal_nhdsWithin (s := Iio 0) (by simp)
  have hbdd : ∀ z, ‖g z‖ ≤ 1 := fun z => by by_cases h : 0 < z.re <;> simp [g, h]
  have hA : ¬ MeromorphicAt g 0 := fun hm => by
    rcases hm.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
    · obtain ⟨x, hx1, hx0⟩ := ((hpos'.eventually h0).and hpos).exists
      rw [hx0] at hx1
      exact one_ne_zero hx1
    · obtain ⟨x, hx1, hx0⟩ := ((hneg'.eventually h0).and hneg).exists
      exact hx1 hx0
  have hB : ¬ ∃ c, Tendsto g (𝓝[≠] 0) (𝓝 c) := fun ⟨c, hc⟩ => by
    have h1 : Tendsto (fun x : ℝ => g x) (𝓝[>] 0) (𝓝 c) := hc.comp hpos'
    have h0 : Tendsto (fun x : ℝ => g x) (𝓝[<] 0) (𝓝 c) := hc.comp hneg'
    have e1 : c = 1 := tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (hpos.mono
      fun x hx => hx.symm))
    have e0 : c = 0 := tendsto_nhds_unique h0 (tendsto_const_nhds.congr' (hneg.mono
      fun x hx => hx.symm))
    exact one_ne_zero (e1.symm.trans e0)
  have hC : ¬ Tendsto g (𝓝[≠] 0) (cobounded ℂ) := fun hc => by
    obtain ⟨z, hz⟩ :=
      ((tendsto_norm_cobounded_atTop.comp hc).eventually_gt_atTop 1).exists
    exact absurd (hbdd z) (not_le.2 hz)
  have hD : ¬ ∀ U ∈ 𝓝[≠] (0 : ℂ), Dense (g '' U) := fun hD => by
    obtain ⟨y, hy, z, -, rfl⟩ := Metric.dense_iff.1 (hD univ univ_mem) 3 1 one_pos
    rw [mem_ball, dist_eq_norm] at hy
    have h3 : (3 : ℝ) - 1 ≤ ‖g z - 3‖ := by
      have := norm_sub_norm_le (3 : ℂ) (g z)
      rw [norm_sub_rev] at this
      have h3n : ‖(3 : ℂ)‖ = 3 := by norm_num
      linarith [hbdd z]
    linarith
  refine ⟨hA, hB, hC, hD, fun hd => ?_⟩
  rcases isolatedSingularity_trichotomy hd with h | h | h
  · exact hB h.1
  · exact hC h.2.1
  · exact hD h.2.2

theorem not_forall_casorati_weierstrass_without_differentiability :
    ¬ ∀ (f : ℂ → ℂ) (p : ℂ), ¬ MeromorphicAt f p → ∀ U ∈ 𝓝[≠] p, Dense (f '' U) :=
  fun h => halfPlaneIndicator_in_no_branch.2.2.2.1 (h _ 0 halfPlaneIndicator_in_no_branch.1)

end Controls

assert_pure_kernel meromorphicAt_of_isBoundedUnder
assert_pure_kernel casorati_weierstrass
assert_pure_kernel tendsto_nhds_iff_meromorphicAt_order_nonneg
assert_pure_kernel tendsto_cobounded_iff_meromorphicAt_order_neg
assert_pure_kernel exists_not_dense_image_of_meromorphicAt
assert_pure_kernel dense_image_iff_not_meromorphicAt
assert_pure_kernel isolatedSingularity_trichotomy
assert_pure_kernel not_exists_tendsto_nhds_exp_inv
assert_pure_kernel not_tendsto_cobounded_exp_inv
assert_pure_kernel not_meromorphicAt_exp_inv
assert_pure_kernel dense_image_exp_inv
assert_pure_kernel inv_pole
assert_pure_kernel inv_mem_pole_branch
assert_pure_kernel halfPlaneIndicator_in_no_branch
assert_pure_kernel not_forall_casorati_weierstrass_without_differentiability

end PhysProof.CasoratiWeierstrass
