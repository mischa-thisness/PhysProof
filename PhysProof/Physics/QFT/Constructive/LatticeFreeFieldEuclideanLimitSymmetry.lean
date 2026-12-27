import PhysProof.Linter
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitSites

/-! Lattice Free Field, Symmetry Recovery on Sites — For m > 0 the n-point functions given by Wick's formula, on products of Schwartz functions, become Euclidean invariant as the spacing goes to zero. No measure, no interaction. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

section Domination

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
  [l.IsCountablyGenerated]

theorem tendsto_integral_abs_sub {G : ι → α → ℝ} {g : α → ℝ} (hG0 : ∀ i x, 0 ≤ G i x)
    (hGi : ∀ᶠ i in l, Integrable (G i) μ) (hg : Integrable g μ)
    (hlim : ∀ x, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (hint : Tendsto (fun i => ∫ x, G i x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i => ∫ x, |G i x - g x| ∂μ) l (𝓝 0) := by
  have h1 : Tendsto (fun i => ∫ x, max (g x - G i x) 0 ∂μ) l (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g x|) ?_ ?_ hg.abs ?_
    · filter_upwards [hGi] with i hi
      exact ((hg.sub hi).pos_part).aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      rw [Real.norm_of_nonneg (le_max_right _ _)]
      exact max_le ((sub_le_self _ (hG0 i x)).trans (le_abs_self _)) (abs_nonneg _)
    · refine Eventually.of_forall fun x => ?_
      have h2 := ((tendsto_const_nhds (x := g x)).sub (hlim x)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using h2
  have h3 : Tendsto (fun i => 2 * (∫ x, max (g x - G i x) 0 ∂μ) +
      ((∫ x, G i x ∂μ) - ∫ x, g x ∂μ)) l (𝓝 0) := by
    have h4 := (h1.const_mul 2).add (hint.sub_const (∫ x, g x ∂μ))
    simpa using h4
  refine h3.congr' ?_
  filter_upwards [hGi] with i hi
  have hp : Integrable (fun x => max (g x - G i x) 0) μ := (hg.sub hi).pos_part
  have hq : Integrable (fun x => G i x - g x) μ := hi.sub hg
  rw [← integral_const_mul, ← integral_sub hi hg, ← integral_add (hp.const_mul 2) hq]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  beta_reduce
  rcases le_total (g x) (G i x) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg (by linarith)]
    ring
  · rw [max_eq_left (by linarith), abs_of_nonpos (by linarith)]
    ring

theorem tendsto_integral_of_moving_bound {F : ι → α → ℂ} {f : α → ℂ} {G : ι → α → ℝ} {g : α → ℝ}
    (hF : ∀ᶠ i in l, Integrable (F i) μ) (hf : Integrable f μ)
    (hFG : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ G i x) (hfg : ∀ x, ‖f x‖ ≤ g x)
    (hFf : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hG0 : ∀ i x, 0 ≤ G i x)
    (hGi : ∀ᶠ i in l, Integrable (G i) μ) (hg : Integrable g μ)
    (hlim : ∀ x, Tendsto (fun i => G i x) l (𝓝 (g x)))
    (hint : Tendsto (fun i => ∫ x, G i x ∂μ) l (𝓝 (∫ x, g x ∂μ))) :
    Tendsto (fun i => ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  have hg0 : ∀ x, 0 ≤ g x := fun x => (norm_nonneg _).trans (hfg x)
  have h1 : Tendsto (fun i => ∫ x, min ‖F i x - f x‖ (2 * g x) ∂μ) l
      (𝓝 (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => 2 * g x) ?_ ?_
      (hg.const_mul 2) ?_
    · filter_upwards [hF] with i hi
      exact ((hi.sub hf).norm.inf (hg.const_mul 2)).aestronglyMeasurable
    · refine Eventually.of_forall fun i => Eventually.of_forall fun x => ?_
      have := hg0 x
      rw [Real.norm_of_nonneg (le_min (norm_nonneg _) (by positivity))]
      exact min_le_right _ _
    · refine Eventually.of_forall fun x => ?_
      have h2 : Tendsto (fun i => ‖F i x - f x‖) l (𝓝 0) := by
        have := ((hFf x).sub_const (f x)).norm
        simpa using this
      refine squeeze_zero (fun i => ?_) (fun i => min_le_left _ _) h2
      have := hg0 x
      exact le_min (norm_nonneg _) (by positivity)
  have h2 := h1.add (tendsto_integral_abs_sub hG0 hGi hg hlim hint)
  rw [integral_zero, add_zero] at h2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun i => norm_nonneg _) ?_ h2
  filter_upwards [hF, hFG, hGi] with i hi hb hG
  have i1 : Integrable (fun x => min ‖F i x - f x‖ (2 * g x)) μ :=
    (hi.sub hf).norm.inf (hg.const_mul 2)
  have i2 : Integrable (fun x => |G i x - g x|) μ := (hG.sub hg).abs
  rw [← integral_sub hi hf, ← integral_add i1 i2]
  refine norm_integral_le_of_norm_le (i1.add i2) (Eventually.of_forall fun x => ?_)
  have h3 : ‖F i x - f x‖ ≤ G i x + g x :=
    (norm_sub_le _ _).trans (add_le_add (hb x) (hfg x))
  rcases le_total ‖F i x - f x‖ (2 * g x) with h | h
  · rw [min_eq_left h]
    linarith [abs_nonneg (G i x - g x)]
  · rw [min_eq_right h]
    linarith [le_abs_self (G i x - g x)]

end Domination

variable {d n : ℕ} {a m : ℝ}

def zoneSquare (a : ℝ) (f : Space d → ℂ) : Space d → ℝ :=
  (dualZone d a).indicator fun ξ => ‖siteFourier a f ξ‖ ^ 2

theorem zoneSquare_nonneg (a : ℝ) (f : Space d → ℂ) (ξ : Space d) : 0 ≤ zoneSquare a f ξ :=
  Set.indicator_nonneg (fun _ _ => sq_nonneg _) ξ

theorem norm_siteFourier_le (ha : 0 < a) (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    ‖siteFourier a f ξ‖ ≤ a ^ d * ∑' n : Fin d → ℤ, ‖f (latticePoint a n)‖ := by
  rw [siteFourier, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha.le]
  gcongr
  refine (norm_tsum_le_tsum_norm (siteFourier_summable ha f ξ)).trans (le_of_eq ?_)
  simp only [norm_mul, norm_phase, one_mul]

theorem integrable_zoneSquare (ha : 0 < a) (f : 𝓢(Space d, ℂ)) :
    Integrable (zoneSquare a (f : Space d → ℂ)) := by
  refine (integrable_indicator_iff (measurableSet_dualZone d a)).mpr ?_
  have hfin : IsFiniteMeasure (volume.restrict (dualZone d a)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (volume_dualZone_ne_top d a).lt_top⟩
  refine Integrable.of_bound
    ((continuous_siteFourier ha f).norm.pow 2).aestronglyMeasurable
    ((a ^ d * ∑' n : Fin d → ℤ, ‖f (latticePoint a n)‖) ^ 2) (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_siteFourier_le ha f ξ) 2

theorem eventually_mem_dualZone (ξ : Space d) : ∀ᶠ a : ℝ in 𝓝[>] 0, ξ ∈ dualZone d a := by
  filter_upwards [eventually_mem_brillouinZone ((2 * π) • ξ), self_mem_nhdsWithin] with a h ha
  exact (smul_mem_brillouinZone_iff ha ξ).mp h

theorem zoneSquare_tendsto (f : 𝓢(Space d, ℂ)) (ξ : Space d) :
    Tendsto (fun a : ℝ => zoneSquare a (f : Space d → ℂ) ξ) (𝓝[>] 0)
      (𝓝 (‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2)) := by
  refine ((siteFourier_tendsto f ξ).norm.pow 2).congr' ?_
  filter_upwards [eventually_mem_dualZone ξ] with a h
  rw [zoneSquare, Set.indicator_of_mem h]

theorem integral_zoneSquare_tendsto (f : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => ∫ ξ, zoneSquare a (f : Space d → ℂ) ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2)) := by
  refine (zone_siteFourier_sq_tendsto f).congr fun a => ?_
  exact (integral_indicator (measurableSet_dualZone d a)).symm

theorem neg_mem_dualZone_iff (a : ℝ) (ξ : Space d) : -ξ ∈ dualZone d a ↔ ξ ∈ dualZone d a := by
  simp [dualZone]

theorem norm_site_integrand_le (ha : 0 < a) (hm : 0 < m) (f g : Space d → ℂ) (ξ : Space d) :
    ‖(latticeWeight a m ((2 * π) • ξ) : ℂ) * (siteFourier a f (-ξ) * siteFourier a g ξ)‖ ≤
      (m ^ 2)⁻¹ * (zoneSquare a f (-ξ) + zoneSquare a g ξ) := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (latticeWeight_nonneg a m _), norm_mul]
  by_cases h : ξ ∈ dualZone d a
  · rw [zoneSquare, zoneSquare, Set.indicator_of_mem h,
      Set.indicator_of_mem ((neg_mem_dualZone_iff a ξ).mpr h)]
    refine mul_le_mul (latticeWeight_le a hm _) ?_ (by positivity) (by positivity)
    nlinarith [sq_nonneg (‖siteFourier a f (-ξ)‖ - ‖siteFourier a g ξ‖),
      sq_nonneg ‖siteFourier a f (-ξ)‖, sq_nonneg ‖siteFourier a g ξ‖]
  · rw [latticeWeight, Set.indicator_of_notMem ((smul_mem_brillouinZone_iff ha ξ).not.mpr h),
      zero_mul]
    exact mul_nonneg (by positivity)
      (add_nonneg (zoneSquare_nonneg a f _) (zoneSquare_nonneg a g _))

theorem integrable_fourier_sq (f : 𝓢(Space d, ℂ)) :
    Integrable fun ξ : Space d => ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2 := by
  obtain ⟨C, hC⟩ : ∃ C, ∀ ξ, ‖(𝓕 f : 𝓢(Space d, ℂ)) ξ‖ ≤ C :=
    ⟨_, fun ξ => SchwartzMap.norm_le_seminorm ℝ (𝓕 f) ξ⟩
  have h := (𝓕 f : 𝓢(Space d, ℂ)).integrable (μ := volume)
  refine (h.norm.bdd_mul (c := C) (𝓕 f).continuous.norm.aestronglyMeasurable
    (Eventually.of_forall fun ξ => by simpa using hC ξ)).congr (Eventually.of_forall fun ξ => ?_)
  simp only [SchwartzMap.fourier_coe]
  ring

def siteBound (a m : ℝ) (f g : Space d → ℂ) (ξ : Space d) : ℝ :=
  (m ^ 2)⁻¹ * (zoneSquare a f (-ξ) + zoneSquare a g ξ)

def limitBound (m : ℝ) (f g : Space d → ℂ) (ξ : Space d) : ℝ :=
  (m ^ 2)⁻¹ * (‖𝓕 f (-ξ)‖ ^ 2 + ‖𝓕 g ξ‖ ^ 2)

theorem siteBound_nonneg (a m : ℝ) (f g : Space d → ℂ) (ξ : Space d) : 0 ≤ siteBound a m f g ξ :=
  mul_nonneg (inv_nonneg.mpr (sq_nonneg m))
    (add_nonneg (zoneSquare_nonneg a f _) (zoneSquare_nonneg a g _))

theorem integrable_siteBound (ha : 0 < a) (m : ℝ) (f g : 𝓢(Space d, ℂ)) :
    Integrable (siteBound a m (f : Space d → ℂ) g) :=
  ((integrable_zoneSquare ha f).comp_neg.add (integrable_zoneSquare ha g)).const_mul _

theorem integrable_limitBound (m : ℝ) (f g : 𝓢(Space d, ℂ)) :
    Integrable (limitBound m (f : Space d → ℂ) g) :=
  ((integrable_fourier_sq f).comp_neg.add (integrable_fourier_sq g)).const_mul _

theorem siteBound_tendsto (m : ℝ) (f g : 𝓢(Space d, ℂ)) (ξ : Space d) :
    Tendsto (fun a : ℝ => siteBound a m (f : Space d → ℂ) g ξ) (𝓝[>] 0)
      (𝓝 (limitBound m (f : Space d → ℂ) g ξ)) :=
  ((zoneSquare_tendsto f (-ξ)).add (zoneSquare_tendsto g ξ)).const_mul _

theorem integral_siteBound (ha : 0 < a) (m : ℝ) (f g : 𝓢(Space d, ℂ)) :
    ∫ ξ, siteBound a m (f : Space d → ℂ) g ξ = (m ^ 2)⁻¹ *
      ((∫ ξ, zoneSquare a (f : Space d → ℂ) ξ) + ∫ ξ, zoneSquare a (g : Space d → ℂ) ξ) := by
  unfold siteBound
  rw [integral_const_mul, integral_add (integrable_zoneSquare ha f).comp_neg
    (integrable_zoneSquare ha g),
    integral_neg_eq_self (zoneSquare a (f : Space d → ℂ)) volume]

theorem integral_limitBound (m : ℝ) (f g : 𝓢(Space d, ℂ)) :
    ∫ ξ, limitBound m (f : Space d → ℂ) g ξ = (m ^ 2)⁻¹ *
      ((∫ ξ, ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2) + ∫ ξ, ‖𝓕 (g : Space d → ℂ) ξ‖ ^ 2) := by
  unfold limitBound
  rw [integral_const_mul, integral_add (integrable_fourier_sq f).comp_neg
    (integrable_fourier_sq g),
    integral_neg_eq_self (fun ξ : Space d => ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2) volume]

theorem integral_siteBound_tendsto (m : ℝ) (f g : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => ∫ ξ, siteBound a m (f : Space d → ℂ) g ξ) (𝓝[>] 0)
      (𝓝 (∫ ξ, limitBound m (f : Space d → ℂ) g ξ)) := by
  rw [integral_limitBound]
  refine (((integral_zoneSquare_tendsto f).add
    (integral_zoneSquare_tendsto g)).const_mul (m ^ 2)⁻¹).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (integral_siteBound ha m f g).symm

theorem integrable_site_integrand (ha : 0 < a) (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    Integrable fun ξ : Space d => (latticeWeight a m ((2 * π) • ξ) : ℂ) *
      (siteFourier a (f : Space d → ℂ) (-ξ) * siteFourier a (g : Space d → ℂ) ξ) := by
  have h1 : Measurable fun ξ : Space d => (latticeWeight a m ((2 * π) • ξ) : ℂ) :=
    Complex.measurable_ofReal.comp
      ((measurable_latticeWeight a m).comp (measurable_const_smul (2 * π)))
  have h2 : Continuous fun ξ : Space d =>
      siteFourier a (f : Space d → ℂ) (-ξ) * siteFourier a (g : Space d → ℂ) ξ :=
    ((continuous_siteFourier ha f).comp continuous_neg).mul (continuous_siteFourier ha g)
  exact (integrable_siteBound ha m f g).mono'
    (h1.aestronglyMeasurable.mul h2.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => norm_site_integrand_le ha hm f g ξ)

theorem norm_limit_integrand_le (hm : 0 < m) (f g : Space d → ℂ) (ξ : Space d) :
    ‖(continuumWeight m ((2 * π) • ξ) : ℂ) * (𝓕 f (-ξ) * 𝓕 g ξ)‖ ≤ limitBound m f g ξ := by
  have h0 : 0 ≤ continuumWeight m ((2 * π) • ξ) := by
    unfold continuumWeight
    positivity
  have h1 : continuumWeight m ((2 * π) • ξ) ≤ (m ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0, norm_mul, limitBound]
  generalize ‖𝓕 f (-ξ)‖ = x at *
  generalize ‖𝓕 g ξ‖ = y at *
  have h2 : x * y ≤ x ^ 2 + y ^ 2 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y, sq_nonneg (x + y)]
  have h3 : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  calc continuumWeight m ((2 * π) • ξ) * (x * y)
      ≤ continuumWeight m ((2 * π) • ξ) * (x ^ 2 + y ^ 2) := mul_le_mul_of_nonneg_left h2 h0
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 h3

theorem integrable_limit_integrand (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    Integrable fun ξ : Space d => (continuumWeight m ((2 * π) • ξ) : ℂ) *
      (𝓕 (f : Space d → ℂ) (-ξ) * 𝓕 (g : Space d → ℂ) ξ) := by
  have h0 : Measurable (continuumWeight (d := d) m) :=
    ((by fun_prop : Continuous fun p : Space d => ‖p‖ ^ 2 + m ^ 2).measurable).inv
  have h1 : Measurable fun ξ : Space d => (continuumWeight m ((2 * π) • ξ) : ℂ) :=
    Complex.measurable_ofReal.comp (h0.comp (measurable_const_smul (2 * π)))
  exact (integrable_limitBound m f g).mono'
    (h1.aestronglyMeasurable.mul (integrable_fourier_pair f g).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => norm_limit_integrand_le hm f g ξ)

theorem site_integrand_tendsto (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) (ξ : Space d) :
    Tendsto (fun a : ℝ => (latticeWeight a m ((2 * π) • ξ) : ℂ) *
      (siteFourier a (f : Space d → ℂ) (-ξ) * siteFourier a (g : Space d → ℂ) ξ)) (𝓝[>] 0)
      (𝓝 ((continuumWeight m ((2 * π) • ξ) : ℂ) *
        (𝓕 (f : Space d → ℂ) (-ξ) * 𝓕 (g : Space d → ℂ) ξ))) :=
  ((Complex.continuous_ofReal.tendsto _).comp (latticeWeight_tendsto hm ((2 * π) • ξ))).mul
    ((siteFourier_tendsto f (-ξ)).mul (siteFourier_tendsto g ξ))

theorem siteTwoPoint_tendsto_free_field (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => siteTwoPoint a m (f : Space d → ℂ) g) (𝓝[>] 0)
      (𝓝 (continuumTwoPoint m f g)) := by
  have hev : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
  have key := tendsto_integral_of_moving_bound (μ := (volume : Measure (Space d)))
    (hev.mono fun a ha => integrable_site_integrand ha hm f g)
    (integrable_limit_integrand hm f g)
    (hev.mono fun a ha ξ => norm_site_integrand_le ha hm f g ξ)
    (norm_limit_integrand_le hm (f : Space d → ℂ) g)
    (site_integrand_tendsto hm f g)
    (fun a ξ => siteBound_nonneg a m f g ξ)
    (hev.mono fun a ha => integrable_siteBound ha m f g)
    (integrable_limitBound m f g)
    (siteBound_tendsto m f g)
    (integral_siteBound_tendsto m f g)
  exact key.congr' (hev.mono fun a ha => (siteTwoPoint_eq ha hm f g).symm)

theorem siteCorrelation_tendsto_free_field (hm : 0 < m) (f : Fin n → 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => siteCorrelation a m fun i => (f i : Space d → ℂ)) (𝓝[>] 0)
      (𝓝 (continuumCorrelation m fun i => (f i : Space d → ℂ))) :=
  wickSum_tendsto fun i j => siteTwoPoint_tendsto_free_field hm (f i) (f j)

theorem siteCorrelation_symmetry_recovery_free_field (hm : 0 < m)
    (E : Space d ≃ᵃⁱ[ℝ] Space d) (f : Fin n → 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => siteCorrelation a m (fun i => (moveTest E (f i) : Space d → ℂ)) -
      siteCorrelation a m fun i => (f i : Space d → ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h := (siteCorrelation_tendsto_free_field hm fun i => moveTest E (f i)).sub
    (siteCorrelation_tendsto_free_field hm f)
  simp only [coe_moveTest] at h ⊢
  rwa [continuumCorrelation_euclidean_invariant, sub_self] at h

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.siteTwoPoint_tendsto_free_field
assert_no_sorry PhysProof.LatticeFreeField.siteCorrelation_tendsto_free_field
assert_no_sorry PhysProof.LatticeFreeField.siteCorrelation_symmetry_recovery_free_field
assert_pure_kernel PhysProof.LatticeFreeField.siteTwoPoint_tendsto_free_field
assert_pure_kernel PhysProof.LatticeFreeField.siteCorrelation_tendsto_free_field
assert_pure_kernel PhysProof.LatticeFreeField.siteCorrelation_symmetry_recovery_free_field
