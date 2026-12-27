import PhysProof.Linter
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitSites

/-! Lattice Free Field, Symmetry Recovery on Sites — All correlations of the massive free field on the sites of a cubic lattice become invariant under every Euclidean motion as the spacing goes to zero. -/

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
  rw [← integral_const_mul, ← integral_sub hi hg,
    ← integral_add (hp.const_mul 2) (hi.sub hg)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Pi.sub_apply]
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
  simp only [Pi.add_apply]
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

theorem siteTwoPoint_tendsto_free_field (hm : 0 < m) (f g : 𝓢(Space d, ℂ)) :
    Tendsto (fun a : ℝ => siteTwoPoint a m (f : Space d → ℂ) g) (𝓝[>] 0)
      (𝓝 (continuumTwoPoint m f g)) := by
  have key : Tendsto (fun a : ℝ => ∫ ξ : Space d, (latticeWeight a m ((2 * π) • ξ) : ℂ) *
      (siteFourier a f (-ξ) * siteFourier a g ξ)) (𝓝[>] 0) (𝓝 (continuumTwoPoint m f g)) := by
    have hfi := (integrable_fourier_sq f).comp_neg
    have hgi := integrable_fourier_sq g
    refine tendsto_integral_of_moving_bound
      (G := fun a ξ => (m ^ 2)⁻¹ * (zoneSquare a (f : Space d → ℂ) (-ξ) +
        zoneSquare a (g : Space d → ℂ) ξ))
      (g := fun ξ => (m ^ 2)⁻¹ * (‖𝓕 (f : Space d → ℂ) (-ξ)‖ ^ 2 + ‖𝓕 (g : Space d → ℂ) ξ‖ ^ 2))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ((hfi.add hgi).const_mul _) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with a ha
      have hb : ∀ ξ : Space d, ‖siteFourier a f (-ξ) * siteFourier a g ξ‖ ≤
          (a ^ d * ∑' n : Fin d → ℤ, ‖f (latticePoint a n)‖) *
            (a ^ d * ∑' n : Fin d → ℤ, ‖g (latticePoint a n)‖) := fun ξ => by
        rw [norm_mul]
        exact mul_le_mul (norm_siteFourier_le ha f _) (norm_siteFourier_le ha g _)
          (norm_nonneg _) ((norm_nonneg _).trans (norm_siteFourier_le ha f 0))
      exact (integrable_weight ha hm).mul_bdd (((continuous_siteFourier ha f).comp
        continuous_neg).mul (continuous_siteFourier ha g)).aestronglyMeasurable
          (Eventually.of_forall hb)
    · have h1 : Measurable fun ξ : Space d => (continuumWeight m ((2 * π) • ξ) : ℂ) := by
        refine Complex.measurable_ofReal.comp (Measurable.comp ?_ (measurable_const_smul (2 * π)))
        exact ((by fun_prop : Continuous fun p : Space d => ‖p‖ ^ 2 + m ^ 2).measurable).inv
      refine (integrable_fourier_pair f g).bdd_mul (c := (m ^ 2)⁻¹) h1.aestronglyMeasurable
        (Eventually.of_forall fun ξ => ?_)
      rw [Complex.norm_real, continuumWeight, Real.norm_of_nonneg (by positivity)]
      exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
    · filter_upwards [self_mem_nhdsWithin] with a ha ξ
      exact norm_site_integrand_le ha hm f g ξ
    · intro ξ
      rw [norm_mul, Complex.norm_real, continuumWeight, Real.norm_of_nonneg (by positivity),
        norm_mul]
      refine mul_le_mul (inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))) ?_
        (by positivity) (by positivity)
      nlinarith [sq_nonneg (‖𝓕 (f : Space d → ℂ) (-ξ)‖ - ‖𝓕 (g : Space d → ℂ) ξ‖),
        sq_nonneg ‖𝓕 (f : Space d → ℂ) (-ξ)‖, sq_nonneg ‖𝓕 (g : Space d → ℂ) ξ‖]
    · intro ξ
      exact ((Complex.continuous_ofReal.tendsto _).comp
        (latticeWeight_tendsto hm ((2 * π) • ξ))).mul
          ((siteFourier_tendsto f (-ξ)).mul (siteFourier_tendsto g ξ))
    · intro a ξ
      exact mul_nonneg (by positivity)
        (add_nonneg (zoneSquare_nonneg a _ _) (zoneSquare_nonneg a _ _))
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact ((integrable_zoneSquare ha f).comp_neg.add (integrable_zoneSquare ha g)).const_mul _
    · intro ξ
      exact ((zoneSquare_tendsto f (-ξ)).add (zoneSquare_tendsto g ξ)).const_mul _
    · have h1 := ((integral_zoneSquare_tendsto f).add
        (integral_zoneSquare_tendsto g)).const_mul (m ^ 2)⁻¹
      have e1 : ∫ ξ : Space d, (m ^ 2)⁻¹ *
          (‖𝓕 (f : Space d → ℂ) (-ξ)‖ ^ 2 + ‖𝓕 (g : Space d → ℂ) ξ‖ ^ 2) =
          (m ^ 2)⁻¹ * ((∫ ξ, ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2) + ∫ ξ, ‖𝓕 (g : Space d → ℂ) ξ‖ ^ 2) := by
        rw [integral_const_mul, integral_add hfi hgi,
          integral_neg_eq_self (fun ξ : Space d => ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2) volume]
      rw [e1]
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with a ha
      rw [integral_const_mul, integral_add (integrable_zoneSquare ha f).comp_neg
        (integrable_zoneSquare ha g),
        integral_neg_eq_self (zoneSquare a (f : Space d → ℂ)) volume]
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (siteTwoPoint_eq ha hm f g).symm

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
