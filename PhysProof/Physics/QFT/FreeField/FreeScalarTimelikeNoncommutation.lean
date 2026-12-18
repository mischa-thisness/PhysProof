import PhysProof.Physics.QFT.FreeField.ScalarField
import PhysProof.Physics.QFT.FreeField.PauliJordanTimeEvolution
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import PhysProof.Util.AssertPureKernel

/-! Free Scalar Timelike Noncommutation — Establishes that for every mass `m > 0` this module constructs two compactly supported real spacetime tests `f` and `g` with disjoint closed supports. -/

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace PhysProof.FreeScalarTimelikeNoncommutation

open PauliJordan

def spatialReflect : SpatialSchwartz →L[ℝ] SpatialSchwartz :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ
    (LinearIsometryEquiv.neg ℝ (E := Momentum)).toContinuousLinearEquiv

@[simp] theorem spatialReflect_apply (b : SpatialSchwartz) (y : Momentum) :
    spatialReflect b y = b (-y) := by
  simp [spatialReflect]

def spatialComplexify : SpatialSchwartz →L[ℝ] SchwartzMap Momentum ℂ :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

@[simp] theorem spatialComplexify_apply (b : SpatialSchwartz) (y : Momentum) :
    spatialComplexify b y = (b y : ℂ) := rfl

def spatialCorrelation (b c : SpatialSchwartz) : SpatialSchwartz :=
  SchwartzMap.postcompCLM Complex.reCLM
    (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
      (spatialComplexify (spatialReflect b)) (spatialComplexify c))

theorem spatialCorrelation_apply (b c : SpatialSchwartz) (ξ : Momentum) :
    spatialCorrelation b c ξ = ∫ y, b (-y) * c (ξ - y) := by
  change (SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ)
      (spatialComplexify (spatialReflect b)) (spatialComplexify c) ξ).re = _
  rw [SchwartzMap.convolution_apply, convolution_def]
  have hc : (∫ y, (ContinuousLinearMap.mul ℂ ℂ) (spatialComplexify (spatialReflect b) y)
      (spatialComplexify c (ξ - y))) = ((∫ y, b (-y) * c (ξ - y) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards with y
    simp
  rw [hc, Complex.ofReal_re]

def productFn (a : ℝ → ℝ) (b : Momentum → ℝ) (x : Position) : ℝ :=
  a (massShellCoordinates x).1 * b (massShellCoordinates x).2

@[simp] theorem productFn_symm (a : ℝ → ℝ) (b : Momentum → ℝ) (t : ℝ) (y : Momentum) :
    productFn a b (massShellCoordinates.symm (t, y)) = a t * b y := by
  simp [productFn]

theorem contDiff_productFn {a : ℝ → ℝ} {b : Momentum → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) : ContDiff ℝ ∞ (productFn a b) := by
  have hΦ : ContDiff ℝ ∞ (massShellCoordinates : Position → ℝ × Momentum) :=
    massShellCoordinates.contDiff
  exact (ha.comp (contDiff_fst.comp hΦ)).mul (hb.comp (contDiff_snd.comp hΦ))

theorem hasCompactSupport_productFn {a : ℝ → ℝ} {b : Momentum → ℝ}
    (ha : HasCompactSupport a) (hb : HasCompactSupport b) :
    HasCompactSupport (productFn a b) := by
  have hprod : HasCompactSupport (fun z : ℝ × Momentum => a z.1 * b z.2) := by
    refine HasCompactSupport.intro (ha.isCompact.prod hb.isCompact) ?_
    intro z hz
    rcases not_and_or.1 (show ¬ (z.1 ∈ tsupport a ∧ z.2 ∈ tsupport b) from hz) with h | h
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
    · rw [image_eq_zero_of_notMem_tsupport h, mul_zero]
  exact hprod.comp_homeomorph massShellCoordinates.toHomeomorph

def productTest (a : SchwartzMap ℝ ℝ) (b : SpatialSchwartz)
    (ha : HasCompactSupport (a : ℝ → ℝ)) (hb : HasCompactSupport (b : Momentum → ℝ)) :
    SchwartzSpace4 :=
  (hasCompactSupport_productFn ha hb).toSchwartzMap (contDiff_productFn a.smooth' b.smooth')

@[simp] theorem productTest_apply (a : SchwartzMap ℝ ℝ) (b : SpatialSchwartz)
    (ha : HasCompactSupport (a : ℝ → ℝ)) (hb : HasCompactSupport (b : Momentum → ℝ))
    (x : Position) :
    productTest a b ha hb x = productFn a b x := rfl

def timeCorrelation (a₁ a₂ : ℝ → ℝ) (τ : ℝ) : ℝ :=
  ∫ s, a₁ (-s) * a₂ (τ - s)

theorem correlation_productTest (a₁ a₂ : SchwartzMap ℝ ℝ) (b₁ b₂ : SpatialSchwartz)
    (ha₁ : HasCompactSupport (a₁ : ℝ → ℝ)) (ha₂ : HasCompactSupport (a₂ : ℝ → ℝ))
    (hb₁ : HasCompactSupport (b₁ : Momentum → ℝ)) (hb₂ : HasCompactSupport (b₂ : Momentum → ℝ))
    (τ : ℝ) (ξ : Momentum) :
    correlation (productTest a₁ b₁ ha₁ hb₁) (productTest a₂ b₂ ha₂ hb₂)
        (massShellCoordinates.symm (τ, ξ)) =
      timeCorrelation a₁ a₂ τ * spatialCorrelation b₁ b₂ ξ := by
  rw [correlation_apply, spatialCorrelation_apply, timeCorrelation]
  rw [← massShellCoordinates_symm_measurePreserving.integral_comp
    massShellCoordinates.symm.toHomeomorph.measurableEmbedding]
  rw [Measure.volume_eq_prod, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards with w
  have h1 : -(massShellCoordinates.symm w) = massShellCoordinates.symm (-w.1, -w.2) := by
    rw [← map_neg]
    rfl
  have h2 : massShellCoordinates.symm (τ, ξ) - massShellCoordinates.symm w =
      massShellCoordinates.symm (τ - w.1, ξ - w.2) := by
    rw [← map_sub]
    rfl
  simp only [productTest_apply]
  rw [h1, h2, productFn_symm, productFn_symm]
  ring

theorem spatialSlice_correlation_productTest (a₁ a₂ : SchwartzMap ℝ ℝ)
    (b₁ b₂ : SpatialSchwartz)
    (ha₁ : HasCompactSupport (a₁ : ℝ → ℝ)) (ha₂ : HasCompactSupport (a₂ : ℝ → ℝ))
    (hb₁ : HasCompactSupport (b₁ : Momentum → ℝ)) (hb₂ : HasCompactSupport (b₂ : Momentum → ℝ))
    (τ : ℝ) :
    spatialSlice (correlation (productTest a₁ b₁ ha₁ hb₁) (productTest a₂ b₂ ha₂ hb₂)) τ =
      timeCorrelation a₁ a₂ τ • spatialCorrelation b₁ b₂ := by
  ext ξ
  rw [spatialSlice_apply, correlation_productTest, smul_apply, smul_eq_mul]

theorem distribution_correlation_productTest (m : ℝ) (hm : 0 < m)
    (a₁ a₂ : SchwartzMap ℝ ℝ) (b₁ b₂ : SpatialSchwartz)
    (ha₁ : HasCompactSupport (a₁ : ℝ → ℝ)) (ha₂ : HasCompactSupport (a₂ : ℝ → ℝ))
    (hb₁ : HasCompactSupport (b₁ : Momentum → ℝ)) (hb₂ : HasCompactSupport (b₂ : Momentum → ℝ)) :
    distribution m hm
        (correlation (productTest a₁ b₁ ha₁ hb₁) (productTest a₂ b₂ ha₂ hb₂)) =
      ∫ τ, timeCorrelation a₁ a₂ τ * timeKernel m hm τ (spatialCorrelation b₁ b₂) := by
  rw [distribution_eq_integral_timeKernel]
  apply integral_congr_ae
  filter_upwards with τ
  rw [spatialSlice_correlation_productTest, map_smul, smul_eq_mul]

theorem exists_timeKernel_pos (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz) (h0 : 0 < h 0) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ τ ∈ Ioo 0 s₀, 0 < timeKernel m hm τ h := by
  have hd := (hasDerivAt_timeKernel_zero m hm h).tendsto_slope_zero_right
  have hpos : 0 < 2 * Real.pi * h 0 := by positivity
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < t⁻¹ • (timeKernel m hm (0 + t) h - timeKernel m hm 0 h) :=
    hd.eventually (lt_mem_nhds hpos)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < timeKernel m hm t h := by
    filter_upwards [hev, self_mem_nhdsWithin] with t ht htpos
    rw [timeKernel_zero, zero_add, zero_apply, sub_zero,
      smul_eq_mul] at ht
    exact (pos_iff_pos_of_mul_pos ht).1 (inv_pos.2 htpos)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev2
  exact ⟨u, hu, fun τ hτ => hsub hτ⟩

theorem exists_timeKernel_neg (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz) (h0 : h 0 < 0) :
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ τ ∈ Ioo 0 s₀, timeKernel m hm τ h < 0 := by
  obtain ⟨s₀, hs₀, hK⟩ := exists_timeKernel_pos m hm (-h) (by simpa using h0)
  refine ⟨s₀, hs₀, fun τ hτ => ?_⟩
  have hτK := hK τ hτ
  rw [map_neg] at hτK
  linarith

theorem continuous_timeKernel_apply (m : ℝ) (hm : 0 < m) (h : SpatialSchwartz) :
    Continuous (fun τ => timeKernel m hm τ h) :=
  continuous_iff_continuousAt.2 fun τ => (hasDerivAt_timeKernel m hm h τ).continuousAt

def bumpSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [HasContDiffBump E]
    [FiniteDimensional ℝ E] {c : E} (b : ContDiffBump c) : SchwartzMap E ℝ :=
  b.hasCompactSupport.toSchwartzMap b.contDiff

@[simp] theorem bumpSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] {c : E} (b : ContDiffBump c) (x : E) :
    bumpSchwartz b x = b x := rfl

theorem hasCompactSupport_bumpSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [HasContDiffBump E] [FiniteDimensional ℝ E] {c : E} (b : ContDiffBump c) :
    HasCompactSupport (bumpSchwartz b : E → ℝ) :=
  b.hasCompactSupport

theorem timeCorrelation_nonneg {c₁ c₂ : ℝ} (a₁ : ContDiffBump c₁) (a₂ : ContDiffBump c₂)
    (τ : ℝ) : 0 ≤ timeCorrelation a₁ a₂ τ :=
  integral_nonneg fun _ => mul_nonneg a₁.nonneg a₂.nonneg

theorem timeCorrelation_eq_zero_of_far {c₁ c₂ : ℝ} (a₁ : ContDiffBump c₁)
    (a₂ : ContDiffBump c₂) {τ : ℝ} (hτ : a₁.rOut + a₂.rOut ≤ |τ - (c₂ - c₁)|) :
    timeCorrelation a₁ a₂ τ = 0 := by
  unfold timeCorrelation
  apply integral_eq_zero_of_ae
  filter_upwards with s
  change a₁ (-s) * a₂ (τ - s) = 0
  by_contra hne
  have h1 : (-s) ∈ Function.support a₁ := left_ne_zero_of_mul hne
  have h2 : (τ - s) ∈ Function.support a₂ := right_ne_zero_of_mul hne
  rw [a₁.support_eq, Metric.mem_ball, Real.dist_eq] at h1
  rw [a₂.support_eq, Metric.mem_ball, Real.dist_eq] at h2
  have hlt : |τ - (c₂ - c₁)| < a₁.rOut + a₂.rOut := by
    calc |τ - (c₂ - c₁)| = |(τ - s - c₂) - (-s - c₁)| := by ring_nf
      _ ≤ |τ - s - c₂| + |-s - c₁| := abs_sub _ _
      _ < a₁.rOut + a₂.rOut := by linarith
  linarith

theorem timeCorrelation_pos {c₁ c₂ : ℝ} (a₁ : ContDiffBump c₁) (a₂ : ContDiffBump c₂) :
    0 < timeCorrelation a₁ a₂ (c₂ - c₁) := by
  unfold timeCorrelation
  have hcont : Continuous (fun s : ℝ => a₁ (-s) * a₂ ((c₂ - c₁) - s)) :=
    (a₁.continuous.comp continuous_neg).mul
      (a₂.continuous.comp (continuous_const.sub continuous_id))
  have hcs : HasCompactSupport (fun s : ℝ => a₁ (-s) * a₂ ((c₂ - c₁) - s)) :=
    (a₁.hasCompactSupport.comp_homeomorph (Homeomorph.neg ℝ)).mul_right
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := -c₁) hcs
    (fun s => mul_nonneg a₁.nonneg a₂.nonneg) ?_
  have h1 : a₁ (-(-c₁)) = 1 := by
    rw [neg_neg]; exact a₁.one_of_mem_closedBall (Metric.mem_closedBall_self a₁.rIn_pos.le)
  have h2 : a₂ ((c₂ - c₁) - (-c₁)) = 1 := by
    rw [show (c₂ - c₁) - (-c₁) = c₂ by ring]
    exact a₂.one_of_mem_closedBall (Metric.mem_closedBall_self a₂.rIn_pos.le)
  simp only [h1, h2, mul_one]
  exact one_ne_zero

theorem spatialCorrelation_bump_pos (b : ContDiffBump (0 : Momentum)) :
    0 < spatialCorrelation (bumpSchwartz b) (bumpSchwartz b) 0 := by
  rw [spatialCorrelation_apply]
  have hcont : Continuous (fun y : Momentum => bumpSchwartz b (-y) * bumpSchwartz b (0 - y)) :=
    (b.continuous.comp continuous_neg).mul (b.continuous.comp (continuous_const.sub continuous_id))
  have hcs : HasCompactSupport
      (fun y : Momentum => bumpSchwartz b (-y) * bumpSchwartz b (0 - y)) :=
    (b.hasCompactSupport.comp_homeomorph (Homeomorph.neg Momentum)).mul_right
  refine hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0) hcs
    (fun y => mul_nonneg b.nonneg b.nonneg) ?_
  have h1 : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
  simp [h1]

theorem support_productFn_subset (a : ℝ → ℝ) (b : Momentum → ℝ) :
    Function.support (productFn a b) ⊆
      (fun x => (massShellCoordinates x).1) ⁻¹' Function.support a :=
  fun _ hx => left_ne_zero_of_mul hx

theorem tsupport_productFn_subset (a : ℝ → ℝ) (b : Momentum → ℝ) :
    tsupport (productFn a b) ⊆ (fun x => (massShellCoordinates x).1) ⁻¹' tsupport a := by
  refine closure_minimal (fun x hx => subset_tsupport a (left_ne_zero_of_mul hx)) ?_
  exact (isClosed_tsupport a).preimage (continuous_fst.comp massShellCoordinates.continuous)

def spaceBump : ContDiffBump (0 : Momentum) := ⟨1, 2, one_pos, one_lt_two⟩

def spaceTest : SpatialSchwartz := bumpSchwartz spaceBump

theorem hasCompactSupport_spaceTest : HasCompactSupport (spaceTest : Momentum → ℝ) :=
  spaceBump.hasCompactSupport

def spaceAutocorrelation : SpatialSchwartz := spatialCorrelation spaceTest spaceTest

theorem spaceAutocorrelation_pos : 0 < spaceAutocorrelation 0 :=
  spatialCorrelation_bump_pos spaceBump

theorem not_forall_exists_timeKernel_pos (m : ℝ) (hm : 0 < m) :
    ¬ ∀ h : SpatialSchwartz,
      ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ τ ∈ Ioo 0 s₀, 0 < timeKernel m hm τ h := by
  intro hall
  obtain ⟨s₁, hs₁, hpos⟩ := hall (-spaceAutocorrelation)
  obtain ⟨s₂, hs₂, hneg⟩ := exists_timeKernel_neg m hm (-spaceAutocorrelation)
    (by simpa using spaceAutocorrelation_pos)
  have hmin : 0 < min s₁ s₂ := lt_min hs₁ hs₂
  have h1 : min s₁ s₂ / 2 ∈ Ioo 0 s₁ :=
    ⟨half_pos hmin, by linarith [min_le_left s₁ s₂]⟩
  have h2 : min s₁ s₂ / 2 ∈ Ioo 0 s₂ :=
    ⟨half_pos hmin, by linarith [min_le_right s₁ s₂]⟩
  exact lt_asymm (hpos _ h1) (hneg _ h2)

def earlyBump {s₀ : ℝ} (hs₀ : 0 < s₀) : ContDiffBump (0 : ℝ) :=
  ⟨s₀ / 16, s₀ / 8, by positivity, by linarith⟩

def lateBump {s₀ : ℝ} (hs₀ : 0 < s₀) : ContDiffBump (s₀ / 2) :=
  ⟨s₀ / 16, s₀ / 8, by positivity, by linarith⟩

def earlyTest {s₀ : ℝ} (hs₀ : 0 < s₀) : SchwartzSpace4 :=
  productTest (bumpSchwartz (earlyBump hs₀)) spaceTest
    (hasCompactSupport_bumpSchwartz _) hasCompactSupport_spaceTest

def lateTest {s₀ : ℝ} (hs₀ : 0 < s₀) : SchwartzSpace4 :=
  productTest (bumpSchwartz (lateBump hs₀)) spaceTest
    (hasCompactSupport_bumpSchwartz _) hasCompactSupport_spaceTest

theorem earlyTest_apply {s₀ : ℝ} (hs₀ : 0 < s₀) (x : Position) :
    earlyTest hs₀ x = earlyBump hs₀ (massShellCoordinates x).1 *
      spaceBump (massShellCoordinates x).2 := rfl

theorem lateTest_apply {s₀ : ℝ} (hs₀ : 0 < s₀) (x : Position) :
    lateTest hs₀ x = lateBump hs₀ (massShellCoordinates x).1 *
      spaceBump (massShellCoordinates x).2 := rfl

def pairTimeCorrelation {s₀ : ℝ} (hs₀ : 0 < s₀) : ℝ → ℝ :=
  timeCorrelation (earlyBump hs₀) (lateBump hs₀)

theorem pairTimeCorrelation_support {s₀ : ℝ} (hs₀ : 0 < s₀) {τ : ℝ}
    (hτ : pairTimeCorrelation hs₀ τ ≠ 0) : τ ∈ Ioo (s₀ / 4) (3 * s₀ / 4) := by
  by_contra hout
  apply hτ
  apply timeCorrelation_eq_zero_of_far
  change s₀ / 8 + s₀ / 8 ≤ |τ - (s₀ / 2 - 0)|
  rw [sub_zero]
  rcases not_and_or.1 (show ¬ (s₀ / 4 < τ ∧ τ < 3 * s₀ / 4) from hout) with h | h
  · rw [abs_of_nonpos (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

theorem pairTimeCorrelation_center_pos {s₀ : ℝ} (hs₀ : 0 < s₀) :
    0 < pairTimeCorrelation hs₀ (s₀ / 2) := by
  have h := timeCorrelation_pos (earlyBump hs₀) (lateBump hs₀)
  rwa [sub_zero] at h

theorem distribution_correlation_pair (m : ℝ) (hm : 0 < m) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    distribution m hm (correlation (earlyTest hs₀) (lateTest hs₀)) =
      ∫ τ, pairTimeCorrelation hs₀ τ * timeKernel m hm τ spaceAutocorrelation :=
  distribution_correlation_productTest m hm _ _ _ _ _ _ _ _

theorem continuous_pairTimeCorrelation {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Continuous (pairTimeCorrelation hs₀) := by
  have heq : pairTimeCorrelation hs₀ = fun τ =>
      correlation (earlyTest hs₀) (lateTest hs₀) (massShellCoordinates.symm (τ, 0)) /
        spaceAutocorrelation 0 := by
    funext τ
    have h := correlation_productTest (bumpSchwartz (earlyBump hs₀))
      (bumpSchwartz (lateBump hs₀)) spaceTest spaceTest (hasCompactSupport_bumpSchwartz _)
      (hasCompactSupport_bumpSchwartz _) hasCompactSupport_spaceTest hasCompactSupport_spaceTest
      τ 0
    change correlation (earlyTest hs₀) (lateTest hs₀) (massShellCoordinates.symm (τ, 0)) =
      pairTimeCorrelation hs₀ τ * spaceAutocorrelation 0 at h
    rw [h, mul_div_assoc, div_self spaceAutocorrelation_pos.ne', mul_one]
  rw [heq]
  exact ((correlation (earlyTest hs₀) (lateTest hs₀)).continuous.comp
    (massShellCoordinates.symm.continuous.comp
      (continuous_id.prodMk continuous_const))).div_const _

theorem im_inner_pos_of_window (m : ℝ) (hm : 0 < m) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hK : ∀ τ ∈ Ioo 0 s₀, 0 < timeKernel m hm τ spaceAutocorrelation) :
    0 < (@inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm (earlyTest hs₀))
      (massShellRestriction m hm (lateTest hs₀))).im := by
  have hdist := distribution_correlation m hm (earlyTest hs₀) (lateTest hs₀)
  rw [distribution_correlation_pair] at hdist
  set A := pairTimeCorrelation hs₀ with hAdef
  have hAc : HasCompactSupport A := by
    refine HasCompactSupport.intro (isCompact_Icc (a := s₀ / 4) (b := 3 * s₀ / 4)) ?_
    intro τ hτ
    by_contra h
    exact hτ (Ioo_subset_Icc_self (pairTimeCorrelation_support hs₀ h))
  have hpos : 0 < ∫ τ, A τ * timeKernel m hm τ spaceAutocorrelation := by
    refine ((continuous_pairTimeCorrelation hs₀).mul
      (continuous_timeKernel_apply m hm spaceAutocorrelation)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
        (x := s₀ / 2) hAc.mul_right ?_ ?_
    · intro τ
      by_cases h : A τ = 0
      · simp [h]
      · have hτ := pairTimeCorrelation_support hs₀ h
        exact mul_nonneg (timeCorrelation_nonneg _ _ τ)
          (hK τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).le
    · exact (mul_pos (pairTimeCorrelation_center_pos hs₀)
        (hK (s₀ / 2) ⟨by linarith, by linarith⟩)).ne'
  linarith

theorem im_inner_swap_neg_of_window (m : ℝ) (hm : 0 < m) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hK : ∀ τ ∈ Ioo 0 s₀, 0 < timeKernel m hm τ spaceAutocorrelation) :
    (@inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm (lateTest hs₀))
      (massShellRestriction m hm (earlyTest hs₀))).im < 0 := by
  have h := im_inner_pos_of_window m hm hs₀ hK
  have hc : @inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm (lateTest hs₀)) (massShellRestriction m hm (earlyTest hs₀)) =
      starRingEnd ℂ (@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm (earlyTest hs₀)) (massShellRestriction m hm (lateTest hs₀))) :=
    (inner_conj_symm (𝕜 := ℂ) (massShellRestriction m hm (lateTest hs₀))
      (massShellRestriction m hm (earlyTest hs₀))).symm
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

theorem disjoint_tsupport_pair {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Disjoint (tsupport (earlyTest hs₀ : Position → ℝ))
      (tsupport (lateTest hs₀ : Position → ℝ)) := by
  rw [Set.disjoint_left]
  intro x hx hy
  have hx' := tsupport_productFn_subset (earlyBump hs₀) spaceBump hx
  have hy' := tsupport_productFn_subset (lateBump hs₀) spaceBump hy
  simp only [Set.mem_preimage, ContDiffBump.tsupport_eq, Metric.mem_closedBall,
    Real.dist_eq] at hx' hy'
  change |(massShellCoordinates x).1 - 0| ≤ s₀ / 8 at hx'
  change |(massShellCoordinates x).1 - s₀ / 2| ≤ s₀ / 8 at hy'
  rw [abs_le] at hx' hy'
  linarith [hx'.2, hy'.1]

theorem time_lt_of_pair {s₀ : ℝ} (hs₀ : 0 < s₀) (x y : Position)
    (hx : earlyTest hs₀ x ≠ 0) (hy : lateTest hs₀ y ≠ 0) : x 0 < y 0 := by
  have hx' := support_productFn_subset (earlyBump hs₀) spaceBump hx
  have hy' := support_productFn_subset (lateBump hs₀) spaceBump hy
  simp only [Set.mem_preimage, ContDiffBump.support_eq, Metric.mem_ball,
    Real.dist_eq] at hx' hy'
  change |x 0 - 0| < s₀ / 8 at hx'
  change |y 0 - s₀ / 2| < s₀ / 8 at hy'
  rw [abs_lt] at hx' hy'
  linarith [hx'.2, hy'.1]

theorem exists_timelike_pair {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ x y : Position, earlyTest hs₀ x ≠ 0 ∧ lateTest hs₀ y ≠ 0 ∧
      lorentzInner (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp x - WithLp.ofLp y) < 0 := by
  refine ⟨massShellCoordinates.symm (0, 0), massShellCoordinates.symm (s₀ / 2, 0), ?_, ?_, ?_⟩
  · rw [earlyTest_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [(earlyBump hs₀).one_of_mem_closedBall (Metric.mem_closedBall_self (by
        change (0 : ℝ) ≤ s₀ / 16; positivity)),
      spaceBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    norm_num
  · rw [lateTest_apply, ContinuousLinearEquiv.apply_symm_apply]
    rw [(lateBump hs₀).one_of_mem_closedBall (Metric.mem_closedBall_self (by
        change (0 : ℝ) ≤ s₀ / 16; positivity)),
      spaceBump.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)]
    norm_num
  · have hv : WithLp.ofLp (massShellCoordinates.symm ((0 : ℝ), (0 : Momentum))) -
        WithLp.ofLp (massShellCoordinates.symm (s₀ / 2, (0 : Momentum))) =
        (Fin.cons (-(s₀ / 2)) 0 : Fin 4 → ℝ) := by
      ext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change (0 : ℝ) - s₀ / 2 = -(s₀ / 2)
        ring
      · change (0 : ℝ) - 0 = 0
        ring
    rw [hv]
    simp [lorentzInner, minkowskiMetric, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_succ]
    positivity

theorem exists_disjoint_timelike_noncommuting (m : ℝ) (hm : 0 < m) :
    ∃ f g : SchwartzSpace4,
      HasCompactSupport (f : Position → ℝ) ∧ HasCompactSupport (g : Position → ℝ) ∧
      Disjoint (tsupport (f : Position → ℝ)) (tsupport (g : Position → ℝ)) ∧
      (∀ x y : Position, f x ≠ 0 → g y ≠ 0 → x 0 < y 0) ∧
      (∃ x y : Position, f x ≠ 0 ∧ g y ≠ 0 ∧
        lorentzInner (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp x - WithLp.ofLp y) < 0) ∧
      0 < (@inner ℂ (OneParticleSpace m hm) _
        (massShellRestriction m hm f) (massShellRestriction m hm g)).im ∧
      ¬ ∀ Ψ ∈ scalarFPDomain m hm,
        segalFieldFn m hm f (segalFieldFn m hm g Ψ) =
          segalFieldFn m hm g (segalFieldFn m hm f Ψ) := by
  obtain ⟨s₀, hs₀, hK⟩ := exists_timeKernel_pos m hm spaceAutocorrelation
    spaceAutocorrelation_pos
  have him := im_inner_pos_of_window m hm hs₀ hK
  refine ⟨earlyTest hs₀, lateTest hs₀,
    hasCompactSupport_productFn (earlyBump hs₀).hasCompactSupport spaceBump.hasCompactSupport,
    hasCompactSupport_productFn (lateBump hs₀).hasCompactSupport spaceBump.hasCompactSupport,
    disjoint_tsupport_pair hs₀, time_lt_of_pair hs₀, exists_timelike_pair hs₀, him, ?_⟩
  rw [segalFieldFn_commute_iff_im_inner_eq_zero]
  exact him.ne'

theorem freeScalar_noncommuting_of_disjoint_timelike (m : ℝ) (hm : 0 < m) :
    ∃ f g : SchwartzSpace4,
      Disjoint (Function.support (f : Position → ℝ)) (Function.support (g : Position → ℝ)) ∧
      ¬ ∀ Ψ ∈ scalarFPDomain m hm,
        segalFieldFn m hm f (segalFieldFn m hm g Ψ) =
          segalFieldFn m hm g (segalFieldFn m hm f Ψ) := by
  obtain ⟨f, g, -, -, hdisj, -, -, -, hnc⟩ := exists_disjoint_timelike_noncommuting m hm
  exact ⟨f, g, hdisj.mono (subset_tsupport _) (subset_tsupport _), hnc⟩

theorem not_forall_disjoint_support_commute (m : ℝ) (hm : 0 < m) :
    ¬ ∀ f g : SchwartzSpace4,
      Disjoint (Function.support (f : Position → ℝ)) (Function.support (g : Position → ℝ)) →
      ∀ Ψ ∈ scalarFPDomain m hm,
        segalFieldFn m hm f (segalFieldFn m hm g Ψ) =
          segalFieldFn m hm g (segalFieldFn m hm f Ψ) := by
  intro h
  obtain ⟨f, g, hdisj, hnc⟩ := freeScalar_noncommuting_of_disjoint_timelike m hm
  exact hnc (h f g hdisj)

theorem exists_disjoint_commutator_eq_pos_smul (m : ℝ) (hm : 0 < m) :
    ∃ f g : SchwartzSpace4,
      Disjoint (tsupport (f : Position → ℝ)) (tsupport (g : Position → ℝ)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ Ψ ∈ scalarFPDomain m hm,
        segalFieldFn m hm f (segalFieldFn m hm g Ψ) -
          segalFieldFn m hm g (segalFieldFn m hm f Ψ) =
        ((2 : ℂ) * Complex.I * (c : ℂ)) • Ψ := by
  obtain ⟨f, g, -, -, hdisj, -, -, him, -⟩ := exists_disjoint_timelike_noncommuting m hm
  exact ⟨f, g, hdisj, _, him, fun Ψ hΨ => segalFieldFn_commutator_eq_two_I_im_smul m hm f g hΨ⟩

example : ∃ f g : SchwartzSpace4,
    Disjoint (Function.support (f : Position → ℝ)) (Function.support (g : Position → ℝ)) ∧
    ¬ ∀ Ψ ∈ scalarFPDomain 1 one_pos,
      segalFieldFn 1 one_pos f (segalFieldFn 1 one_pos g Ψ) =
        segalFieldFn 1 one_pos g (segalFieldFn 1 one_pos f Ψ) :=
  freeScalar_noncommuting_of_disjoint_timelike 1 one_pos

example : 0 < spaceAutocorrelation 0 := spaceAutocorrelation_pos

example : ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ τ ∈ Ioo 0 s₀, 0 < timeKernel 2 two_pos τ spaceAutocorrelation :=
  exists_timeKernel_pos 2 two_pos spaceAutocorrelation spaceAutocorrelation_pos

example (m : ℝ) (hm : 0 < m) :
    ¬ HasDerivAt (fun t : ℝ => timeKernel m hm t spaceAutocorrelation)
      (-(2 * Real.pi * spaceAutocorrelation 0)) 0 := by
  intro hd
  have heq := hd.unique (hasDerivAt_timeKernel_zero m hm spaceAutocorrelation)
  nlinarith [mul_pos Real.pi_pos spaceAutocorrelation_pos]

example : ¬ ∀ h : SpatialSchwartz,
    ∃ s₀ : ℝ, 0 < s₀ ∧ ∀ τ ∈ Ioo 0 s₀, 0 < timeKernel 1 one_pos τ h :=
  not_forall_exists_timeKernel_pos 1 one_pos

example : Disjoint (tsupport (earlyTest one_pos : Position → ℝ))
    (tsupport (lateTest one_pos : Position → ℝ)) :=
  disjoint_tsupport_pair one_pos

example (m : ℝ) (hm : 0 < m) (f : SchwartzSpace4) :
    (@inner ℂ (OneParticleSpace m hm) _
      (massShellRestriction m hm f) (massShellRestriction m hm f)).im = 0 := by
  rw [← segalFieldFn_commute_iff_im_inner_eq_zero]
  intro Ψ _
  rfl

example (m : ℝ) (hm : 0 < m) : ∃ f g : SchwartzSpace4,
    Disjoint (Function.support (f : Position → ℝ)) (Function.support (g : Position → ℝ)) ∧
    ¬ ∀ x y : Position, f x ≠ 0 → g y ≠ 0 →
      lorentzInner (WithLp.ofLp x - WithLp.ofLp y) (WithLp.ofLp x - WithLp.ofLp y) > 0 := by
  obtain ⟨f, g, -, -, hdisj, -, -, him, -⟩ := exists_disjoint_timelike_noncommuting m hm
  exact ⟨f, g, hdisj.mono (subset_tsupport _) (subset_tsupport _), fun hsep =>
    him.ne' (im_massShell_inner_eq_zero_of_spacelike m hm f g hsep)⟩

assert_pure_kernel spatialCorrelation
assert_pure_kernel spatialCorrelation_apply
assert_pure_kernel productTest
assert_pure_kernel correlation_productTest
assert_pure_kernel spatialSlice_correlation_productTest
assert_pure_kernel distribution_correlation_productTest
assert_pure_kernel exists_timeKernel_pos
assert_pure_kernel exists_timeKernel_neg
assert_pure_kernel not_forall_exists_timeKernel_pos
assert_pure_kernel continuous_timeKernel_apply
assert_pure_kernel timeCorrelation_nonneg
assert_pure_kernel timeCorrelation_eq_zero_of_far
assert_pure_kernel timeCorrelation_pos
assert_pure_kernel spatialCorrelation_bump_pos
assert_pure_kernel tsupport_productFn_subset
assert_pure_kernel spaceAutocorrelation_pos
assert_pure_kernel pairTimeCorrelation_support
assert_pure_kernel pairTimeCorrelation_center_pos
assert_pure_kernel distribution_correlation_pair
assert_pure_kernel continuous_pairTimeCorrelation
assert_pure_kernel im_inner_pos_of_window
assert_pure_kernel im_inner_swap_neg_of_window
assert_pure_kernel disjoint_tsupport_pair
assert_pure_kernel time_lt_of_pair
assert_pure_kernel exists_timelike_pair
assert_pure_kernel exists_disjoint_timelike_noncommuting
assert_pure_kernel freeScalar_noncommuting_of_disjoint_timelike
assert_pure_kernel not_forall_disjoint_support_commute
assert_pure_kernel exists_disjoint_commutator_eq_pos_smul

end PhysProof.FreeScalarTimelikeNoncommutation
