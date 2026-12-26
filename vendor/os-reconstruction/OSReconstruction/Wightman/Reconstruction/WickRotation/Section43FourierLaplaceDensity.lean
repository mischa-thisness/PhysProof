/- Modified for PhysProof, 2026-12-26, from https://github.com/xiyin137/OSreconstruction commit cf0904e34a7c:
ported to Lean 4.37.0, unused declarations removed, some statements changed; see CHANGES.md. -/
/- Modified for source distribution, 2026-09-10: unused declarations/imports
and development comments removed; retained mathematical statements unchanged. -/
module

public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceCompactDifferentiation
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceTransform
public import OSReconstruction.SCV.PaleyWiener
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Algebra
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral
public import OSReconstruction.SchwartzSeminormCompat
public import OSReconstruction.Wightman.Reconstruction.WickRotation.Section43FourierLaplaceWitness

@[expose] public section

noncomputable section

open scoped Topology FourierTransform BoundedContinuousFunction
open Set MeasureTheory Filter

namespace OSReconstruction

/-- Compact Schwartz source on the strict positive half-line.  The strict
support condition is the one-dimensional analogue of compact support inside
`OrderedPositiveTimeRegion`. -/
structure Section43CompactPositiveTimeSource1D where
  f : SchwartzMap ℝ ℂ
  positive :
    tsupport (f : ℝ → ℂ) ⊆ Set.Ioi (0 : ℝ)
  compact : HasCompactSupport (f : ℝ → ℂ)

/-- The raw one-sided Laplace scalar associated to a compact strict-positive
source. -/
noncomputable def section43OneSidedLaplaceRaw
    (g : Section43CompactPositiveTimeSource1D) (σ : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-(t : ℂ) * (σ : ℂ)) * g.f t

/-- The candidate for the `r`-th real derivative of the compact one-sided
Laplace transform.  Compact source support makes this integral meaningful for
every real `σ`, including the cutoff transition strip. -/
noncomputable def section43OneSidedLaplaceRawDerivCandidate
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ) (σ : ℝ) : ℂ :=
  ∫ t : ℝ,
    ((-t : ℂ) ^ r *
      Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t

@[simp] theorem section43OneSidedLaplaceRawDerivCandidate_zero
    (g : Section43CompactPositiveTimeSource1D) (σ : ℝ) :
    section43OneSidedLaplaceRawDerivCandidate g 0 σ =
      section43OneSidedLaplaceRaw g σ := by
  unfold section43OneSidedLaplaceRawDerivCandidate section43OneSidedLaplaceRaw
  simp

theorem section43OneSidedLaplaceRawDerivCandidate_integrable
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ) (σ : ℝ) :
    Integrable
      (fun t : ℝ =>
        ((-t : ℂ) ^ r *
          Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t) := by
  have hcont :
      Continuous
        (fun t : ℝ =>
          ((-t : ℂ) ^ r *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t) := by
    continuity
  have hcomp :
      HasCompactSupport
        (fun t : ℝ =>
          ((-t : ℂ) ^ r *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t) := by
    rw [HasCompactSupport]
    exact g.compact.of_isClosed_subset
      (isClosed_tsupport _)
      (by
        simpa only [Pi.mul_apply] using
          (tsupport_mul_subset_right
            (f := fun t : ℝ =>
              (-t : ℂ) ^ r * Complex.exp (-(t : ℂ) * (σ : ℂ)))
            (g := (g.f : ℝ → ℂ))))
  exact hcont.integrable_of_hasCompactSupport hcomp

theorem section43OneSidedLaplaceRawDerivKernel_hasDerivAt
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ) (t σ : ℝ) :
    HasDerivAt
      (fun σ : ℝ =>
        ((-t : ℂ) ^ r *
          Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
      (((-t : ℂ) ^ (r + 1) *
        Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
      σ := by
  have hexp :
      HasDerivAt
        (fun σ : ℝ => Complex.exp (-(t : ℂ) * (σ : ℂ)))
        (-(t : ℂ) * Complex.exp (-(t : ℂ) * (σ : ℂ))) σ := by
    have hlin :
        HasDerivAt (fun σ : ℝ => -(t : ℂ) * (σ : ℂ)) (-(t : ℂ)) σ := by
      simpa [neg_mul] using
        (Complex.ofRealCLM.hasDerivAt (x := σ)).const_mul (-(t : ℂ))
    simpa [mul_comm, mul_left_comm, mul_assoc] using hlin.cexp
  have h := (hexp.const_mul ((-t : ℂ) ^ r)).mul_const (g.f t)
  simpa only [pow_succ, mul_assoc] using h

theorem Section43CompactPositiveTimeSource1D.pos_of_ne_zero
    (g : Section43CompactPositiveTimeSource1D)
    {t : ℝ} (ht : g.f t ≠ 0) :
    0 < t :=
  g.positive (subset_tsupport _ ht)

theorem Section43CompactPositiveTimeSource1D.eq_zero_of_not_pos
    (g : Section43CompactPositiveTimeSource1D)
    {t : ℝ} (ht : ¬ 0 < t) :
    g.f t = 0 := by
  by_contra hne
  exact ht (g.pos_of_ne_zero hne)

theorem section43SmoothCutoff_complex_iteratedFDeriv_support_subset_Ici_neg_one :
    ∀ r : ℕ, ∀ σ : ℝ,
      iteratedFDeriv ℝ r (fun σ : ℝ => (SCV.smoothCutoff σ : ℂ)) σ ≠ 0 →
        σ ∈ Set.Ici (-1 : ℝ) := by
  intro r σ hne
  by_contra hσ_mem
  have hσ_lt : σ < -1 := by
    simpa [Set.mem_Ici, not_le] using hσ_mem
  have hEqNeg : Set.EqOn (fun ξ : ℝ => (SCV.smoothCutoff ξ : ℂ))
      (fun _ => 0) (Set.Iio (-1 : ℝ)) := by
    intro ξ hξ
    show (SCV.smoothCutoff ξ : ℂ) = 0
    exact_mod_cast SCV.smoothCutoff_zero_of_le_neg_one (le_of_lt hξ)
  have hDerivNeg : Set.EqOn
      (iteratedDeriv r (fun ξ : ℝ => (SCV.smoothCutoff ξ : ℂ)))
      (fun _ => 0) (Set.Iio (-1 : ℝ)) :=
    hEqNeg.iteratedDeriv_of_isOpen isOpen_Iio r |>.trans
      (by intro x _; simp)
  have hderiv_zero :
      iteratedDeriv r (fun ξ : ℝ => (SCV.smoothCutoff ξ : ℂ)) σ = 0 :=
    hDerivNeg (Set.mem_Iio.mpr hσ_lt)
  have hF_zero :
      iteratedFDeriv ℝ r (fun σ : ℝ => (SCV.smoothCutoff σ : ℂ)) σ = 0 := by
    apply norm_eq_zero.mp
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hderiv_zero, norm_zero]
  exact hne hF_zero

noncomputable def section43OneSidedLaplaceCutoffFun
    (g : Section43CompactPositiveTimeSource1D) (σ : ℝ) : ℂ :=
  (SCV.smoothCutoff σ : ℂ) * section43OneSidedLaplaceRaw g σ

/-- Compact support inside the strict positive half-line is uniformly separated
from the boundary. -/
theorem exists_positive_margin_of_compact_tsupport_subset_Ioi
    (g : SchwartzMap ℝ ℂ)
    (hg_pos : tsupport (g : ℝ → ℂ) ⊆ Set.Ioi (0 : ℝ))
    (hg_compact : HasCompactSupport (g : ℝ → ℂ)) :
    ∃ δ > 0, tsupport (g : ℝ → ℂ) ⊆ Set.Ici δ := by
  classical
  let K : Set ℝ := tsupport (g : ℝ → ℂ)
  have hK_compact : IsCompact K := by
    simpa [K, HasCompactSupport] using hg_compact
  by_cases hne : K.Nonempty
  · obtain ⟨x0, hx0, hx0_min⟩ :=
      hK_compact.exists_isMinOn hne continuous_id.continuousOn
    have hx0_pos : 0 < x0 := hg_pos hx0
    refine ⟨x0 / 2, by linarith, ?_⟩
    intro x hx
    have hle : x0 ≤ x := isMinOn_iff.mp hx0_min x hx
    exact Set.mem_Ici.mpr (by linarith)
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, hx⟩)

theorem exists_Icc_bounds_of_compact_tsupport_subset_Ici
    (g : SchwartzMap ℝ ℂ)
    {δ : ℝ}
    (hδ : tsupport (g : ℝ → ℂ) ⊆ Set.Ici δ)
    (hg_compact : HasCompactSupport (g : ℝ → ℂ)) :
    ∃ R, δ ≤ R ∧ tsupport (g : ℝ → ℂ) ⊆ Set.Icc δ R := by
  classical
  let K : Set ℝ := tsupport (g : ℝ → ℂ)
  have hK_compact : IsCompact K := by
    simpa [K, HasCompactSupport] using hg_compact
  by_cases hne : K.Nonempty
  · obtain ⟨x0, hx0, hx0_max⟩ :=
      hK_compact.exists_isMaxOn hne continuous_id.continuousOn
    have hδx0 : δ ≤ x0 := hδ hx0
    refine ⟨x0, hδx0, ?_⟩
    intro x hx
    exact Set.mem_Icc.mpr ⟨hδ hx, isMaxOn_iff.mp hx0_max x hx⟩
  · refine ⟨δ, le_rfl, ?_⟩
    intro x hx
    exact False.elim (hne ⟨x, hx⟩)

theorem exists_positive_Icc_bounds_of_compactPositiveTimeSource
    (g : Section43CompactPositiveTimeSource1D) :
    ∃ δ R, 0 < δ ∧ δ ≤ R ∧
      tsupport (g.f : ℝ → ℂ) ⊆ Set.Icc δ R := by
  rcases exists_positive_margin_of_compact_tsupport_subset_Ioi
      g.f g.positive g.compact with
    ⟨δ, hδ_pos, hδ_supp⟩
  rcases exists_Icc_bounds_of_compact_tsupport_subset_Ici
      (g := g.f) hδ_supp g.compact with
    ⟨R, hδR, hR⟩
  exact ⟨δ, R, hδ_pos, hδR, hR⟩

theorem section43OneSidedLaplaceRawDerivCandidate_hasDerivAt
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ) (σ₀ : ℝ) :
    HasDerivAt
      (section43OneSidedLaplaceRawDerivCandidate g r)
      (section43OneSidedLaplaceRawDerivCandidate g (r + 1) σ₀)
      σ₀ := by
  classical
  rcases exists_positive_Icc_bounds_of_compactPositiveTimeSource g with
    ⟨δ, R, hδ_pos, hδR, hsupp⟩
  let B : ℝ :=
    (max |δ| |R|) ^ (r + 1) * Real.exp (R * (|σ₀| + 1))
  let bound : ℝ → ℝ := fun t => B * ‖g.f t‖
  have hR_pos : 0 < R := lt_of_lt_of_le hδ_pos hδR
  have hs : Metric.closedBall σ₀ (1 : ℝ) ∈ 𝓝 σ₀ :=
    Metric.closedBall_mem_nhds σ₀ zero_lt_one
  have hF_meas :
      ∀ᶠ σ : ℝ in 𝓝 σ₀,
        AEStronglyMeasurable
          (fun t : ℝ =>
            ((-t : ℂ) ^ r *
              Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
          (volume : Measure ℝ) := by
    filter_upwards with σ
    exact (section43OneSidedLaplaceRawDerivCandidate_integrable g r σ).aestronglyMeasurable
  have hF_int :
      Integrable
        (fun t : ℝ =>
          ((-t : ℂ) ^ r *
            Complex.exp (-(t : ℂ) * (σ₀ : ℂ))) * g.f t) :=
    section43OneSidedLaplaceRawDerivCandidate_integrable g r σ₀
  have hF'_meas :
      AEStronglyMeasurable
        (fun t : ℝ =>
          ((-t : ℂ) ^ (r + 1) *
            Complex.exp (-(t : ℂ) * (σ₀ : ℂ))) * g.f t)
        (volume : Measure ℝ) :=
    (section43OneSidedLaplaceRawDerivCandidate_integrable g (r + 1) σ₀).aestronglyMeasurable
  have hbound_int : Integrable bound volume := by
    dsimp [bound]
    exact g.f.integrable.norm.const_mul B
  have h_bound :
      ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), ∀ σ ∈ Metric.closedBall σ₀ (1 : ℝ),
        ‖((-t : ℂ) ^ (r + 1) *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t‖ ≤ bound t := by
    filter_upwards with t σ hσ
    by_cases htzero : g.f t = 0
    · simp [bound, htzero]
    · have ht_supp : t ∈ tsupport (g.f : ℝ → ℂ) :=
        subset_tsupport _ htzero
      have htIcc : t ∈ Set.Icc δ R := hsupp ht_supp
      have htδ : δ ≤ t := htIcc.1
      have htR : t ≤ R := htIcc.2
      have ht_nonneg : 0 ≤ t := le_trans (le_of_lt hδ_pos) htδ
      have hσ_dist : dist σ σ₀ ≤ (1 : ℝ) := by
        simpa [Metric.mem_closedBall] using hσ
      have hσ_abs : |σ| ≤ |σ₀| + 1 := by
        have hsub : |σ - σ₀| ≤ (1 : ℝ) := by
          simpa [Real.dist_eq] using hσ_dist
        calc
          |σ| = |(σ - σ₀) + σ₀| := by ring_nf
          _ ≤ |σ - σ₀| + |σ₀| := abs_add_le _ _
          _ ≤ |σ₀| + 1 := by linarith
      have ht_abs_le : |t| ≤ max |δ| |R| := by
        rw [abs_of_nonneg ht_nonneg]
        exact htR.trans ((le_abs_self R).trans (le_max_right |δ| |R|))
      have hexp_re :
          (-(t : ℂ) * (σ : ℂ)).re ≤ R * (|σ₀| + 1) := by
        have hre : (-(t : ℂ) * (σ : ℂ)).re = -(t * σ) := by
          simp [Complex.mul_re]
        rw [hre]
        have h_abs_mul : |t * σ| ≤ R * (|σ₀| + 1) := by
          calc
            |t * σ| = |t| * |σ| := abs_mul t σ
            _ ≤ R * (|σ₀| + 1) := by
              rw [abs_of_nonneg ht_nonneg]
              exact mul_le_mul htR hσ_abs (abs_nonneg σ) (le_of_lt hR_pos)
        exact (neg_le_abs (t * σ)).trans h_abs_mul
      calc
        ‖((-t : ℂ) ^ (r + 1) *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t‖
            = ‖(-t : ℂ) ^ (r + 1)‖ *
                ‖Complex.exp (-(t : ℂ) * (σ : ℂ))‖ * ‖g.f t‖ := by
              rw [norm_mul, norm_mul]
        _ = |t| ^ (r + 1) *
                Real.exp ((-(t : ℂ) * (σ : ℂ)).re) * ‖g.f t‖ := by
              rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs,
                Complex.norm_exp]
        _ ≤ (max |δ| |R|) ^ (r + 1) *
                Real.exp (R * (|σ₀| + 1)) * ‖g.f t‖ := by
              gcongr
        _ = bound t := by
              rfl
  have h_diff :
      ∀ᵐ (t : ℝ) ∂(volume : Measure ℝ), ∀ σ ∈ Metric.closedBall σ₀ (1 : ℝ),
        HasDerivAt
          (fun σ : ℝ =>
            ((-t : ℂ) ^ r *
              Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
          (((-t : ℂ) ^ (r + 1) *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
          σ := by
    filter_upwards with t σ _hσ
    exact section43OneSidedLaplaceRawDerivKernel_hasDerivAt g r t σ
  have hmain :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume)
      (F := fun (σ : ℝ) (t : ℝ) =>
        ((-t : ℂ) ^ r *
          Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
      (F' := fun (σ : ℝ) (t : ℝ) =>
        ((-t : ℂ) ^ (r + 1) *
          Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
      (x₀ := σ₀) (s := Metric.closedBall σ₀ (1 : ℝ))
      (bound := bound)
      hs hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  change HasDerivAt
    (fun σ : ℝ =>
      ∫ t : ℝ,
        ((-t : ℂ) ^ r *
          Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t)
    (∫ t : ℝ,
      ((-t : ℂ) ^ (r + 1) *
        Complex.exp (-(t : ℂ) * (σ₀ : ℂ))) * g.f t)
    σ₀
  simpa [neg_mul, mul_assoc] using hmain

theorem section43OneSidedLaplaceRaw_iteratedDeriv_formula
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ) (σ : ℝ) :
    iteratedDeriv r (section43OneSidedLaplaceRaw g) σ =
      section43OneSidedLaplaceRawDerivCandidate g r σ := by
  revert σ
  induction r with
  | zero =>
      intro σ
      simp
  | succ r ih =>
      intro σ
      rw [iteratedDeriv_succ]
      have hfun :
          iteratedDeriv r (section43OneSidedLaplaceRaw g) =
            section43OneSidedLaplaceRawDerivCandidate g r := by
        ext u
        exact ih u
      rw [hfun]
      exact (section43OneSidedLaplaceRawDerivCandidate_hasDerivAt g r σ).deriv

theorem section43OneSidedLaplaceRaw_contDiff
    (g : Section43CompactPositiveTimeSource1D) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (section43OneSidedLaplaceRaw g) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro r _hr
  have hfun :
      iteratedDeriv r (section43OneSidedLaplaceRaw g) =
        section43OneSidedLaplaceRawDerivCandidate g r := by
    ext σ
    exact section43OneSidedLaplaceRaw_iteratedDeriv_formula g r σ
  rw [hfun]
  exact fun σ =>
    (section43OneSidedLaplaceRawDerivCandidate_hasDerivAt g r σ).differentiableAt

/-- If the exponential kernel has a real-part bound on the compact source
support, then the derivative-candidate integral has the corresponding scalar
norm bound. -/
theorem section43OneSidedLaplaceRawDerivCandidate_norm_le_of_re_bound
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ)
    {δ R σ E : ℝ}
    (hδ_pos : 0 < δ)
    (hsupp : tsupport (g.f : ℝ → ℂ) ⊆ Set.Icc δ R)
    (hRe : ∀ t : ℝ, g.f t ≠ 0 →
      (-(t : ℂ) * (σ : ℂ)).re ≤ E) :
    ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ ≤
      ((max |δ| |R|) ^ r * Real.exp E) * ∫ t : ℝ, ‖g.f t‖ := by
  let M : ℝ := max |δ| |R|
  let K : ℝ := M ^ r * Real.exp E
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact (abs_nonneg δ).trans (le_max_left |δ| |R|)
  have hK_nonneg : 0 ≤ K := by
    dsimp [K]
    exact mul_nonneg (pow_nonneg hM_nonneg r) (Real.exp_pos E).le
  have hpoint :
      ∀ t : ℝ,
        ‖((-t : ℂ) ^ r *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t‖ ≤
          K * ‖g.f t‖ := by
    intro t
    by_cases htzero : g.f t = 0
    · simp [K, htzero]
    · have ht_supp : t ∈ tsupport (g.f : ℝ → ℂ) :=
        subset_tsupport _ htzero
      have htIcc : t ∈ Set.Icc δ R := hsupp ht_supp
      have htδ : δ ≤ t := htIcc.1
      have htR : t ≤ R := htIcc.2
      have ht_nonneg : 0 ≤ t := le_trans (le_of_lt hδ_pos) htδ
      have ht_abs_le : |t| ≤ M := by
        rw [abs_of_nonneg ht_nonneg]
        exact htR.trans ((le_abs_self R).trans (le_max_right |δ| |R|))
      have hpow_le : ‖(-t : ℂ) ^ r‖ ≤ M ^ r := by
        calc
          ‖(-t : ℂ) ^ r‖ = |t| ^ r := by
            rw [norm_pow, norm_neg, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ M ^ r := pow_le_pow_left₀ (abs_nonneg t) ht_abs_le r
      have hexp_le :
          ‖Complex.exp (-(t : ℂ) * (σ : ℂ))‖ ≤ Real.exp E := by
        rw [Complex.norm_exp]
        exact Real.exp_le_exp.mpr (hRe t htzero)
      calc
        ‖((-t : ℂ) ^ r *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t‖
            = ‖(-t : ℂ) ^ r‖ *
                ‖Complex.exp (-(t : ℂ) * (σ : ℂ))‖ * ‖g.f t‖ := by
              rw [norm_mul, norm_mul]
        _ ≤ (M ^ r * Real.exp E) * ‖g.f t‖ := by
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul hpow_le hexp_le (norm_nonneg _)
                  (pow_nonneg hM_nonneg r))
                (norm_nonneg (g.f t))
        _ = K * ‖g.f t‖ := by
              rfl
  have hleft_int :
      Integrable
        (fun t : ℝ =>
          ‖((-t : ℂ) ^ r *
            Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t‖) :=
    (section43OneSidedLaplaceRawDerivCandidate_integrable g r σ).norm
  have hright_int : Integrable (fun t : ℝ => K * ‖g.f t‖) :=
    g.f.integrable.norm.const_mul K
  calc
    ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖
        ≤ ∫ t : ℝ,
            ‖((-t : ℂ) ^ r *
              Complex.exp (-(t : ℂ) * (σ : ℂ))) * g.f t‖ := by
          exact MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, K * ‖g.f t‖ := by
          exact integral_mono hleft_int hright_int hpoint
    _ = K * ∫ t : ℝ, ‖g.f t‖ := by
          rw [integral_const_mul]
    _ = ((max |δ| |R|) ^ r * Real.exp E) * ∫ t : ℝ, ‖g.f t‖ := by
          rfl

/-- Uniform bound for derivative candidates in the cutoff transition strip
`-1 ≤ σ ≤ 0`. -/
theorem section43OneSidedLaplaceRawDerivCandidate_norm_le_strip
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ)
    {δ R σ : ℝ}
    (hδ_pos : 0 < δ) (hδR : δ ≤ R)
    (hsupp : tsupport (g.f : ℝ → ℂ) ⊆ Set.Icc δ R)
    (hσ_lower : -1 ≤ σ) (hσ_nonpos : σ ≤ 0) :
    ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ ≤
      ((max |δ| |R|) ^ r * Real.exp R) * ∫ t : ℝ, ‖g.f t‖ := by
  refine section43OneSidedLaplaceRawDerivCandidate_norm_le_of_re_bound
    (g := g) (r := r) (δ := δ) (R := R) (σ := σ) (E := R)
    hδ_pos hsupp ?_
  intro t htzero
  have ht_supp : t ∈ tsupport (g.f : ℝ → ℂ) :=
    subset_tsupport _ htzero
  have htIcc : t ∈ Set.Icc δ R := hsupp ht_supp
  have htδ : δ ≤ t := htIcc.1
  have htR : t ≤ R := htIcc.2
  have ht_nonneg : 0 ≤ t := le_trans (le_of_lt hδ_pos) htδ
  have hR_pos : 0 < R := lt_of_lt_of_le hδ_pos hδR
  have hneg_nonneg : 0 ≤ -σ := by linarith
  have hneg_le_one : -σ ≤ 1 := by linarith
  have hre : (-(t : ℂ) * (σ : ℂ)).re = -(t * σ) := by
    simp [Complex.mul_re]
  rw [hre]
  calc
    -(t * σ) = t * (-σ) := by ring
    _ ≤ R * 1 := by
          exact mul_le_mul htR hneg_le_one hneg_nonneg (le_of_lt hR_pos)
    _ = R := by ring

/-- Exponential-decay bound for derivative candidates on the positive half-line. -/
theorem section43OneSidedLaplaceRawDerivCandidate_norm_le_nonneg
    (g : Section43CompactPositiveTimeSource1D) (r : ℕ)
    {δ R σ : ℝ}
    (hδ_pos : 0 < δ)
    (hsupp : tsupport (g.f : ℝ → ℂ) ⊆ Set.Icc δ R)
    (hσ_nonneg : 0 ≤ σ) :
    ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ ≤
      ((max |δ| |R|) ^ r * Real.exp (-(δ * σ))) *
        ∫ t : ℝ, ‖g.f t‖ := by
  refine section43OneSidedLaplaceRawDerivCandidate_norm_le_of_re_bound
    (g := g) (r := r) (δ := δ) (R := R) (σ := σ) (E := -(δ * σ))
    hδ_pos hsupp ?_
  intro t htzero
  have ht_supp : t ∈ tsupport (g.f : ℝ → ℂ) :=
    subset_tsupport _ htzero
  have htIcc : t ∈ Set.Icc δ R := hsupp ht_supp
  have htδ : δ ≤ t := htIcc.1
  have hre : (-(t : ℂ) * (σ : ℂ)).re = -(t * σ) := by
    simp [Complex.mul_re]
  rw [hre]
  have hmul : δ * σ ≤ t * σ :=
    mul_le_mul_of_nonneg_right htδ hσ_nonneg
  linarith

/-- The raw compact one-sided Laplace transform has rapid decay on the support
of the cutoff derivatives, namely on `Set.Ici (-1)`. -/
theorem section43OneSidedLaplaceRaw_rapid_on_Ici_neg_one
    (g : Section43CompactPositiveTimeSource1D) :
    ∀ r s : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ σ ∈ Set.Ici (-1 : ℝ),
        (1 + ‖σ‖) ^ s *
          ‖iteratedFDeriv ℝ r (section43OneSidedLaplaceRaw g) σ‖ ≤ C := by
  intro r s
  rcases exists_positive_Icc_bounds_of_compactPositiveTimeSource g with
    ⟨δ, R, hδ_pos, hδR, hsupp⟩
  rcases SCV.pow_mul_exp_neg_le_const hδ_pos s with
    ⟨C0, hC0_pos, hC0_bound⟩
  let M : ℝ := max |δ| |R|
  let I : ℝ := ∫ t : ℝ, ‖g.f t‖
  let Cstrip : ℝ := (2 : ℝ) ^ s * ((M ^ r * Real.exp R) * I)
  let Cpos : ℝ := (M ^ r * I) * (Real.exp δ * C0)
  let C : ℝ := Cstrip + Cpos
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]
    exact (abs_nonneg δ).trans (le_max_left |δ| |R|)
  have hI_nonneg : 0 ≤ I := by
    dsimp [I]
    exact integral_nonneg fun t => norm_nonneg (g.f t)
  have hstripBase_nonneg : 0 ≤ (M ^ r * Real.exp R) * I := by
    exact mul_nonneg
      (mul_nonneg (pow_nonneg hM_nonneg r) (Real.exp_pos R).le)
      hI_nonneg
  have hCstrip_nonneg : 0 ≤ Cstrip := by
    dsimp [Cstrip]
    exact mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
      hstripBase_nonneg
  have hA_nonneg : 0 ≤ M ^ r * I := by
    exact mul_nonneg (pow_nonneg hM_nonneg r) hI_nonneg
  have hC0_nonneg : 0 ≤ C0 := le_of_lt hC0_pos
  have hCpos_nonneg : 0 ≤ Cpos := by
    dsimp [Cpos]
    exact mul_nonneg hA_nonneg
      (mul_nonneg (Real.exp_pos δ).le hC0_nonneg)
  refine ⟨C, add_nonneg hCstrip_nonneg hCpos_nonneg, ?_⟩
  intro σ hσ_mem
  have hσ_lower : -1 ≤ σ := by
    simpa [Set.mem_Ici] using hσ_mem
  have hF_norm :
      ‖iteratedFDeriv ℝ r (section43OneSidedLaplaceRaw g) σ‖ =
        ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ := by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      section43OneSidedLaplaceRaw_iteratedDeriv_formula]
  by_cases hσ_nonpos : σ ≤ 0
  · have hraw_bound :
        ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ ≤
          (M ^ r * Real.exp R) * I := by
      simpa [M, I] using
        section43OneSidedLaplaceRawDerivCandidate_norm_le_strip
          (g := g) (r := r) (δ := δ) (R := R) (σ := σ)
          hδ_pos hδR hsupp hσ_lower hσ_nonpos
    have hnorm_le_one : ‖σ‖ ≤ 1 := by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨hσ_lower, by linarith⟩
    have hpoly_le : (1 + ‖σ‖) ^ s ≤ (2 : ℝ) ^ s := by
      exact pow_le_pow_left₀ (by positivity) (by linarith) s
    calc
      (1 + ‖σ‖) ^ s *
          ‖iteratedFDeriv ℝ r (section43OneSidedLaplaceRaw g) σ‖
          = (1 + ‖σ‖) ^ s *
              ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ := by
            rw [hF_norm]
      _ ≤ (1 + ‖σ‖) ^ s * ((M ^ r * Real.exp R) * I) := by
            exact mul_le_mul_of_nonneg_left hraw_bound (by positivity)
      _ ≤ (2 : ℝ) ^ s * ((M ^ r * Real.exp R) * I) := by
            exact mul_le_mul_of_nonneg_right hpoly_le hstripBase_nonneg
      _ = Cstrip := by
            rfl
      _ ≤ C := by
            dsimp [C]
            exact le_add_of_nonneg_right hCpos_nonneg
  · have hσ_nonneg : 0 ≤ σ := le_of_not_ge hσ_nonpos
    have hraw_bound :
        ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ ≤
          (M ^ r * Real.exp (-(δ * σ))) * I := by
      simpa [M, I] using
        section43OneSidedLaplaceRawDerivCandidate_norm_le_nonneg
          (g := g) (r := r) (δ := δ) (R := R) (σ := σ)
          hδ_pos hsupp hσ_nonneg
    have hposBase_nonneg :
        0 ≤ (M ^ r * Real.exp (-(δ * σ))) * I := by
      exact mul_nonneg
        (mul_nonneg (pow_nonneg hM_nonneg r)
          (Real.exp_pos (-(δ * σ))).le)
        hI_nonneg
    have htail :
        (1 + ‖σ‖) ^ s * Real.exp (-(δ * σ)) ≤
          Real.exp δ * C0 := by
      have hx_nonneg : 0 ≤ 1 + σ := by linarith
      have htail0 := hC0_bound (1 + σ) hx_nonneg
      have hexp_eq :
          Real.exp (-(δ * σ)) =
            Real.exp δ * Real.exp (-(δ * (1 + σ))) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [Real.norm_eq_abs, abs_of_nonneg hσ_nonneg]
      calc
        (1 + σ) ^ s * Real.exp (-(δ * σ))
            = Real.exp δ *
                ((1 + σ) ^ s * Real.exp (-(δ * (1 + σ)))) := by
              rw [hexp_eq]
              ring
        _ ≤ Real.exp δ * C0 := by
              exact mul_le_mul_of_nonneg_left htail0 (Real.exp_pos δ).le
    calc
      (1 + ‖σ‖) ^ s *
          ‖iteratedFDeriv ℝ r (section43OneSidedLaplaceRaw g) σ‖
          = (1 + ‖σ‖) ^ s *
              ‖section43OneSidedLaplaceRawDerivCandidate g r σ‖ := by
            rw [hF_norm]
      _ ≤ (1 + ‖σ‖) ^ s *
            ((M ^ r * Real.exp (-(δ * σ))) * I) := by
            exact mul_le_mul_of_nonneg_left hraw_bound (by positivity)
      _ = (M ^ r * I) *
            ((1 + ‖σ‖) ^ s * Real.exp (-(δ * σ))) := by
            ring
      _ ≤ (M ^ r * I) * (Real.exp δ * C0) := by
            exact mul_le_mul_of_nonneg_left htail hA_nonneg
      _ = Cpos := by
            rfl
      _ ≤ C := by
            dsimp [C]
            exact le_add_of_nonneg_left hCstrip_nonneg

/-- The cutoff product is the ambient Schwartz representative of the compact
one-sided Laplace transform. -/
noncomputable def section43OneSidedLaplaceSchwartzRepresentative1D
    (g : Section43CompactPositiveTimeSource1D) : SchwartzMap ℝ ℂ :=
  schwartzMap_of_temperate_mul_rapid_on_derivSupport
    (fun σ : ℝ => (SCV.smoothCutoff σ : ℂ))
    (section43OneSidedLaplaceRaw g)
    (Set.Ici (-1 : ℝ))
    SCV.smoothCutoff_complex_hasTemperateGrowth
    section43SmoothCutoff_complex_iteratedFDeriv_support_subset_Ici_neg_one
    (section43OneSidedLaplaceRaw_contDiff g)
    (section43OneSidedLaplaceRaw_rapid_on_Ici_neg_one g)

@[simp] theorem section43OneSidedLaplaceSchwartzRepresentative1D_apply
    (g : Section43CompactPositiveTimeSource1D) (σ : ℝ) :
    section43OneSidedLaplaceSchwartzRepresentative1D g σ =
      section43OneSidedLaplaceCutoffFun g σ := rfl

/-- Local name for Mathlib's inverse Fourier continuous linear map on
one-dimensional Schwartz space. -/
noncomputable def section43FourierInvCLM1D :
    SchwartzMap ℝ ℂ →L[ℂ] SchwartzMap ℝ ℂ :=
  FourierTransform.fourierInvCLM ℂ (SchwartzMap ℝ ℂ)

@[simp] theorem section43FourierInvCLM1D_apply
    (φ : SchwartzMap ℝ ℂ) :
    section43FourierInvCLM1D φ = FourierTransform.fourierInv φ := rfl

/-- Fourier-Laplace transform of a half-line quotient functional, expressed via
the existing `SCV.schwartzPsiZ` kernel. -/
noncomputable def section43OneSidedAnnihilatorFL
    (A : Section43PositiveEnergy1D →L[ℂ] ℂ)
    (z : ℂ) (hz : 0 < z.im) : ℂ :=
  A (section43PositiveEnergyQuotientMap1D (SCV.schwartzPsiZ z hz))

/-- Imaginary-axis version of `section43OneSidedAnnihilatorFL`, with an
off-half-line zero branch to avoid dependent positivity proofs inside
integrals. -/
noncomputable def section43OneSidedAnnihilatorFLOnImag
    (A : Section43PositiveEnergy1D →L[ℂ] ℂ)
    (t : ℝ) : ℂ :=
  if ht : 0 < t then
    section43OneSidedAnnihilatorFL A ((t : ℂ) * Complex.I)
      (by simpa using ht)
  else
    0

/-- Imaginary-axis Paley-Wiener kernel, with a zero branch off the strict
positive half-line. -/
noncomputable def section43ImagAxisPsiKernel (t : ℝ) : SchwartzMap ℝ ℂ :=
  if ht : 0 < t then
    SCV.schwartzPsiZ ((t : ℂ) * Complex.I)
      (by simpa [Complex.mul_im] using ht)
  else
    0

@[simp] theorem section43ImagAxisPsiKernel_of_pos
    {t : ℝ} (ht : 0 < t) :
    section43ImagAxisPsiKernel t =
      SCV.schwartzPsiZ ((t : ℂ) * Complex.I)
        (by simpa [Complex.mul_im] using ht) := by
  simp [section43ImagAxisPsiKernel, ht]

@[simp] theorem section43OneSidedAnnihilatorFLOnImag_of_pos
    (A : Section43PositiveEnergy1D →L[ℂ] ℂ)
    {t : ℝ} (ht : 0 < t) :
    section43OneSidedAnnihilatorFLOnImag A t =
      section43OneSidedAnnihilatorFL A ((t : ℂ) * Complex.I)
        (by simpa using ht) := by
  simp [section43OneSidedAnnihilatorFLOnImag, ht]

end OSReconstruction
