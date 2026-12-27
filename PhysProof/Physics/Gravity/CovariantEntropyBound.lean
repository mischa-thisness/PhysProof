import PhysProof.Linter
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Classical Covariant Entropy Bound per Null Generator — For finite affine length Λ, θ(0) ≤ 0, Raychaudhuri's equation and the FMW flux condition |s| ≤ π(Λ-λ)T, all assumed, the entropy per unit area is at most (1-𝒜(Λ))/4G. -/

open MeasureTheory Set Filter Topology

namespace PhysProof.Physics.Gravity.CovariantEntropyBound

structure IsFMWGenerator (GN Λ : ℝ) (area expansion shearSq energyFlux entropyFlux : ℝ → ℝ) :
    Prop where
  newton_pos : 0 < GN
  length_pos : 0 < Λ
  area_zero : area 0 = 1
  area_pos : ∀ t ∈ Ico 0 Λ, 0 < area t
  area_continuousOn : ContinuousOn area (Icc 0 Λ)
  expansion_continuousOn : ContinuousOn expansion (Ico 0 Λ)
  area_deriv : ∀ t ∈ Ioo 0 Λ, HasDerivAt area (expansion t * area t) t
  raychaudhuri : ∀ t ∈ Ioo 0 Λ, HasDerivAt expansion
    (-(expansion t) ^ 2 / 2 - shearSq t - 8 * Real.pi * GN * energyFlux t) t
  shearSq_nonneg : ∀ t ∈ Ioo 0 Λ, 0 ≤ shearSq t
  expansion_zero_nonpos : expansion 0 ≤ 0
  entropyFlux_measurable : AEStronglyMeasurable entropyFlux (volume.restrict (Ioc 0 Λ))
  entropyFlux_le : ∀ t ∈ Ioo 0 Λ, |entropyFlux t| ≤ Real.pi * (Λ - t) * energyFlux t

namespace IsFMWGenerator

variable {GN Λ : ℝ} {A θ σ2 T s : ℝ → ℝ}

theorem energyFlux_nonneg (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Ioo 0 Λ) :
    0 ≤ T t := by
  have h1 := (abs_nonneg _).trans (h.entropyFlux_le t ht)
  have h2 : 0 < Real.pi * (Λ - t) := mul_pos Real.pi_pos (sub_pos.2 ht.2)
  exact nonneg_of_mul_nonneg_right h1 h2

theorem area_end_nonneg (h : IsFMWGenerator GN Λ A θ σ2 T s) : 0 ≤ A Λ := by
  have hc : Tendsto A (𝓝[Ico 0 Λ] Λ) (𝓝 (A Λ)) :=
    (h.area_continuousOn Λ (right_mem_Icc.2 h.length_pos.le)).mono Ico_subset_Icc_self
  have : (𝓝[Ico 0 Λ] Λ).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT h.length_pos]
    infer_instance
  refine ge_of_tendsto hc ?_
  filter_upwards [self_mem_nhdsWithin] with t ht using (h.area_pos t ht).le

theorem expansion_nonpos (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Ico 0 Λ) :
    θ t ≤ 0 := by
  have hanti : AntitoneOn θ (Ico 0 Λ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 Λ) h.expansion_continuousOn
      (f' := fun t => -(θ t) ^ 2 / 2 - σ2 t - 8 * Real.pi * GN * T t) ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx ⊢
      exact (h.raychaudhuri x hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 := h.shearSq_nonneg x hx
      have h2 : 0 ≤ 8 * Real.pi * GN * T x :=
        mul_nonneg (mul_nonneg (by positivity) h.newton_pos.le) (h.energyFlux_nonneg hx)
      have h3 := sq_nonneg (θ x)
      linarith
  exact (hanti (left_mem_Ico.2 h.length_pos) ht ht.1).trans h.expansion_zero_nonpos

theorem hasDerivAt_sqrt_area (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Ioo 0 Λ) :
    HasDerivAt (fun x => √(A x)) (θ t / 2 * √(A t)) t := by
  have hA := h.area_pos t ⟨ht.1.le, ht.2⟩
  have hd := (h.area_deriv t ht).sqrt hA.ne'
  have hs : 0 < √(A t) := Real.sqrt_pos.2 hA
  have hsq : √(A t) * √(A t) = A t := Real.mul_self_sqrt hA.le
  have he : θ t * A t / (2 * √(A t)) = θ t / 2 * √(A t) := by
    rw [div_eq_iff (by positivity)]
    linear_combination (-θ t) * hsq
  rwa [he] at hd

theorem hasDerivAt_deriv_sqrt_area (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ}
    (ht : t ∈ Ioo 0 Λ) :
    HasDerivAt (fun x => θ x / 2 * √(A x))
      (-(4 * Real.pi * GN * T t + σ2 t / 2) * √(A t)) t := by
  have hd := ((h.raychaudhuri t ht).div_const 2).mul (h.hasDerivAt_sqrt_area ht)
  refine hd.congr_deriv ?_
  ring

theorem continuousOn_sqrt_area (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ContinuousOn (fun x => √(A x)) (Icc 0 Λ) :=
  h.area_continuousOn.sqrt

theorem continuousOn_deriv_sqrt_area (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ContinuousOn (fun x => θ x / 2 * √(A x)) (Ico 0 Λ) :=
  (h.expansion_continuousOn.div_const 2).mul (h.continuousOn_sqrt_area.mono Ico_subset_Icc_self)

theorem focusing_nonneg (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Ioo 0 Λ) :
    0 ≤ (4 * Real.pi * GN * T t + σ2 t / 2) * √(A t) := by
  have h1 := h.shearSq_nonneg t ht
  have h2 : 0 ≤ 4 * Real.pi * GN * T t :=
    mul_nonneg (mul_nonneg (by positivity) h.newton_pos.le) (h.energyFlux_nonneg ht)
  exact mul_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem sqrt_area_antitoneOn (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    AntitoneOn (fun x => √(A x)) (Icc 0 Λ) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 Λ) h.continuousOn_sqrt_area
    (f' := fun t => θ t / 2 * √(A t)) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx ⊢
    exact (h.hasDerivAt_sqrt_area hx).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h1 := h.expansion_nonpos ⟨hx.1.le, hx.2⟩
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)

theorem sqrt_area_le_one (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Icc 0 Λ) :
    √(A t) ≤ 1 := by
  have h1 := h.sqrt_area_antitoneOn (left_mem_Icc.2 h.length_pos.le) ht ht.1
  simpa [h.area_zero] using h1

theorem area_nonneg (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Icc 0 Λ) :
    0 ≤ A t := by
  rcases ht.2.eq_or_lt with h1 | h1
  · rw [h1]
    exact h.area_end_nonneg
  · exact (h.area_pos t ⟨ht.1, h1⟩).le

theorem area_antitoneOn (h : IsFMWGenerator GN Λ A θ σ2 T s) : AntitoneOn A (Icc 0 Λ) := by
  intro x hx y hy hxy
  exact (Real.sqrt_le_sqrt_iff (h.area_nonneg hx)).1 (h.sqrt_area_antitoneOn hx hy hxy)

theorem area_le_sqrt_area (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Icc 0 Λ) :
    A t ≤ √(A t) := by
  have h1 := h.sqrt_area_le_one ht
  have h2 := Real.sqrt_nonneg (A t)
  have h3 : √(A t) * √(A t) = A t := Real.mul_self_sqrt (h.area_nonneg ht)
  nlinarith

theorem sqrt_area_end_le_tangent (h : IsFMWGenerator GN Λ A θ σ2 T s) {b : ℝ}
    (hb : b ∈ Ico 0 Λ) :
    √(A Λ) ≤ √(A b) + θ b / 2 * √(A b) * (Λ - b) := by
  have hslope : AntitoneOn (fun x => θ x / 2 * √(A x)) (Ico 0 Λ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 Λ) h.continuousOn_deriv_sqrt_area
      (f' := fun t => -(4 * Real.pi * GN * T t + σ2 t / 2) * √(A t)) ?_ ?_
    · intro x hx
      rw [interior_Ico] at hx ⊢
      exact (h.hasDerivAt_deriv_sqrt_area hx).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have h1 := h.focusing_nonneg hx
      linarith
  have hline : AntitoneOn (fun x => √(A x) - θ b / 2 * √(A b) * x) (Icc b Λ) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc b Λ)
      ((h.continuousOn_sqrt_area.mono (Icc_subset_Icc_left hb.1)).sub
        (continuousOn_const.mul continuousOn_id))
      (f' := fun t => θ t / 2 * √(A t) - θ b / 2 * √(A b) * 1) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx ⊢
      exact ((h.hasDerivAt_sqrt_area ⟨hb.1.trans_lt hx.1, hx.2⟩).sub
        ((hasDerivAt_id x).const_mul _)).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := hslope hb ⟨hb.1.trans hx.1.le, hx.2⟩ hx.1.le
      simp only at h1
      linarith
  have h1 := hline (left_mem_Icc.2 hb.2.le) (right_mem_Icc.2 hb.2.le) hb.2.le
  simp only at h1
  linarith

theorem abs_entropy_mul_area_le (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ}
    (ht : t ∈ Ioo 0 Λ) :
    |s t * A t| ≤
      (Λ - t) * ((4 * Real.pi * GN * T t + σ2 t / 2) * √(A t)) / (4 * GN) := by
  have hG := h.newton_pos
  have hmem : t ∈ Icc 0 Λ := Ioo_subset_Icc_self ht
  have hA := h.area_nonneg hmem
  have hT := h.energyFlux_nonneg ht
  have hσ := h.shearSq_nonneg t ht
  have hl : 0 < Λ - t := sub_pos.2 ht.2
  have hr := Real.sqrt_nonneg (A t)
  rw [abs_mul, abs_of_nonneg hA, le_div_iff₀ (by positivity)]
  have h1 : |s t| * A t ≤ Real.pi * (Λ - t) * T t * √(A t) :=
    mul_le_mul (h.entropyFlux_le t ht) (h.area_le_sqrt_area hmem) hA
      (mul_nonneg (mul_nonneg Real.pi_pos.le hl.le) hT)
  have h2 : 0 ≤ (Λ - t) * (σ2 t / 2) * √(A t) :=
    mul_nonneg (mul_nonneg hl.le (by linarith)) hr
  calc |s t| * A t * (4 * GN) ≤ Real.pi * (Λ - t) * T t * √(A t) * (4 * GN) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (Λ - t) * ((4 * Real.pi * GN * T t + σ2 t / 2) * √(A t)) := by linarith

theorem hasDerivAt_potential (h : IsFMWGenerator GN Λ A θ σ2 T s) {t : ℝ} (ht : t ∈ Ioo 0 Λ) :
    HasDerivAt (fun x => (-(Λ - x) * (θ x / 2 * √(A x)) - √(A x)) / (4 * GN))
      ((Λ - t) * ((4 * Real.pi * GN * T t + σ2 t / 2) * √(A t)) / (4 * GN)) t := by
  have h1 : HasDerivAt (fun x => -(Λ - x)) 1 t :=
    ((hasDerivAt_id' t).const_sub Λ).fun_neg.congr_deriv (neg_neg 1)
  have h2 := ((h1.mul (h.hasDerivAt_deriv_sqrt_area ht)).sub
    (h.hasDerivAt_sqrt_area ht)).div_const (4 * GN)
  refine h2.congr_deriv ?_
  ring

theorem continuousOn_potential (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ContinuousOn (fun x => (-(Λ - x) * (θ x / 2 * √(A x)) - √(A x)) / (4 * GN)) (Ico 0 Λ) := by
  have h1 : ContinuousOn (fun x : ℝ => -(Λ - x)) (Ico 0 Λ) := by fun_prop
  exact ((h1.mul h.continuousOn_deriv_sqrt_area).sub
    (h.continuousOn_sqrt_area.mono Ico_subset_Icc_self)).div_const _

theorem aestronglyMeasurable_entropy_mul_area (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    AEStronglyMeasurable (fun t => s t * A t) (volume.restrict (Ioc 0 Λ)) :=
  h.entropyFlux_measurable.mul
    ((h.area_continuousOn.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)

theorem integrableOn_partial (h : IsFMWGenerator GN Λ A θ σ2 T s) {b : ℝ} (hb : b ∈ Ico 0 Λ) :
    IntegrableOn (fun t => s t * A t) (Ioc 0 b) := by
  have hsub : Icc 0 b ⊆ Ico 0 Λ := fun x hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hg := intervalIntegral.integrableOn_deriv_of_nonneg (h.continuousOn_potential.mono hsub)
    (fun x hx => h.hasDerivAt_potential ⟨hx.1, hx.2.trans hb.2⟩)
    (fun x hx => (abs_nonneg _).trans (h.abs_entropy_mul_area_le ⟨hx.1, hx.2.trans hb.2⟩))
  refine Integrable.mono' hg (h.aestronglyMeasurable_entropy_mul_area.mono_measure
    (Measure.restrict_mono (Ioc_subset_Ioc_right hb.2.le) le_rfl)) ?_
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun x hx => ?_)
  exact h.abs_entropy_mul_area_le ⟨hx.1, hx.2.trans_lt hb.2⟩

theorem partial_abs_entropy_le (h : IsFMWGenerator GN Λ A θ σ2 T s) {b : ℝ}
    (hb : b ∈ Ico 0 Λ) :
    ∫ t in Ioc 0 b, ‖s t * A t‖ ≤ (1 - √(A Λ) + Λ * θ 0 / 2) / (4 * GN) := by
  have hsub : Icc 0 b ⊆ Ico 0 Λ := fun x hx => ⟨hx.1, hx.2.trans_lt hb.2⟩
  have hint : IntegrableOn (fun t => ‖s t * A t‖) (Icc 0 b) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 (h.integrableOn_partial hb).norm
  have h1 := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hb.1
    (h.continuousOn_potential.mono hsub)
    (fun x hx => (h.hasDerivAt_potential ⟨hx.1, hx.2.trans hb.2⟩).hasDerivWithinAt) hint
    (fun x hx => h.abs_entropy_mul_area_le ⟨hx.1, hx.2.trans hb.2⟩)
  rw [intervalIntegral.integral_of_le hb.1] at h1
  refine h1.trans ?_
  have hG := h.newton_pos
  rw [← sub_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h2 := h.sqrt_area_end_le_tangent hb
  rw [h.area_zero, Real.sqrt_one]
  linarith

theorem integrableOn_entropy (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    IntegrableOn (fun t => s t * A t) (Ioc 0 Λ) := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' h.length_pos
  exact integrableOn_Ioc_of_intervalIntegral_norm_bounded_right (l := atTop) (b := u)
    (fun i => h.integrableOn_partial ⟨(hu i).1.le, (hu i).2⟩) hlim
    (Eventually.of_forall fun i => h.partial_abs_entropy_le ⟨(hu i).1.le, (hu i).2⟩)

theorem integral_abs_entropy_le_sharp (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ∫ t in 0..Λ, |s t * A t| ≤ (1 - √(A Λ) + Λ * θ 0 / 2) / (4 * GN) := by
  obtain ⟨u, -, hu, hlim⟩ := exists_seq_strictMono_tendsto' h.length_pos
  have hint : IntegrableOn (fun t => |s t * A t|) (Icc 0 Λ) :=
    (integrableOn_Icc_iff_integrableOn_Ioc).2 h.integrableOn_entropy.norm
  have hc : ContinuousOn (fun x => ∫ t in Ioc 0 x, |s t * A t|) (Icc 0 Λ) :=
    intervalIntegral.continuousOn_primitive hint
  have hl : Tendsto (fun i => ∫ t in Ioc 0 (u i), |s t * A t|) atTop
      (𝓝 (∫ t in Ioc 0 Λ, |s t * A t|)) :=
    (hc Λ (right_mem_Icc.2 h.length_pos.le)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun i =>
        Ioo_subset_Icc_self (hu i)⟩)
  rw [intervalIntegral.integral_of_le h.length_pos.le]
  exact le_of_tendsto' hl fun i => h.partial_abs_entropy_le ⟨(hu i).1.le, (hu i).2⟩

theorem integral_abs_entropy_le (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ∫ t in 0..Λ, |s t * A t| ≤ (1 - A Λ) / (4 * GN) := by
  refine h.integral_abs_entropy_le_sharp.trans ?_
  have hG := h.newton_pos
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h1 := h.area_le_sqrt_area (right_mem_Icc.2 h.length_pos.le)
  have h2 : Λ * θ 0 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.length_pos.le h.expansion_zero_nonpos
  linarith

theorem generator_entropy_le_area_difference (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ∫ t in 0..Λ, s t * A t ≤ (1 - A Λ) / (4 * GN) :=
  (le_abs_self _).trans ((intervalIntegral.abs_integral_le_integral_abs h.length_pos.le).trans
    h.integral_abs_entropy_le)

theorem generator_entropy_le_quarter (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    ∫ t in 0..Λ, s t * A t ≤ 1 / (4 * GN) := by
  refine h.generator_entropy_le_area_difference.trans ?_
  have hG := h.newton_pos
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [h.area_end_nonneg]

end IsFMWGenerator

theorem classical_covariant_entropy_bound_per_generator_of_FMW_flux_condition
    {GN Λ : ℝ} {A θ σ2 T s : ℝ → ℝ} (h : IsFMWGenerator GN Λ A θ σ2 T s) :
    IntervalIntegrable (fun t => s t * A t) volume 0 Λ ∧
      ∫ t in 0..Λ, s t * A t ≤ (1 - A Λ) / (4 * GN) ∧
      (1 - A Λ) / (4 * GN) ≤ 1 / (4 * GN) := by
  have hG := h.newton_pos
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h.length_pos.le).2 h.integrableOn_entropy,
    h.generator_entropy_le_area_difference, div_le_div_of_nonneg_right ?_ (by positivity)⟩
  linarith [h.area_end_nonneg]

end PhysProof.Physics.Gravity.CovariantEntropyBound

namespace PhysProof.Physics.Gravity.CovariantEntropyBound
assert_no_sorry IsFMWGenerator.integral_abs_entropy_le_sharp
assert_pure_kernel IsFMWGenerator.integral_abs_entropy_le_sharp
assert_no_sorry classical_covariant_entropy_bound_per_generator_of_FMW_flux_condition
assert_pure_kernel classical_covariant_entropy_bound_per_generator_of_FMW_flux_condition
end PhysProof.Physics.Gravity.CovariantEntropyBound
