import PhysProof.Analysis.UnboundedOperator.BorelPVM
import PhysProof.Analysis.UnboundedOperator.BorelGradeCalculus
import PhysProof.Analysis.SpectralTheory.SpectralUniqueness
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Util.AssertNoSorry

/-! Borel PVM Bridge — This module provides pure-kernel consolidation lemmas bridging the legacy all-sets `ProjectionValuedMeasure` interface to `BorelPVM` and establishing the core diagonal spectral. -/

noncomputable section

namespace PhysProof

open MeasureTheory Set Function

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem ProjectionValuedMeasure.toBorelPVM_scalarPVMMeasureB
    (E : ProjectionValuedMeasure H) (x : H) :
    BorelPVM.scalarPVMMeasureB E.toBorelPVM x =
      ProjectionValuedMeasure.scalarPVMMeasure E x := by
  refine MeasureTheory.Measure.ext fun S hS => ?_
  rw [BorelPVM.scalarPVMMeasureB_apply _ x S hS,
    ProjectionValuedMeasure.scalarPVMMeasure_apply E x S hS]
  rfl

theorem ProjectionValuedMeasure.toBorelPVM_offDiagComplexMeasureB_apply
    (E : ProjectionValuedMeasure H) (x y : H) {S : Set ℝ} (hS : MeasurableSet S) :
    BorelPVM.offDiagComplexMeasureB E.toBorelPVM x y S =
      ProjectionValuedMeasure.offDiagComplexMeasure E x y S := by
  rw [BorelPVM.offDiagComplexMeasureB_apply _ x y hS,
    ProjectionValuedMeasure.offDiagComplexMeasure_apply E x y hS]
  rfl

theorem ProjectionValuedMeasure.toBorelPVM_offDiagComplexMeasureB
    (E : ProjectionValuedMeasure H) (x y : H) :
    BorelPVM.offDiagComplexMeasureB E.toBorelPVM x y =
      ProjectionValuedMeasure.offDiagComplexMeasure E x y := by
  ext S hS
  exact E.toBorelPVM_offDiagComplexMeasureB_apply x y hS

theorem ProjectionValuedMeasure.toBorelPVM_offDiagIntegralB
    (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (x y : H) :
    BorelPVM.offDiagIntegralB E.toBorelPVM f x y =
      ProjectionValuedMeasure.offDiagIntegral E f x y := by
  simp only [BorelPVM.offDiagIntegralB, ProjectionValuedMeasure.offDiagIntegral,
    E.toBorelPVM_scalarPVMMeasureB]

@[simp]
theorem ProjectionValuedMeasure.toBorelPVM_stepApprox
    (E : ProjectionValuedMeasure H) (f : ℝ → ℂ) (n : ℕ) :
    BorelPVM.stepApprox E.toBorelPVM f n =
      ProjectionValuedMeasure.stepApprox E f n := rfl

namespace BorelPVM

@[simp]
theorem pushforward_id (E : BorelPVM H) :
    E.pushforward id measurable_id = E := by
  cases E
  rfl

theorem pushforward_comp (E : BorelPVM H) {f g : ℝ → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    (E.pushforward f hf).pushforward g hg =
      E.pushforward (g ∘ f) (hg.comp hf) := rfl

theorem offDiagIntegralB_diag (E : BorelPVM H) (f : ℝ → ℂ) (ψ : H) :
    offDiagIntegralB E f ψ ψ = ∫ t, f t ∂(scalarPVMMeasureB E ψ) :=
  offDiagIntegralB_self E f ψ

theorem offDiagIntegralB_ofReal_diag (E : BorelPVM H) (f : ℝ → ℝ) (ψ : H) :
    offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ =
      ((∫ t, f t ∂(scalarPVMMeasureB E ψ) : ℝ) : ℂ) := by
  rw [offDiagIntegralB_diag, integral_complex_ofReal]

theorem re_offDiagIntegralB_ofReal_diag (E : BorelPVM H) (f : ℝ → ℝ) (ψ : H) :
    (offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ).re =
      ∫ t, f t ∂(scalarPVMMeasureB E ψ) := by
  rw [offDiagIntegralB_ofReal_diag, Complex.ofReal_re]

theorem im_offDiagIntegralB_ofReal_diag (E : BorelPVM H) (f : ℝ → ℝ) (ψ : H) :
    (offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ).im = 0 := by
  rw [offDiagIntegralB_ofReal_diag, Complex.ofReal_im]

theorem re_offDiagIntegralB_nonneg_of_ae (E : BorelPVM H) {f : ℝ → ℝ} (ψ : H)
    (hf : ∀ᵐ t ∂(scalarPVMMeasureB E ψ), 0 ≤ f t) :
    0 ≤ (offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ).re := by
  rw [re_offDiagIntegralB_ofReal_diag]
  exact integral_nonneg_of_ae hf

theorem re_offDiagIntegralB_nonneg (E : BorelPVM H) {f : ℝ → ℝ} (ψ : H)
    (hf : ∀ t, 0 ≤ f t) :
    0 ≤ (offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ).re :=
  re_offDiagIntegralB_nonneg_of_ae E ψ (Filter.Eventually.of_forall hf)

theorem re_offDiagIntegralB_mono_ae (E : BorelPVM H) {f g : ℝ → ℝ} (ψ : H)
    (hf : Integrable f (scalarPVMMeasureB E ψ))
    (hg : Integrable g (scalarPVMMeasureB E ψ))
    (hfg : f ≤ᵐ[scalarPVMMeasureB E ψ] g) :
    (offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ).re ≤
      (offDiagIntegralB E (fun t => (g t : ℂ)) ψ ψ).re := by
  rw [re_offDiagIntegralB_ofReal_diag, re_offDiagIntegralB_ofReal_diag]
  exact integral_mono_ae hf hg hfg

theorem re_offDiagIntegralB_mono_of_bounded (E : BorelPVM H) {f g : ℝ → ℝ}
    {Cf Cg : ℝ} (ψ : H)
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_bdd : ∀ t, |f t| ≤ Cf) (hg_bdd : ∀ t, |g t| ≤ Cg)
    (hfg : ∀ᵐ t ∂(scalarPVMMeasureB E ψ), f t ≤ g t) :
    (offDiagIntegralB E (fun t => (f t : ℂ)) ψ ψ).re ≤
      (offDiagIntegralB E (fun t => (g t : ℂ)) ψ ψ).re := by
  have hf_int : Integrable f (scalarPVMMeasureB E ψ) :=
    (integrable_const Cf).mono' hf_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hf_bdd)
  have hg_int : Integrable g (scalarPVMMeasureB E ψ) :=
    (integrable_const Cg).mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall hg_bdd)
  exact re_offDiagIntegralB_mono_ae E ψ hf_int hg_int hfg

theorem norm_offDiagIntegralB_diag_le_of_ae (E : BorelPVM H) {f : ℝ → ℂ}
    {C : ℝ} (ψ : H)
    (hC : ∀ᵐ t ∂(scalarPVMMeasureB E ψ), ‖f t‖ ≤ C) :
    ‖offDiagIntegralB E f ψ ψ‖ ≤ C * ‖ψ‖ ^ 2 := by
  rw [offDiagIntegralB_diag, ← scalarPVMMeasureB_real_univ E ψ]
  exact norm_integral_le_of_norm_le_const hC

theorem norm_offDiagIntegralB_diag_le (E : BorelPVM H) {f : ℝ → ℂ}
    {C : ℝ} (ψ : H) (hC : ∀ t, ‖f t‖ ≤ C) :
    ‖offDiagIntegralB E f ψ ψ‖ ≤ C * ‖ψ‖ ^ 2 :=
  norm_offDiagIntegralB_diag_le_of_ae E ψ (Filter.Eventually.of_forall hC)

def SupportedOnIci (E : BorelPVM H) (c : ℝ) : Prop :=
  E.proj (Set.Iio c) measurableSet_Iio = OrthogonalProjection.zero

def SupportedOnNonneg (E : BorelPVM H) : Prop :=
  SupportedOnIci E 0

theorem scalarPVMMeasureB_Iio_eq_zero {E : BorelPVM H} {c : ℝ}
    (hE : SupportedOnIci E c) (ψ : H) :
    scalarPVMMeasureB E ψ (Set.Iio c) = 0 := by
  rw [scalarPVMMeasureB_apply E ψ (Set.Iio c) measurableSet_Iio, hE]
  simp [OrthogonalProjection.zero]

theorem ae_le_of_supportedOnIci {E : BorelPVM H} {c : ℝ}
    (hE : SupportedOnIci E c) (ψ : H) :
    ∀ᵐ t ∂(scalarPVMMeasureB E ψ), c ≤ t := by
  rw [ae_iff]
  have hset : {t : ℝ | ¬ c ≤ t} = Set.Iio c := by
    ext t
    simp [not_le]
  rw [hset]
  exact scalarPVMMeasureB_Iio_eq_zero hE ψ

theorem norm_offDiagIntegralB_laplace_le_of_supportedOnIci
    {E : BorelPVM H} {Δ t : ℝ} (hE : SupportedOnIci E Δ) (ht : 0 ≤ t) (ψ : H) :
    ‖offDiagIntegralB E (fun s => (Real.exp (-t * s) : ℂ)) ψ ψ‖ ≤
      Real.exp (-t * Δ) * ‖ψ‖ ^ 2 := by
  apply norm_offDiagIntegralB_diag_le_of_ae E ψ
  filter_upwards [ae_le_of_supportedOnIci hE ψ] with s hs
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (by nlinarith)

theorem norm_offDiagIntegralB_exp_neg_mul_le
    {E : BorelPVM H} {Δ t : ℝ} (hE : SupportedOnIci E Δ) (ht : 0 ≤ t) (ψ : H) :
    ‖offDiagIntegralB E (fun s => (Real.exp (-t * s) : ℂ)) ψ ψ‖ ≤
      Real.exp (-t * Δ) * ‖ψ‖ ^ 2 :=
  norm_offDiagIntegralB_laplace_le_of_supportedOnIci hE ht ψ

theorem norm_offDiagIntegralB_laplace_le
    {E : BorelPVM H} {t : ℝ} (hE : SupportedOnNonneg E) (ht : 0 ≤ t) (ψ : H) :
    ‖offDiagIntegralB E (fun s => (Real.exp (-t * s) : ℂ)) ψ ψ‖ ≤ ‖ψ‖ ^ 2 := by
  simpa using norm_offDiagIntegralB_laplace_le_of_supportedOnIci hE ht ψ

theorem re_offDiagIntegralB_laplace_bounds
    {E : BorelPVM H} {t : ℝ} (hE : SupportedOnNonneg E) (ht : 0 ≤ t) (ψ : H) :
    0 ≤ (offDiagIntegralB E (fun s => (Real.exp (-t * s) : ℂ)) ψ ψ).re ∧
      (offDiagIntegralB E (fun s => (Real.exp (-t * s) : ℂ)) ψ ψ).re ≤ ‖ψ‖ ^ 2 := by
  refine ⟨re_offDiagIntegralB_nonneg E ψ (fun s => (Real.exp_pos _).le), ?_⟩
  exact (Complex.re_le_norm _).trans (norm_offDiagIntegralB_laplace_le hE ht ψ)

def diracBorelPVM (s₀ : ℝ) : BorelPVM H :=
  BorelPVM.dirac s₀

theorem diracBorelPVM_supportedOnIci {c s₀ : ℝ} (hc : c ≤ s₀) :
    SupportedOnIci (diracBorelPVM (H := H) s₀) c := by
  unfold SupportedOnIci diracBorelPVM BorelPVM.dirac
  have hnot : s₀ ∉ Set.Iio c := not_lt.mpr hc
  simp [hnot]

theorem diracBorelPVM_supportedOnNonneg {s₀ : ℝ} (hs₀ : 0 ≤ s₀) :
    SupportedOnNonneg (diracBorelPVM (H := H) s₀) :=
  diracBorelPVM_supportedOnIci hs₀

example :
    SupportedOnNonneg (diracBorelPVM (H := ℂ) 1) ∧
    ‖offDiagIntegralB (diracBorelPVM (H := ℂ) 1)
      (fun s => (Real.exp (-2 * s) : ℂ)) (1 : ℂ) (1 : ℂ)‖ ≤ ‖(1 : ℂ)‖ ^ 2 ∧
    ‖offDiagIntegralB (diracBorelPVM (H := ℂ) 1)
      (fun s => (Real.exp (-2 * s) : ℂ)) (1 : ℂ) (1 : ℂ)‖ ≤
        Real.exp (-2 * 1) * ‖(1 : ℂ)‖ ^ 2 := by
  refine ⟨diracBorelPVM_supportedOnNonneg (by norm_num),
    norm_offDiagIntegralB_laplace_le
      (diracBorelPVM_supportedOnNonneg (by norm_num)) (by norm_num) (1 : ℂ),
    norm_offDiagIntegralB_laplace_le_of_supportedOnIci
      (diracBorelPVM_supportedOnIci (le_refl 1)) (by norm_num) (1 : ℂ)⟩

end BorelPVM

assert_no_sorry ProjectionValuedMeasure.toBorelPVM_scalarPVMMeasureB
assert_pure_kernel ProjectionValuedMeasure.toBorelPVM_scalarPVMMeasureB
assert_no_sorry ProjectionValuedMeasure.toBorelPVM_offDiagComplexMeasureB_apply
assert_pure_kernel ProjectionValuedMeasure.toBorelPVM_offDiagComplexMeasureB_apply
assert_no_sorry ProjectionValuedMeasure.toBorelPVM_offDiagComplexMeasureB
assert_pure_kernel ProjectionValuedMeasure.toBorelPVM_offDiagComplexMeasureB
assert_no_sorry ProjectionValuedMeasure.toBorelPVM_offDiagIntegralB
assert_pure_kernel ProjectionValuedMeasure.toBorelPVM_offDiagIntegralB
assert_no_sorry ProjectionValuedMeasure.toBorelPVM_stepApprox
assert_pure_kernel ProjectionValuedMeasure.toBorelPVM_stepApprox
assert_no_sorry BorelPVM.pushforward_id
assert_pure_kernel BorelPVM.pushforward_id
assert_no_sorry BorelPVM.pushforward_comp
assert_pure_kernel BorelPVM.pushforward_comp
assert_no_sorry BorelPVM.offDiagIntegralB_diag
assert_pure_kernel BorelPVM.offDiagIntegralB_diag
assert_no_sorry BorelPVM.offDiagIntegralB_ofReal_diag
assert_pure_kernel BorelPVM.offDiagIntegralB_ofReal_diag
assert_no_sorry BorelPVM.re_offDiagIntegralB_ofReal_diag
assert_pure_kernel BorelPVM.re_offDiagIntegralB_ofReal_diag
assert_no_sorry BorelPVM.im_offDiagIntegralB_ofReal_diag
assert_pure_kernel BorelPVM.im_offDiagIntegralB_ofReal_diag
assert_no_sorry BorelPVM.re_offDiagIntegralB_nonneg_of_ae
assert_pure_kernel BorelPVM.re_offDiagIntegralB_nonneg_of_ae
assert_no_sorry BorelPVM.re_offDiagIntegralB_nonneg
assert_pure_kernel BorelPVM.re_offDiagIntegralB_nonneg
assert_no_sorry BorelPVM.re_offDiagIntegralB_mono_ae
assert_pure_kernel BorelPVM.re_offDiagIntegralB_mono_ae
assert_no_sorry BorelPVM.re_offDiagIntegralB_mono_of_bounded
assert_pure_kernel BorelPVM.re_offDiagIntegralB_mono_of_bounded
assert_no_sorry BorelPVM.norm_offDiagIntegralB_diag_le_of_ae
assert_pure_kernel BorelPVM.norm_offDiagIntegralB_diag_le_of_ae
assert_no_sorry BorelPVM.norm_offDiagIntegralB_diag_le
assert_pure_kernel BorelPVM.norm_offDiagIntegralB_diag_le
assert_no_sorry BorelPVM.scalarPVMMeasureB_Iio_eq_zero
assert_pure_kernel BorelPVM.scalarPVMMeasureB_Iio_eq_zero
assert_no_sorry BorelPVM.ae_le_of_supportedOnIci
assert_pure_kernel BorelPVM.ae_le_of_supportedOnIci
assert_no_sorry BorelPVM.norm_offDiagIntegralB_laplace_le_of_supportedOnIci
assert_pure_kernel BorelPVM.norm_offDiagIntegralB_laplace_le_of_supportedOnIci
assert_no_sorry BorelPVM.norm_offDiagIntegralB_exp_neg_mul_le
assert_pure_kernel BorelPVM.norm_offDiagIntegralB_exp_neg_mul_le
assert_no_sorry BorelPVM.norm_offDiagIntegralB_laplace_le
assert_pure_kernel BorelPVM.norm_offDiagIntegralB_laplace_le
assert_no_sorry BorelPVM.re_offDiagIntegralB_laplace_bounds
assert_pure_kernel BorelPVM.re_offDiagIntegralB_laplace_bounds
assert_no_sorry BorelPVM.diracBorelPVM
assert_pure_kernel BorelPVM.diracBorelPVM
assert_no_sorry BorelPVM.diracBorelPVM_supportedOnIci
assert_pure_kernel BorelPVM.diracBorelPVM_supportedOnIci
assert_no_sorry BorelPVM.diracBorelPVM_supportedOnNonneg
assert_pure_kernel BorelPVM.diracBorelPVM_supportedOnNonneg

end PhysProof
end
