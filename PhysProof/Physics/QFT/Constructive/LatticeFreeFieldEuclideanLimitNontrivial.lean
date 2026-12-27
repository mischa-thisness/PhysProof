import PhysProof.Linter
import PhysProof.Physics.QFT.Constructive.LatticeFreeFieldEuclideanLimitSymmetry

/-! Lattice Free Field, Nontrivial Limit — The limit two-point form is strictly positive on every nonzero real Schwartz function, so the recovered symmetry is not that of the zero theory. -/

noncomputable section

namespace PhysProof.LatticeFreeField

open MeasureTheory Filter Topology Real
open scoped FourierTransform SchwartzMap

variable {d : ℕ} {m : ℝ}

theorem continuumTwoPoint_self_eq (m : ℝ) {f : Space d → ℂ} (hf : ∀ x, star (f x) = f x) :
    continuumTwoPoint m f f =
      ((∫ ξ : Space d, continuumWeight m ((2 * π) • ξ) * ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
  rw [continuumTwoPoint, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
  simp only
  rw [fourier_real_neg hf, Complex.star_def, Complex.conj_mul']
  push_cast
  ring

theorem exists_fourier_ne_zero {f : 𝓢(Space d, ℂ)} (hf : f ≠ 0) :
    ∃ ξ, 𝓕 (f : Space d → ℂ) ξ ≠ 0 := by
  by_contra h
  push Not at h
  refine hf ?_
  have h1 : (𝓕 f : 𝓢(Space d, ℂ)) = 0 := by
    ext ξ
    exact h ξ
  have h2 : (𝓕⁻ (𝓕 f : 𝓢(Space d, ℂ)) : 𝓢(Space d, ℂ)) = f :=
    FourierTransform.fourierInv_fourier_eq f
  rw [← h2, h1]
  ext x
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  simp

theorem continuumTwoPoint_self_pos (hm : 0 < m) {f : 𝓢(Space d, ℂ)}
    (hr : ∀ x, star (f x) = f x) (hf : f ≠ 0) : 0 < (continuumTwoPoint m f f).re := by
  rw [continuumTwoPoint_self_eq m hr, Complex.ofReal_re]
  obtain ⟨ξ, hξ⟩ := exists_fourier_ne_zero hf
  have hw : Continuous fun ξ : Space d => continuumWeight m ((2 * π) • ξ) := by
    have h1 : Continuous fun ξ : Space d => ‖(2 * π) • ξ‖ ^ 2 + m ^ 2 := by fun_prop
    have h2 : ∀ ξ : Space d, ‖(2 * π) • ξ‖ ^ 2 + m ^ 2 ≠ 0 := fun ξ => by positivity
    exact h1.inv₀ h2
  have hF : Continuous fun ξ : Space d => ‖𝓕 (f : Space d → ℂ) ξ‖ ^ 2 :=
    (𝓕 f : 𝓢(Space d, ℂ)).continuous.norm.pow 2
  have h0 : ∀ ξ : Space d, 0 < continuumWeight m ((2 * π) • ξ) := fun ξ => by
    unfold continuumWeight
    positivity
  refine integral_pos_of_integrable_nonneg_ne_zero (x := ξ) (hw.mul hF) ?_ ?_ ?_
  · refine (integrable_fourier_sq f).bdd_mul (c := (m ^ 2)⁻¹) hw.aestronglyMeasurable
      (Eventually.of_forall fun η => ?_)
    rw [Real.norm_of_nonneg (h0 η).le]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_left (sq_nonneg _))
  · exact fun η => mul_nonneg (h0 η).le (sq_nonneg _)
  · exact mul_ne_zero (h0 ξ).ne' (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ))

end PhysProof.LatticeFreeField

assert_no_sorry PhysProof.LatticeFreeField.continuumTwoPoint_self_pos
assert_pure_kernel PhysProof.LatticeFreeField.continuumTwoPoint_self_pos
