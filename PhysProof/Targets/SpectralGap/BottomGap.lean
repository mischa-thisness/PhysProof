import Mathlib.Analysis.InnerProductSpace.Spectrum
import PhysProof.Util.AssertPureKernel

/-! Bottom Gap — A lower bound on the difference of the two lowest eigenvalues from the form. -/

namespace PhysProof.SpectralGap

open Module
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : E →ₗ[ℂ] E} {n : ℕ}

theorem eigenvalue_mul_coeff_eq_zero (hT : T.IsSymmetric) (hn : finrank ℂ E = n) {v : E}
    (hv : T v = 0) (i : Fin n) :
    (hT.eigenvalues hn i : ℂ) * ⟪hT.eigenvectorBasis hn i, v⟫_ℂ = 0 := by
  have h := hT (hT.eigenvectorBasis hn i) v
  rw [hv, inner_zero_right, hT.apply_eigenvectorBasis, inner_smul_left] at h
  simpa using h

theorem eq_zero_of_coeffs (hT : T.IsSymmetric) (hn : finrank ℂ E = n) {v : E}
    (h : ∀ i, ⟪hT.eigenvectorBasis hn i, v⟫_ℂ = 0) : v = 0 := by
  rw [← (hT.eigenvectorBasis hn).sum_repr v]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [OrthonormalBasis.repr_apply_apply, h i, zero_smul]

theorem lowest_eigenvalue_nonpos (hT : T.IsSymmetric) (hn : finrank ℂ E = n) {i₀ : Fin n}
    (h₀ : ∀ i, i ≤ i₀) {ω : E} (hω : ω ≠ 0) (hTω : T ω = 0) : hT.eigenvalues hn i₀ ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  refine hω (eq_zero_of_coeffs hT hn fun i => ?_)
  have hi : 0 < hT.eigenvalues hn i := hpos.trans_le (hT.eigenvalues_antitone hn (h₀ i))
  exact (mul_eq_zero.mp (eigenvalue_mul_coeff_eq_zero hT hn hTω i)).resolve_left
    (by exact_mod_cast hi.ne')

theorem form_two_eigenvectors (hT : T.IsSymmetric) (hn : finrank ℂ E = n) {i j : Fin n}
    (hij : i ≠ j) (a b : ℂ) :
    (⟪a • hT.eigenvectorBasis hn i + b • hT.eigenvectorBasis hn j,
        T (a • hT.eigenvectorBasis hn i + b • hT.eigenvectorBasis hn j)⟫_ℂ).re =
      ‖a‖ ^ 2 * hT.eigenvalues hn i + ‖b‖ ^ 2 * hT.eigenvalues hn j ∧
    ‖a • hT.eigenvectorBasis hn i + b • hT.eigenvectorBasis hn j‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have ho := (hT.eigenvectorBasis hn).orthonormal
  have hii := fun k => inner_self_eq_one_of_norm_eq_one (𝕜 := ℂ) (ho.1 k)
  have hij' : ⟪hT.eigenvectorBasis hn i, hT.eigenvectorBasis hn j⟫_ℂ = 0 := ho.2 hij
  have hji' : ⟪hT.eigenvectorBasis hn j, hT.eigenvectorBasis hn i⟫_ℂ = 0 := ho.2 hij.symm
  constructor
  · simp only [map_add, map_smul, hT.apply_eigenvectorBasis, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, hii, hij', hji', mul_zero, mul_one, add_zero, zero_add]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sq_norm, Complex.normSq_apply, Complex.coe_algebraMap, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_im]
    ring
  · have h : ((‖a • hT.eigenvectorBasis hn i + b • hT.eigenvectorBasis hn j‖ ^ 2 : ℝ) : ℂ) =
        ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [← Complex.coe_algebraMap, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, hii, hij',
        hji', mul_zero, mul_one, add_zero, zero_add]
      simp only [Complex.coe_algebraMap, ← Complex.conj_mul']
      ring
    exact_mod_cast h

theorem gap_ge_of_form (hT : T.IsSymmetric) (hn : finrank ℂ E = n) {i₀ i₁ : Fin n}
    (h₀ : ∀ i, i ≤ i₀) (h₁₀ : i₁ ≠ i₀) {ω : E} (hω : ω ≠ 0) (hTω : T ω = 0) {δ : ℝ}
    (hb : ∀ v, ⟪ω, v⟫_ℂ = 0 → δ * ‖v‖ ^ 2 ≤ (⟪v, T v⟫_ℂ).re) :
    δ ≤ hT.eigenvalues hn i₁ - hT.eigenvalues hn i₀ := by
  have hE0 := lowest_eigenvalue_nonpos hT hn h₀ hω hTω
  have hle : hT.eigenvalues hn i₀ ≤ hT.eigenvalues hn i₁ := hT.eigenvalues_antitone hn (h₀ i₁)
  suffices h : δ ≤ hT.eigenvalues hn i₁ by linarith
  obtain ⟨a, b, hab, horth⟩ : ∃ a b : ℂ, 0 < ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧
      a * ⟪ω, hT.eigenvectorBasis hn i₀⟫_ℂ + b * ⟪ω, hT.eigenvectorBasis hn i₁⟫_ℂ = 0 := by
    by_cases hz : ⟪ω, hT.eigenvectorBasis hn i₁⟫_ℂ = 0
    · exact ⟨0, 1, by norm_num, by simp [hz]⟩
    · refine ⟨⟪ω, hT.eigenvectorBasis hn i₁⟫_ℂ, -⟪ω, hT.eigenvectorBasis hn i₀⟫_ℂ, ?_, by ring⟩
      have : 0 < ‖⟪ω, hT.eigenvectorBasis hn i₁⟫_ℂ‖ := norm_pos_iff.mpr hz
      positivity
  obtain ⟨hform, hnorm⟩ := form_two_eigenvectors hT hn h₁₀.symm a b
  have h := hb (a • hT.eigenvectorBasis hn i₀ + b • hT.eigenvectorBasis hn i₁)
    (by simpa only [inner_add_right, inner_smul_right] using horth)
  rw [hform, hnorm] at h
  have ha : 0 ≤ ‖a‖ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hle ha]

end PhysProof.SpectralGap

assert_pure_kernel PhysProof.SpectralGap.gap_ge_of_form
