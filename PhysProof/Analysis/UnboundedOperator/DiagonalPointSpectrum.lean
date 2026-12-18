import PhysProof.Analysis.UnboundedOperator.DiagonalOperatorSpectrum
import Mathlib.NumberTheory.LSeries.ZetaZeros
import Mathlib.Util.AssertNoSorry

/-! Diagonal Point Spectrum — Proves every countable S ⊆ ℝ embeds in the point spectrum of a self-adjoint diagonal operator on ℓ²(ℕ, ℂ). -/

noncomputable section

namespace PhysProof

namespace UnboundedOperator

theorem exists_selfAdjoint_diag_pointSpectrum_superset (S : Set ℝ)
    (hS : S.Countable) :
    ∃ lam : ℕ → ℝ, (diagOpMax lam).IsSelfAdjoint ∧
      ∀ t ∈ S, (t : ℂ) ∈ (diagOpMax lam).pointSpectrum := by
  obtain ⟨lam, hsub⟩ := Set.countable_iff_exists_subset_range.mp hS
  refine ⟨lam, diagOpMax_isSelfAdjoint lam, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := hsub ht
  exact diagOpMax_lam_mem_pointSpectrum lam k

theorem exists_selfAdjoint_pointSpectrum_superset (S : Set ℝ)
    (hS : S.Countable) :
    ∃ T : UnboundedOperator DiagH, T.IsSelfAdjoint ∧
      ∀ t ∈ S, (t : ℂ) ∈ T.pointSpectrum := by
  obtain ⟨lam, hsa, hmem⟩ := exists_selfAdjoint_diag_pointSpectrum_superset S hS
  exact ⟨diagOpMax lam, hsa, hmem⟩

theorem countable_riemannZetaZeros : riemannZetaZeros.Countable :=
  (HereditarilyLindelofSpace.isLindelof riemannZetaZeros).countable_of_isDiscrete
    isDiscrete_riemannZetaZeros

theorem countable_im_riemannZetaZeros :
    (Complex.im '' riemannZetaZeros).Countable :=
  countable_riemannZetaZeros.image Complex.im

noncomputable def zetaOrdinateEnum : ℕ → ℝ :=
  Classical.choose
    (Set.countable_iff_exists_subset_range.mp countable_im_riemannZetaZeros)

theorem zetaOrdinateEnum_covers :
    Complex.im '' riemannZetaZeros ⊆ Set.range zetaOrdinateEnum :=
  Classical.choose_spec
    (Set.countable_iff_exists_subset_range.mp countable_im_riemannZetaZeros)

noncomputable def zetaDiagonalOperator : UnboundedOperator DiagH :=
  diagOpMax zetaOrdinateEnum

theorem zetaDiagonalOperator_isSelfAdjoint :
    zetaDiagonalOperator.IsSelfAdjoint :=
  diagOpMax_isSelfAdjoint zetaOrdinateEnum

theorem zetaZero_im_mem_pointSpectrum {s : ℂ} (hs : riemannZeta s = 0) :
    (s.im : ℂ) ∈ zetaDiagonalOperator.pointSpectrum := by
  have hmem : s.im ∈ Complex.im '' riemannZetaZeros :=
    ⟨s, mem_riemannZetaZeros.mpr hs, rfl⟩
  obtain ⟨k, hk⟩ := zetaOrdinateEnum_covers hmem
  rw [← hk]
  exact diagOpMax_lam_mem_pointSpectrum zetaOrdinateEnum k

example : ∃ T : UnboundedOperator DiagH, T.IsSelfAdjoint ∧
    ∀ t ∈ Set.range (fun n : ℕ => (n : ℝ)), (t : ℂ) ∈ T.pointSpectrum :=
  exists_selfAdjoint_pointSpectrum_superset _ (Set.countable_range _)

example : ∃ lam : ℕ → ℝ, (diagOpMax lam).IsSelfAdjoint ∧
    ∀ t ∈ (∅ : Set ℝ), (t : ℂ) ∈ (diagOpMax lam).pointSpectrum :=
  exists_selfAdjoint_diag_pointSpectrum_superset ∅ Set.countable_empty

end UnboundedOperator

end PhysProof

namespace PhysProof.UnboundedOperator
assert_no_sorry exists_selfAdjoint_diag_pointSpectrum_superset
assert_no_sorry exists_selfAdjoint_pointSpectrum_superset
assert_no_sorry countable_riemannZetaZeros
assert_no_sorry countable_im_riemannZetaZeros
assert_no_sorry zetaZero_im_mem_pointSpectrum
end PhysProof.UnboundedOperator
