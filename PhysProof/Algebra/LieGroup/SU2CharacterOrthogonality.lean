import PhysProof.Algebra.LieGroup.SU2HaarOrthogonality
import PhysProof.Algebra.LieGroup.SU2CharacterSphere

/-! Orthonormality of SU(2) characters — Haar integrals of character products are 0 or 1. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Haar
open MeasureTheory
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity

theorem integral_su2Character_mul_star (n m : ℕ) :
    ∫ U, su2Character n U * star (su2Character m U) ∂su2Haar = if n = m then 1 else 0 := by
  have hexp (U : SU2) : su2Character n U * star (su2Character m U) =
      ∑ i : Fin (n + 1), ∑ k : Fin (m + 1),
        normalizedMatrix n U i i * star (normalizedMatrix m U k k) := by
    simp only [su2Character, Matrix.trace, Matrix.diag_apply, star_sum, Finset.sum_mul,
      Finset.mul_sum]
    exact Finset.sum_comm
  have hint (i : Fin (n + 1)) (k : Fin (m + 1)) :
      Integrable (fun U => normalizedMatrix n U i i * star (normalizedMatrix m U k k)) su2Haar :=
    integrable_of_continuous ((continuous_entry n i i).mul (continuous_entry m k k).star)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hint i k]
  simp_rw [integral_finsetSum _ fun k _ => hint _ k, integral_entry_mul_star]
  by_cases h : n = m
  · subst h
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hs (i : Fin (n + 1)) : (∑ k : Fin (n + 1),
        if n = n ∧ i.val = k.val ∧ i.val = k.val then ((n : ℂ) + 1)⁻¹ else 0) =
          ((n : ℂ) + 1)⁻¹ := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hne
        have : i.val ≠ k.val := fun hv => hne (Fin.ext hv.symm)
        simp [this]
      · simp
    rw [if_pos rfl, Finset.sum_congr rfl fun i _ => hs i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    exact mul_inv_cancel₀ hn
  · simp [h]

theorem integral_su2Character_mul (n m : ℕ) :
    ∫ U, su2Character n U * su2Character m U ∂su2Haar = if n = m then 1 else 0 := by
  rw [← integral_su2Character_mul_star n m]
  simp only [star_su2Character]

theorem integral_su2Character (n : ℕ) :
    ∫ U, su2Character n U ∂su2Haar = if n = 0 then 1 else 0 := by
  simpa [su2Character_zero] using integral_su2Character_mul n 0

end PhysProof.SU2Haar
