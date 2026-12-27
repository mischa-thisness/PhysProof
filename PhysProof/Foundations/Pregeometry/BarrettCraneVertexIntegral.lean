import PhysProof.Algebra.LieGroup.SU2Haar
import PhysProof.Foundations.Pregeometry.BarrettCraneVertex

/-! Four-valent SU(2) vertex integral — Products of matrix elements integrate to sums of vertex pairings, with Schur orthogonality taken as a hypothesis. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.Pregeometry
open MeasureTheory
open PhysProof.SU2Irreps PhysProof.SU2Recoupling PhysProof.SU2Haar
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity

theorem entry_mul_entry (a b : ℕ) (U : SU2) (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) :
    normalizedMatrix a U i i' * normalizedMatrix b U j j' =
      ∑ l ∈ clebschGordanRange a b, ∑ M : Fin (l + 1), ∑ M' : Fin (l + 1),
        cgEntry a b l i j M * normalizedMatrix l U M M' * cgEntry a b l i' j' M' := by
  have h1 : ∀ l ∈ clebschGordanRange a b,
      (∑ M : Fin (l + 1), ∑ M' : Fin (l + 1),
        cgEntry a b l i j M * normalizedMatrix l U M M' * cgEntry a b l i' j' M') =
      ∑ r : Fin (a + 1), ∑ s : Fin (b + 1),
        normalizedMatrix a U i r * normalizedMatrix b U j s *
          ∑ M' : Fin (l + 1), cgEntry a b l r s M' * cgEntry a b l i' j' M' := by
    intro l _
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, cgEntry_equivariant, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun M' _ => ?_
    ring
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ r : Fin (a + 1),
      (∑ l ∈ clebschGordanRange a b, ∑ s : Fin (b + 1),
        normalizedMatrix a U i r * normalizedMatrix b U j s *
          ∑ M' : Fin (l + 1), cgEntry a b l r s M' * cgEntry a b l i' j' M') =
      ∑ s : Fin (b + 1), normalizedMatrix a U i r * normalizedMatrix b U j s *
        (if r = i' ∧ s = j' then 1 else 0) := by
    intro r
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum, cgEntry_completeness]
  rw [Finset.sum_congr rfl fun r _ => h2 r]
  rw [Finset.sum_eq_single i' (by intro r _ hr; simp [hr]) (by simp)]
  rw [Finset.sum_eq_single j' (by intro s _ hs; simp [hs]) (by simp)]
  simp

private theorem integral_sum3 (S : Finset ℕ)
    (F : (l : ℕ) → Fin (l + 1) → Fin (l + 1) → SU2 → ℂ)
    (hF : ∀ l M M', Continuous (F l M M')) :
    (∫ U, ∑ l ∈ S, ∑ M : Fin (l + 1), ∑ M' : Fin (l + 1), F l M M' U ∂su2Haar) =
      ∑ l ∈ S, ∑ M : Fin (l + 1), ∑ M' : Fin (l + 1), ∫ U, F l M M' U ∂su2Haar := by
  rw [integral_finsetSum _ fun l _ => integrable_of_continuous
    (continuous_finsetSum _ fun M _ => continuous_finsetSum _ fun M' _ => hF l M M')]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun M _ => integrable_of_continuous
    (continuous_finsetSum _ fun M' _ => hF l M M')]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [integral_finsetSum _ fun M' _ => integrable_of_continuous (hF l M M')]

theorem integral_triple_of_orthogonality
    (hortho : ∀ (n m : ℕ) (i j : Fin (n + 1)) (k l : Fin (m + 1)),
      ∫ U, normalizedMatrix n U i j * star (normalizedMatrix m U k l) ∂su2Haar =
        if n = m ∧ i.val = k.val ∧ j.val = l.val then ((n : ℂ) + 1)⁻¹ else 0)
    (l c d : ℕ) (M M' : Fin (l + 1)) (p p' : Fin (c + 1)) (q q' : Fin (d + 1)) :
    ∫ U, normalizedMatrix l U M M' *
        (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q')) ∂su2Haar =
      ((l : ℂ) + 1)⁻¹ * (cgEntry c d l p q M * cgEntry c d l p' q' M') := by
  have hexp : ∀ U : SU2, normalizedMatrix l U M M' *
        (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q')) =
      ∑ k ∈ clebschGordanRange c d, ∑ N : Fin (k + 1), ∑ N' : Fin (k + 1),
        (cgEntry c d k p q N * cgEntry c d k p' q' N') *
          (normalizedMatrix l U M M' * star (normalizedMatrix k U N N')) := by
    intro U
    rw [← star_mul', entry_mul_entry c d U p p' q q', star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N _ => ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun N' _ => ?_
    rw [star_mul', star_mul', cgEntry_star, cgEntry_star]
    ring
  simp_rw [hexp]
  rw [integral_sum3 _ (fun k N N' U => (cgEntry c d k p q N * cgEntry c d k p' q' N') *
    (normalizedMatrix l U M M' * star (normalizedMatrix k U N N'))) fun k N N' =>
      continuous_const.mul ((continuous_entry l M M').mul (continuous_entry k N N').star)]
  simp_rw [integral_const_mul, hortho]
  rw [Finset.sum_eq_single l]
  · rw [Finset.sum_eq_single M]
    · rw [Finset.sum_eq_single M']
      · simp [mul_comm]
      · intro N' _ hN'
        rw [if_neg fun h => hN' (Fin.ext h.2.2.symm), mul_zero]
      · simp
    · intro N _ hN
      refine Finset.sum_eq_zero fun N' _ => ?_
      rw [if_neg fun h => hN (Fin.ext h.2.1.symm), mul_zero]
    · simp
  · intro k _ hk
    refine Finset.sum_eq_zero fun N _ => Finset.sum_eq_zero fun N' _ => ?_
    rw [if_neg fun h => hk h.1.symm, mul_zero]
  · intro hl
    have hnt : ¬ triangleAdmissible c d l := fun h =>
      hl ((triangleAdmissible_iff_mem_clebschGordanRange c d l).mp h)
    simp [cgEntry_of_not_admissible hnt]

theorem integral_vertex_of_orthogonality
    (hortho : ∀ (n m : ℕ) (i j : Fin (n + 1)) (k l : Fin (m + 1)),
      ∫ U, normalizedMatrix n U i j * star (normalizedMatrix m U k l) ∂su2Haar =
        if n = m ∧ i.val = k.val ∧ j.val = l.val then ((n : ℂ) + 1)⁻¹ else 0)
    (a b c d : ℕ) (i i' : Fin (a + 1)) (j j' : Fin (b + 1))
    (p p' : Fin (c + 1)) (q q' : Fin (d + 1)) :
    ∫ U, normalizedMatrix a U i i' * normalizedMatrix b U j j' *
        (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q')) ∂su2Haar =
      ∑ l ∈ clebschGordanRange a b, ((l : ℂ) + 1)⁻¹ *
        (vertexPairing l a b c d i j p q * vertexPairing l a b c d i' j' p' q') := by
  have hexp : ∀ U : SU2, normalizedMatrix a U i i' * normalizedMatrix b U j j' *
        (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q')) =
      ∑ l ∈ clebschGordanRange a b, ∑ M : Fin (l + 1), ∑ M' : Fin (l + 1),
        (cgEntry a b l i j M * cgEntry a b l i' j' M') *
          (normalizedMatrix l U M M' *
            (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q'))) := by
    intro U
    rw [entry_mul_entry a b U i i' j j', Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun M _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun M' _ => ?_
    ring
  simp_rw [hexp]
  rw [integral_sum3 _ (fun l M M' U => (cgEntry a b l i j M * cgEntry a b l i' j' M') *
    (normalizedMatrix l U M M' *
      (star (normalizedMatrix c U p p') * star (normalizedMatrix d U q q')))) fun l M M' =>
      continuous_const.mul ((continuous_entry l M M').mul
        ((continuous_entry c p p').star.mul (continuous_entry d q q').star))]
  simp_rw [integral_const_mul, integral_triple_of_orthogonality hortho]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold vertexPairing
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun M' _ => ?_
  ring

end PhysProof.Pregeometry
