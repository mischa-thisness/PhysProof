import PhysProof.Algebra.LieGroup.SU2Haar

/-! Schur orthogonality for SU(2) — Haar integrals of products of spin matrix elements. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Haar
open MeasureTheory
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity

def entryAverage (n m : ℕ) (j : Fin (n + 1)) (l : Fin (m + 1)) :
    Matrix (Fin (n + 1)) (Fin (m + 1)) ℂ :=
  fun i k => ∫ U, normalizedMatrix n U i j * star (normalizedMatrix m U k l) ∂su2Haar

private theorem conjTranspose_mul_self (n : ℕ) (U : SU2) :
    (normalizedMatrix n U).conjTranspose * normalizedMatrix n U = 1 :=
  mul_eq_one_comm.mp (normalizedMatrix_mul_conjTranspose n U)

private theorem integrable_entry_mul_star (n m : ℕ) (i j : Fin (n + 1)) (k l : Fin (m + 1)) :
    Integrable (fun U => normalizedMatrix n U i j * star (normalizedMatrix m U k l)) su2Haar :=
  integrable_of_continuous ((continuous_entry n i j).mul (continuous_entry m k l).star)

private theorem entryAverage_invariant (n m : ℕ) (j : Fin (n + 1)) (l : Fin (m + 1)) (V : SU2) :
    entryAverage n m j l =
      normalizedMatrix n V * entryAverage n m j l * (normalizedMatrix m V).conjTranspose := by
  ext i k
  have hinv := integral_mul_left_eq_self (μ := su2Haar)
    (fun U => normalizedMatrix n U i j * star (normalizedMatrix m U k l)) V
  have hexp : ∀ U : SU2,
      normalizedMatrix n (V * U) i j * star (normalizedMatrix m (V * U) k l) =
        ∑ b : Fin (m + 1), ∑ a : Fin (n + 1),
          normalizedMatrix n V i a * star (normalizedMatrix m V k b) *
            (normalizedMatrix n U a j * star (normalizedMatrix m U b l)) := by
    intro U
    rw [normalizedMatrix_mul, normalizedMatrix_mul, Matrix.mul_apply, Matrix.mul_apply,
      star_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
    rw [star_mul']
    ring
  change (∫ U, normalizedMatrix n U i j * star (normalizedMatrix m U k l) ∂su2Haar) = _
  rw [← hinv]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
    (integrable_entry_mul_star n m a j b l).const_mul _]
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_finsetSum _ fun a _ => (integrable_entry_mul_star n m a j b l).const_mul _,
    Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_const_mul, Matrix.conjTranspose_apply]
  change _ = normalizedMatrix n V i a *
    (∫ U, normalizedMatrix n U a j * star (normalizedMatrix m U b l) ∂su2Haar) * _
  ring

private theorem entryAverage_equivariant (n m : ℕ) (j : Fin (n + 1)) (l : Fin (m + 1)) (V : SU2) :
    entryAverage n m j l * normalizedMatrix m V = normalizedMatrix n V * entryAverage n m j l := by
  conv_lhs => rw [entryAverage_invariant n m j l V]
  rw [Matrix.mul_assoc, conjTranspose_mul_self, Matrix.mul_one]

def entryIntertwiner (n m : ℕ) (j : Fin (n + 1)) (l : Fin (m + 1)) :
    Representation.IntertwiningMap (normalizedRepresentation m) (normalizedRepresentation n) :=
  { (entryAverage n m j l).mulVecLin with
    isIntertwining' V := by
      apply LinearMap.ext
      intro v
      change (entryAverage n m j l).mulVec (normalizedAction m V v) =
        normalizedAction n V ((entryAverage n m j l).mulVec v)
      rw [normalizedAction_matrix, normalizedAction_matrix, Matrix.mulVec_mulVec,
        Matrix.mulVec_mulVec, entryAverage_equivariant] }

theorem entryAverage_eq_zero_of_ne (n m : ℕ) (hne : n ≠ m) (j : Fin (n + 1)) (l : Fin (m + 1)) :
    entryAverage n m j l = 0 := by
  let _ := normalizedRepresentation_irreducible n
  let _ := normalizedRepresentation_irreducible m
  rcases Representation.IsIrreducible.bijective_or_eq_zero (entryIntertwiner n m j l) with h | h
  · have he := (LinearEquiv.ofBijective (entryIntertwiner n m j l).toLinearMap h).finrank_eq
    simp only [Vec, Module.finrank_pi, Fintype.card_fin] at he
    exact (hne (Nat.add_right_cancel he).symm).elim
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    have he := congrArg (fun f => f.toLinearMap v) h
    change (entryAverage n m j l).mulVec v = 0 at he
    change (entryAverage n m j l).mulVec v = (0 : Matrix _ _ ℂ).mulVec v
    rw [Matrix.zero_mulVec]
    exact he

theorem entryAverage_scalar (n : ℕ) (j l : Fin (n + 1)) :
    ∃ c : ℂ, entryAverage n n j l = c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) := by
  let _ := normalizedRepresentation_irreducible n
  obtain ⟨c, hc⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := normalizedRepresentation n)).2 (entryIntertwiner n n j l)
  refine ⟨c, ?_⟩
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro v
  have he := congrArg (fun f => f.toLinearMap v) hc
  simpa [Representation.IntertwiningMap.algebraMap_apply,
    Representation.IntertwiningMap.smul_apply, Matrix.mulVecLin_apply] using! he.symm

theorem entryAverage_trace (n : ℕ) (j l : Fin (n + 1)) :
    ∑ i : Fin (n + 1), entryAverage n n j l i i = if j = l then 1 else 0 := by
  unfold entryAverage
  rw [← integral_finsetSum _ fun i _ => integrable_entry_mul_star n n i j i l]
  have hpt : ∀ U : SU2, (∑ i : Fin (n + 1),
      normalizedMatrix n U i j * star (normalizedMatrix n U i l)) = if j = l then 1 else 0 := by
    intro U
    have h := congrFun (congrFun (conjTranspose_mul_self n U) l) j
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simp only [Matrix.conjTranspose_apply] at h
    simp_rw [mul_comm (normalizedMatrix n U _ j)]
    rw [h]
    simp [eq_comm]
  simp_rw [hpt]
  simp

theorem integral_entry_mul_star (n m : ℕ) (i j : Fin (n + 1)) (k l : Fin (m + 1)) :
    ∫ U, normalizedMatrix n U i j * star (normalizedMatrix m U k l) ∂su2Haar =
      if n = m ∧ i.val = k.val ∧ j.val = l.val then ((n : ℂ) + 1)⁻¹ else 0 := by
  by_cases hnm : n = m
  · subst hnm
    obtain ⟨c, hc⟩ := entryAverage_scalar n j l
    have htr := entryAverage_trace n j l
    rw [hc] at htr
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at htr
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    change entryAverage n n j l i k = _
    rw [hc, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hjl : j = l
    · rw [ite_eq_left hjl] at htr
      by_cases hik : i = k
      · rw [ite_eq_left hik, ite_eq_left ⟨rfl, congrArg _ hik, congrArg _ hjl⟩, mul_one]
        exact eq_inv_of_mul_eq_one_right htr
      · rw [ite_eq_right hik, ite_eq_right fun h => hik (Fin.ext h.2.1), mul_zero]
    · rw [ite_eq_right hjl] at htr
      rw [(mul_eq_zero.mp htr).resolve_left hn, zero_mul,
        ite_eq_right fun h => hjl (Fin.ext h.2.2)]
  · rw [ite_eq_right fun h => hnm h.1]
    exact congrFun (congrFun (entryAverage_eq_zero_of_ne n m hnm j l) i) k

end PhysProof.SU2Haar
