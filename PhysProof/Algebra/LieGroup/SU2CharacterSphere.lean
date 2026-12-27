import PhysProof.Algebra.LieGroup.SU2Haar
import PhysProof.Algebra.LieGroup.SU2Recoupling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-! SU(2) characters as kernels on the three-sphere — Chebyshev form, sine quotient, product rule. -/

noncomputable section
open scoped BigOperators
namespace PhysProof.SU2Haar
open PhysProof.SU2Irreps PhysProof.SU2Recoupling
open PhysProof.SU2PolynomialRepresentation PhysProof.SU2PolynomialUnitarity
open PhysProof.SpecialUnitaryGroup.SU2

theorem su2Character_conj (n : ℕ) (g U : SU2) :
    su2Character n (g * U * g⁻¹) = su2Character n U := by
  unfold su2Character
  rw [normalizedMatrix_mul, Matrix.trace_mul_comm, ← normalizedMatrix_mul, ← mul_assoc,
    inv_mul_cancel, one_mul]

theorem su2Character_inv_eq_star (n : ℕ) (U : SU2) :
    su2Character n U⁻¹ = star (su2Character n U) := by
  unfold su2Character
  rw [normalizedMatrix_inv, Matrix.trace_conjTranspose]

theorem normalizedMatrix_zero_eq (U : SU2) : normalizedMatrix 0 U = 1 := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change (normalizedMatrix 0 U).mulVec v = (1 : Matrix (Fin 1) (Fin 1) ℂ).mulVec v
  rw [Matrix.one_mulVec, ← normalizedAction_matrix, degree_zero_control]

theorem normalizedMatrix_one_eq (U : SU2) : normalizedMatrix 1 U = U.val := by
  apply Matrix.toLin'.injective
  refine LinearMap.ext fun v => ?_
  change (normalizedMatrix 1 U).mulVec v = U.val.mulVec v
  rw [← normalizedAction_matrix, degree_one_control]

theorem su2Character_zero (U : SU2) : su2Character 0 U = 1 := by
  rw [su2Character, normalizedMatrix_zero_eq]
  simp

theorem su2Character_one (U : SU2) : su2Character 1 U = U.val.trace := by
  rw [su2Character, normalizedMatrix_one_eq]

private theorem character_component (a b k : ℕ) (hk : triangleAdmissible a b k) (U : SU2) :
    su2Character k U =
      ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ l : Fin (k + 1),
        ∑ i' : Fin (a + 1), ∑ j' : Fin (b + 1),
          normalizedMatrix a U i i' * normalizedMatrix b U j j' *
            (cgEntry a b k i j l * cgEntry a b k i' j' l) := by
  have h (i : Fin (a + 1)) (j : Fin (b + 1)) (l : Fin (k + 1)) :
      (∑ i' : Fin (a + 1), ∑ j' : Fin (b + 1),
          normalizedMatrix a U i i' * normalizedMatrix b U j j' *
            (cgEntry a b k i j l * cgEntry a b k i' j' l)) =
        ∑ l' : Fin (k + 1), normalizedMatrix k U l' l *
          (cgEntry a b k i j l * cgEntry a b k i j l') := by
    have he := congrArg (cgEntry a b k i j l * ·) (cgEntry_equivariant a b k U i j l)
    simp only [Finset.mul_sum] at he
    calc _ = ∑ i' : Fin (a + 1), ∑ j' : Fin (b + 1), cgEntry a b k i j l *
          (normalizedMatrix a U i i' * normalizedMatrix b U j j' * cgEntry a b k i' j' l) :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := he.symm
      _ = _ := Finset.sum_congr rfl fun _ _ => by ring
  simp only [h]
  calc su2Character k U = ∑ l : Fin (k + 1), ∑ l' : Fin (k + 1),
        normalizedMatrix k U l' l * (if k = k ∧ l.val = l'.val then 1 else 0) := by
        unfold su2Character Matrix.trace
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_eq_single l]
        · simp
        · intro l' _ hne
          have : l.val ≠ l'.val := fun hv => hne (Fin.ext hv.symm)
          simp [this]
        · simp
    _ = ∑ l : Fin (k + 1), ∑ l' : Fin (k + 1), ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
        normalizedMatrix k U l' l * (cgEntry a b k i j l * cgEntry a b k i j l') := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [← cgEntry_orthogonality a b k k l l' hk]
        simp only [Finset.mul_sum]
    _ = ∑ l : Fin (k + 1), ∑ i : Fin (a + 1), ∑ j : Fin (b + 1), ∑ l' : Fin (k + 1),
        normalizedMatrix k U l' l * (cgEntry a b k i j l * cgEntry a b k i j l') := by
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem su2Character_mul (a b : ℕ) (U : SU2) :
    su2Character a U * su2Character b U =
      ∑ k ∈ clebschGordanRange a b, su2Character k U := by
  have hk : ∑ k ∈ clebschGordanRange a b, su2Character k U =
      ∑ k ∈ clebschGordanRange a b, ∑ i : Fin (a + 1), ∑ j : Fin (b + 1),
        ∑ i' : Fin (a + 1), ∑ j' : Fin (b + 1),
          normalizedMatrix a U i i' * normalizedMatrix b U j j' *
            ∑ l : Fin (k + 1), cgEntry a b k i j l * cgEntry a b k i' j' l := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [character_component a b k ((triangleAdmissible_iff_mem_clebschGordanRange a b k).mpr hk) U]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i' _ => Finset.sum_comm
  rw [hk, Finset.sum_comm]
  unfold su2Character Matrix.trace
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hc (i' : Fin (a + 1)) (j' : Fin (b + 1)) :
      (∑ k ∈ clebschGordanRange a b, normalizedMatrix a U i i' * normalizedMatrix b U j j' *
        ∑ l : Fin (k + 1), cgEntry a b k i j l * cgEntry a b k i' j' l) =
      normalizedMatrix a U i i' * normalizedMatrix b U j j' *
        (if i = i' ∧ j = j' then 1 else 0) := by
    rw [← Finset.mul_sum, cgEntry_completeness]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := clebschGordanRange a b), hc]
  rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp
  · intro j' _ hne
    simp [hne.symm]
  · simp
  · intro i' _ hne
    simp [hne.symm]
  · simp

theorem clebschGordanRange_one_succ (n : ℕ) :
    clebschGordanRange 1 (n + 1) = {n, n + 2} := by
  ext k
  rw [← triangleAdmissible_iff_mem_clebschGordanRange]
  simp only [triangleAdmissible, Finset.mem_insert, Finset.mem_singleton]
  unfold SpinLabel
  omega

theorem su2Character_recurrence (n : ℕ) (U : SU2) :
    su2Character 1 U * su2Character (n + 1) U = su2Character (n + 2) U + su2Character n U := by
  rw [su2Character_mul, clebschGordanRange_one_succ, Finset.sum_pair (by omega), add_comm]

theorem trace_eq_ofReal (U : SU2) : U.val.trace = ((U.val.trace.re : ℝ) : ℂ) := by
  have h := (entries_of_mem U).1
  rw [Matrix.trace_fin_two, h]
  apply Complex.ext <;> simp

theorem su2Character_eq_chebyshev (n : ℕ) (U : SU2) :
    su2Character n U =
      (((Polynomial.Chebyshev.U ℝ n).eval (U.val.trace.re / 2) : ℝ) : ℂ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [su2Character_zero]
  | one =>
    rw [su2Character_one, trace_eq_ofReal]
    simp [Polynomial.Chebyshev.U_one]
    ring
  | more n ih0 ih1 =>
    have hr : su2Character (n + 2) U =
        su2Character 1 U * su2Character (n + 1) U - su2Character n U := by
      rw [su2Character_recurrence]; ring
    have hU : Polynomial.Chebyshev.U ℝ ((n + 2 : ℕ) : ℤ) =
        2 * Polynomial.X * Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ) -
          Polynomial.Chebyshev.U ℝ (n : ℤ) := by
      push_cast
      exact Polynomial.Chebyshev.U_add_two ℝ n
    rw [hr, ih0, ih1, su2Character_one, trace_eq_ofReal U, hU]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat,
      Complex.ofReal_re]
    push_cast
    ring

theorem star_su2Character (n : ℕ) (U : SU2) : star (su2Character n U) = su2Character n U := by
  rw [su2Character_eq_chebyshev]
  exact Complex.conj_ofReal _

theorem su2Character_inv (n : ℕ) (U : SU2) : su2Character n U⁻¹ = su2Character n U := by
  rw [su2Character_inv_eq_star, star_su2Character]

theorem half_trace_mul_inv (g h : SU2) :
    ((g * h⁻¹).val.trace).re / 2 =
      inner ℝ (toSphere g : EuclideanSpace ℝ (Fin 4)) (toSphere h : EuclideanSpace ℝ (Fin 4)) := by
  obtain ⟨g11, g10⟩ := entries_of_mem g
  obtain ⟨h11, h10⟩ := entries_of_mem h
  change ((g.val * h.val.conjTranspose).trace).re / 2 = inner ℝ (toR4 g) (toR4 h)
  rw [Matrix.trace_fin_two, PiLp.inner_apply, Fin.sum_univ_four]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, g11, g10, h11, h10]
  simp [toR4]
  ring

theorem su2Character_mul_inv_eq_sphere (n : ℕ) (g h : SU2) :
    su2Character n (g * h⁻¹) =
      (((Polynomial.Chebyshev.U ℝ n).eval
        (inner ℝ (toSphere g : EuclideanSpace ℝ (Fin 4))
          (toSphere h : EuclideanSpace ℝ (Fin 4))) : ℝ) : ℂ) := by
  rw [su2Character_eq_chebyshev, half_trace_mul_inv]

theorem su2Character_mul_inv_eq_sin (n : ℕ) (g h : SU2) (φ : ℝ)
    (hφ : inner ℝ (toSphere g : EuclideanSpace ℝ (Fin 4))
      (toSphere h : EuclideanSpace ℝ (Fin 4)) = Real.cos φ) (hs : Real.sin φ ≠ 0) :
    su2Character n (g * h⁻¹) = ((Real.sin ((n + 1) * φ) / Real.sin φ : ℝ) : ℂ) := by
  rw [su2Character_mul_inv_eq_sphere, hφ, Complex.ofReal_inj, eq_div_iff hs]
  exact_mod_cast Polynomial.Chebyshev.U_real_cos φ n

end PhysProof.SU2Haar
