import PhysProof.QuantumInfo.Channel

/-! Positive Operator-Valued Measures (POVMs) — Generalized measurements and Born-rule channels. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder RealInnerProductSpace

structure POVM (ι d : Type*) [Fintype ι] [Fintype d] [DecidableEq d] where
  mats : ι → HermitianMat d ℂ
  nonneg : ∀ i, 0 ≤ mats i
  normalized : ∑ i, mats i = 1

namespace POVM

variable {ι d : Type*} [Fintype ι] [Fintype d] [DecidableEq d]

def measure (Λ : POVM ι d) (ρ : MState d) : ProbDistribution ι :=
  ProbDistribution.mk' (fun i => ⟪Λ.mats i, ρ.M⟫)
    (fun i => HermitianMat.inner_ge_zero (Λ.nonneg i) ρ.nonneg)
    (by
      have hlin : (∑ i : ι, ⟪Λ.mats i, ρ.M⟫) = ⟪∑ i : ι, Λ.mats i, ρ.M⟫ := by
        have h1 : ∀ i : ι, ⟪Λ.mats i, ρ.M⟫ = (HermitianMat.innerₗ ρ.M) (Λ.mats i) := fun i =>
          HermitianMat.inner_comm (Λ.mats i) ρ.M
        simp_rw [h1, ← map_sum]
        exact HermitianMat.inner_comm ρ.M _
      rw [hlin, Λ.normalized, HermitianMat.one_inner, ρ.tr])

def measureDiscard [DecidableEq ι] (Λ : POVM ι d) : CPTPMap d ι :=
  CPTPMap.of_kraus_CPTPMap
    (fun p : ι × d => Matrix.of fun (j : ι) (a : d) =>
      if j = p.1 then (Λ.mats p.1).sqrt.mat p.2 a else 0)
    (by
      ext a b
      rw [Fintype.sum_prod_type]
      simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
      have hterm : ∀ i : ι,
          (∑ k : d, ∑ j : ι, star (if j = i then (Λ.mats i).sqrt.mat k a else 0) *
            (if j = i then (Λ.mats i).sqrt.mat k b else 0)) =
          (Λ.mats i).mat a b := fun i => by
        have hj : ∀ k : d,
            (∑ j : ι, star (if j = i then (Λ.mats i).sqrt.mat k a else 0) *
              (if j = i then (Λ.mats i).sqrt.mat k b else 0)) =
            (Λ.mats i).sqrt.mat a k * (Λ.mats i).sqrt.mat k b := fun k => by
          have hite : ∀ j : ι, star (if j = i then (Λ.mats i).sqrt.mat k a else 0) *
              (if j = i then (Λ.mats i).sqrt.mat k b else 0) =
              if j = i then star ((Λ.mats i).sqrt.mat k a) * (Λ.mats i).sqrt.mat k b else 0 := fun j => by
            split_ifs <;> simp
          simp_rw [hite]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          have hh : star ((Λ.mats i).sqrt.mat k a) = (Λ.mats i).sqrt.mat a k := by
            simpa [Matrix.conjTranspose_apply] using congrFun₂ (Λ.mats i).sqrt.H.eq a k
          rw [hh]
        simp_rw [hj]
        have hsq : (Λ.mats i).sqrt.mat * (Λ.mats i).sqrt.mat = (Λ.mats i).mat := by
          simpa [HermitianMat.mat_pow, sq] using
            congrArg HermitianMat.mat (HermitianMat.sqrt_sq (Λ.nonneg i))
        exact congrFun₂ hsq a b
      simp_rw [hterm]
      have hsum : (∑ i : ι, (Λ.mats i).mat a b) = (∑ i : ι, Λ.mats i).mat a b := by
        rw [HermitianMat.mat_finset_sum, Matrix.sum_apply]
      rw [hsum, Λ.normalized, HermitianMat.mat_one])

theorem measureDiscard_apply [DecidableEq ι] (Λ : POVM ι d) (ρ : MState d) :
    Λ.measureDiscard ρ = MState.ofClassical (Λ.measure ρ) := by
  apply MState.ext_m
  ext i j
  rw [CPTPMap.mat_coe_eq_apply_mat]
  unfold measureDiscard CPTPMap.of_kraus_CPTPMap
  simp only [MatrixMap.of_kraus_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  simp only [MState.ofClassical, MState.m, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
    measure, ProbDistribution.mk'_coe]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    have hterm : ∀ x : ι,
        (∑ k : d,
          ((Matrix.of fun (r : ι) (a : d) => if r = x then (Λ.mats x).sqrt.mat k a else 0) *
            ρ.m *
            (Matrix.of fun (r : ι) (a : d) => if r = x then (Λ.mats x).sqrt.mat k a else 0)ᴴ) i i) =
        if x = i then ((Λ.mats i).mat * ρ.m).trace else 0 := fun x => by
      by_cases hxi : x = i
      · subst hxi
        simp only [ite_true, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Matrix.trace, Matrix.diag]
        have hsq : (Λ.mats x).sqrt.mat * (Λ.mats x).sqrt.mat = (Λ.mats x).mat := by
          simpa [HermitianMat.mat_pow, sq] using
            congrArg HermitianMat.mat (HermitianMat.sqrt_sq (Λ.nonneg x))
        have h1 : (∑ k : d, ∑ b : d, (∑ a : d, (Λ.mats x).sqrt.mat k a * ρ.m a b) *
            star ((Λ.mats x).sqrt.mat k b)) =
            ∑ b : d, ∑ a : d, ((Λ.mats x).sqrt.mat * (Λ.mats x).sqrt.mat) b a * ρ.m a b := by
          simp only [Finset.sum_mul, Matrix.mul_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          refine Finset.sum_congr rfl fun k _ => ?_
          have hh : star ((Λ.mats x).sqrt.mat k b) = (Λ.mats x).sqrt.mat b k := by
            simpa [Matrix.conjTranspose_apply] using congrFun₂ (Λ.mats x).sqrt.H.eq b k
          rw [hh]
          ring
        rw [h1, hsq]
      · simp [hxi, Ne.symm hxi, Matrix.mul_apply, Matrix.conjTranspose_apply]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    exact (HermitianMat.inner_eq_trace_rc (Λ.mats i) ρ.M).symm
  · simp only [hij, ite_false]
    apply Finset.sum_eq_zero
    intro x _
    apply Finset.sum_eq_zero
    intro k _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hix : i = x
    · subst hix
      have hjx : j ≠ i := Ne.symm hij
      simp [hjx]
    · simp [hix]

end POVM
