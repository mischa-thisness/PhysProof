import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Topology.ContinuousMap.ContinuousSqrt
import PhysProof.Util.AssertPureKernel

/-! Vertex Volume Operator — The operator c·√|q| for the triple product q of three commuting triples of Hermitian matrices. It is Hermitian and, for c ≥ 0, positive. One triple of edges, with no gauge invariance required. -/

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace PhysProof.Pregeometry.VertexVolume

variable {n : Type*} [Fintype n] [DecidableEq n]

structure FluxTriple (J : Fin 3 → Fin 3 → Matrix n n ℂ) : Prop where
  isHermitian : ∀ a i, (J a i).IsHermitian
  commute : ∀ a b, a ≠ b → ∀ i j, Commute (J a i) (J b j)

def tripleProduct (J : Fin 3 → Fin 3 → Matrix n n ℂ) : Matrix n n ℂ :=
  ∑ σ : Equiv.Perm (Fin 3), ((Equiv.Perm.sign σ : ℤ) : ℂ) • (J 0 (σ 0) * J 1 (σ 1) * J 2 (σ 2))

noncomputable def volumeOperator (c : ℝ) (J : Fin 3 → Fin 3 → Matrix n n ℂ) : Matrix n n ℂ :=
  cfc (fun x : ℝ => c * Real.sqrt |x|) (tripleProduct J)

theorem tripleProduct_isHermitian {J : Fin 3 → Fin 3 → Matrix n n ℂ} (hJ : FluxTriple J) :
    (tripleProduct J).IsHermitian := by
  unfold tripleProduct
  rw [Matrix.isHermitian_iff_isSelfAdjoint]
  refine isSelfAdjoint_sum _ fun σ _ => ?_
  have h01 : J 0 (σ 0) * J 1 (σ 1) = J 1 (σ 1) * J 0 (σ 0) :=
    (hJ.commute 0 1 (by decide) (σ 0) (σ 1)).eq
  have h02 : J 0 (σ 0) * J 2 (σ 2) = J 2 (σ 2) * J 0 (σ 0) :=
    (hJ.commute 0 2 (by decide) (σ 0) (σ 2)).eq
  have h12 : J 1 (σ 1) * J 2 (σ 2) = J 2 (σ 2) * J 1 (σ 1) :=
    (hJ.commute 1 2 (by decide) (σ 1) (σ 2)).eq
  rw [IsSelfAdjoint, star_smul, star_mul, star_mul,
    (hJ.isHermitian 0 (σ 0)).star_eq, (hJ.isHermitian 1 (σ 1)).star_eq,
    (hJ.isHermitian 2 (σ 2)).star_eq]
  have hstar : star (((Equiv.Perm.sign σ : ℤ) : ℂ)) = ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    simp
  rw [hstar]
  congr 1
  calc
    J 2 (σ 2) * (J 1 (σ 1) * J 0 (σ 0))
      = J 2 (σ 2) * (J 0 (σ 0) * J 1 (σ 1)) := by rw [← h01]
    _ = (J 2 (σ 2) * J 0 (σ 0)) * J 1 (σ 1) := by rw [← mul_assoc]
    _ = (J 0 (σ 0) * J 2 (σ 2)) * J 1 (σ 1) := by rw [← h02]
    _ = J 0 (σ 0) * (J 2 (σ 2) * J 1 (σ 1)) := by rw [mul_assoc]
    _ = J 0 (σ 0) * (J 1 (σ 1) * J 2 (σ 2)) := by rw [← h12]
    _ = J 0 (σ 0) * J 1 (σ 1) * J 2 (σ 2) := by rw [← mul_assoc]

theorem volumeOperator_isHermitian (c : ℝ) (J : Fin 3 → Fin 3 → Matrix n n ℂ) :
    (volumeOperator c J).IsHermitian := by
  unfold volumeOperator
  exact (cfc_predicate (fun x : ℝ => c * Real.sqrt |x|) (tripleProduct J)).isHermitian

theorem volumeOperator_posSemidef {c : ℝ} (hc : 0 ≤ c) (J : Fin 3 → Fin 3 → Matrix n n ℂ) :
    (volumeOperator c J).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef, volumeOperator]
  exact cfc_nonneg fun x _ => mul_nonneg hc (Real.sqrt_nonneg _)

theorem volumeOperator_pow_four (c : ℝ) {J : Fin 3 → Fin 3 → Matrix n n ℂ} (hJ : FluxTriple J) :
    volumeOperator c J ^ 4 = ((c ^ 4 : ℝ) : ℂ) • tripleProduct J ^ 2 := by
  have hH : IsSelfAdjoint (tripleProduct J) := (tripleProduct_isHermitian hJ).isSelfAdjoint
  rw [volumeOperator,
    ← cfc_pow (fun x : ℝ => c * Real.sqrt |x|) 4 (tripleProduct J) (by fun_prop) hH]
  have hfun : (fun x : ℝ => (c * Real.sqrt |x|) ^ 4) = (fun x : ℝ => c ^ 4 * x ^ 2) := by
    funext x
    rw [mul_pow]
    have hsq : Real.sqrt |x| ^ 4 = x ^ 2 := by
      have h2 : Real.sqrt |x| ^ 2 = |x| := Real.sq_sqrt (abs_nonneg x)
      calc
        Real.sqrt |x| ^ 4 = (Real.sqrt |x| ^ 2) ^ 2 := by ring
        _ = |x| ^ 2 := by rw [h2]
        _ = x ^ 2 := sq_abs x
    rw [hsq]
  rw [hfun, cfc_const_mul (c ^ 4) (fun x : ℝ => x ^ 2) (tripleProduct J) (by fun_prop),
    cfc_pow_id (R := ℝ) (tripleProduct J) 2 hH]
  ext i j
  simp [Complex.real_smul]

section PauliWitness

open scoped Kronecker

private def pauli (k : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k.val with
  | 0 => Matrix.of fun i j => match i.val, j.val with
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => 0
  | 1 => Matrix.of fun i j => match i.val, j.val with
      | 0, 1 => -Complex.I
      | 1, 0 => Complex.I
      | _, _ => 0
  | _ => Matrix.of fun i j => match i.val, j.val with
      | 0, 0 => 1
      | 1, 1 => -1
      | _, _ => 0

private lemma pauli_isHermitian (i : Fin 3) : (pauli i).IsHermitian := by
  fin_cases i <;>
    · ext r c
      fin_cases r <;> fin_cases c <;> simp [pauli, Matrix.conjTranspose_apply]

private def pauliTriple (a i : Fin 3) :
    Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ :=
  match a.val with
  | 0 => pauli i ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  | 1 => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (pauli i ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ))
  | _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauli i)

private lemma pauliTriple_fluxTriple : FluxTriple pauliTriple where
  isHermitian a i := by
    fin_cases a <;>
      · dsimp [pauliTriple]
        simp only [Matrix.IsHermitian, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, (pauli_isHermitian i).eq]
  commute a b hab i j := by
    fin_cases a <;> fin_cases b
    all_goals first
      | exact (hab rfl).elim
      | (dsimp [pauliTriple]
         simp only [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul, mul_one, one_mul])

private lemma pauliTriple_mul_three (i j k : Fin 3) :
    pauliTriple 0 i * pauliTriple 1 j * pauliTriple 2 k =
      pauli i ⊗ₖ (pauli j ⊗ₖ pauli k) := by
  dsimp [pauliTriple]
  simp only [← Matrix.mul_kronecker_mul, mul_one, one_mul]

private lemma tripleProduct_pauliTriple_entry :
    tripleProduct pauliTriple (0, 1, 0) (1, 0, 0) = Complex.I + Complex.I := by
  unfold tripleProduct
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliTriple_mul_three,
    Matrix.kronecker_apply]
  have hsum :
      (∑ σ : Equiv.Perm (Fin 3),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (pauli (σ 0) 0 1 * (pauli (σ 1) 1 0 * pauli (σ 2) 0 0))) =
      ∑ σ ∈ ({1, Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3))),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          (pauli (σ 0) 0 1 * (pauli (σ 1) 1 0 * pauli (σ 2) 0 0)) := by
    refine (Finset.sum_subset (Finset.subset_univ _) fun σ _ hσ => ?_).symm
    have h2 : σ 2 ≠ 2 := by
      intro h2
      have h0 : σ 0 = 0 ∨ σ 0 = 1 := by
        have hne : σ 0 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
        rcases (by omega : (σ 0).val = 0 ∨ (σ 0).val = 1 ∨ (σ 0).val = 2) with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Fin.ext h)
        · exact absurd (Fin.ext h) hne
      rcases h0 with h0 | h0
      · have h1 : σ 1 = 1 := by
          have h10 : σ 1 ≠ 0 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
          have h12 : σ 1 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
          rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1 ∨ (σ 1).val = 2) with h | h | h
          · exact absurd (Fin.ext h) h10
          · exact Fin.ext h
          · exact absurd (Fin.ext h) h12
        apply hσ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        left
        ext x
        fin_cases x <;> simp [h0, h1, h2]
      · have h1 : σ 1 = 0 := by
          have h11 : σ 1 ≠ 1 := fun h => absurd (σ.injective (h.trans h0.symm)) (by decide)
          have h12 : σ 1 ≠ 2 := fun h => absurd (σ.injective (h.trans h2.symm)) (by decide)
          rcases (by omega : (σ 1).val = 0 ∨ (σ 1).val = 1 ∨ (σ 1).val = 2) with h | h | h
          · exact Fin.ext h
          · exact absurd (Fin.ext h) h11
          · exact absurd (Fin.ext h) h12
        apply hσ
        simp only [Finset.mem_insert, Finset.mem_singleton]
        right
        ext x
        fin_cases x <;> simp [h0, h1, h2, Equiv.swap_apply_def]
    rcases (by omega : (σ 2).val = 0 ∨ (σ 2).val = 1 ∨ (σ 2).val = 2) with h | h | h
    · rw [show σ 2 = 0 from Fin.ext h]; simp [pauli]
    · rw [show σ 2 = 1 from Fin.ext h]; simp [pauli]
    · exact absurd (Fin.ext h) h2
  have hne : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap (0 : Fin 3) 1 := by
    intro h
    have h0 : (1 : Equiv.Perm (Fin 3)) 0 = Equiv.swap (0 : Fin 3) 1 0 := congrArg (fun e => e 0) h
    simp at h0
  rw [hsum, Finset.sum_pair hne]
  have hswap2 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 3) ≠ 1), hswap2, pauli]

end PauliWitness

theorem exists_fluxTriple_tripleProduct_ne_zero :
    ∃ J : Fin 3 → Fin 3 → Matrix (Fin 2 × Fin 2 × Fin 2) (Fin 2 × Fin 2 × Fin 2) ℂ,
      FluxTriple J ∧ tripleProduct J ≠ 0 := by
  refine ⟨pauliTriple, pauliTriple_fluxTriple, fun h => ?_⟩
  have h0 : tripleProduct pauliTriple (0, 1, 0) (1, 0, 0) = 0 := by
    rw [h]
    rfl
  rw [tripleProduct_pauliTriple_entry, ← two_mul] at h0
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero h0

end PhysProof.Pregeometry.VertexVolume

assert_pure_kernel PhysProof.Pregeometry.VertexVolume.tripleProduct_isHermitian
assert_pure_kernel PhysProof.Pregeometry.VertexVolume.volumeOperator_isHermitian
assert_pure_kernel PhysProof.Pregeometry.VertexVolume.volumeOperator_posSemidef
assert_pure_kernel PhysProof.Pregeometry.VertexVolume.volumeOperator_pow_four
assert_pure_kernel PhysProof.Pregeometry.VertexVolume.exists_fluxTriple_tripleProduct_ne_zero
