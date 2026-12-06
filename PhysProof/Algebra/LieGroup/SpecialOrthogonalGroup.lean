import PhysProof.Algebra.LieGroup.MatrixLieGroup
import Mathlib.Util.AssertNoSorry

/-! Special Orthogonal Groups — SO(n) as a matrix Lie group with the SU(2) to SO(3) double cover. -/

noncomputable section

namespace PhysProof

def SpecialOrthogonalGroup (n : ℕ) : Type :=
  { A : Matrix (Fin n) (Fin n) ℝ //
    A * Matrix.transpose A = 1 ∧ A.det = 1 }

namespace SpecialOrthogonalGroup

instance instGroup (n : ℕ) : Group (SpecialOrthogonalGroup n) where
  mul A B := ⟨A.val * B.val, by
    constructor
    · rw [Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc B.val, B.prop.1, Matrix.one_mul, A.prop.1]
    · simp [Matrix.det_mul, A.prop.2, B.prop.2]
    ⟩
  one := ⟨1, by
    constructor
    · simp [Matrix.transpose_one]
    · simp
    ⟩
  inv A := ⟨Matrix.transpose A.val, by
    constructor
    · rw [Matrix.transpose_transpose]; exact mul_eq_one_comm.mp A.prop.1
    · rw [Matrix.det_transpose]; exact A.prop.2
    ⟩
  mul_assoc := by
    intro ⟨A, _⟩ ⟨B, _⟩ ⟨C, _⟩
    apply Subtype.ext
    change A * B * C = A * (B * C)
    exact Matrix.mul_assoc A B C
  one_mul := by
    intro ⟨A, _⟩
    apply Subtype.ext
    change 1 * A = A
    exact Matrix.one_mul A
  mul_one := by
    intro ⟨A, _⟩
    apply Subtype.ext
    change A * 1 = A
    exact Matrix.mul_one A
  inv_mul_cancel := by
    intro ⟨A, hA⟩
    apply Subtype.ext
    change A.transpose * A = 1
    exact mul_eq_one_comm.mp hA.1

instance (n : ℕ) : TopologicalSpace (SpecialOrthogonalGroup n) :=
  instTopologicalSpaceSubtype

instance (n : ℕ) : CompactSpace (SpecialOrthogonalGroup n) := by
  let S : Set (Matrix (Fin n) (Fin n) ℝ) :=
    {A | A * Matrix.transpose A = 1 ∧ A.det = 1}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A * Matrix.transpose A = 1} := by
      have : (fun A : Matrix (Fin n) (Fin n) ℝ => A * A.transpose) =
             (fun A => A * Matrix.conjTranspose A) := by
        ext A; rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      rw [show {A : Matrix (Fin n) (Fin n) ℝ | A * Matrix.transpose A = 1} =
              {A : Matrix (Fin n) (Fin n) ℝ | A * Matrix.conjTranspose A = 1} from by
        ext A; simp [Matrix.conjTranspose_eq_transpose_of_trivial]]
      apply isClosed_singleton.preimage
      exact continuous_id.matrix_mul continuous_id.matrix_conjTranspose
    have h2 : IsClosed {A : Matrix (Fin n) (Fin n) ℝ | A.det = 1} :=
      isClosed_singleton.preimage continuous_id.matrix_det
    exact h1.inter h2
  have hS_sub : S ⊆ (Metric.closedBall (0 : ℝ) 1).matrix := by
    intro A ⟨hO, _⟩ i j
    simp only [Metric.mem_closedBall, dist_zero_right]
    have hA_unitary : A ∈ Matrix.unitaryGroup (Fin n) ℝ := by
      rw [Matrix.mem_unitaryGroup_iff]
      rwa [show star A = A.conjTranspose from rfl,
           Matrix.conjTranspose_eq_transpose_of_trivial]
    exact entry_norm_bound_of_unitary hA_unitary i j
  have hball_compact : IsCompact (Metric.closedBall (0 : ℝ) 1) := isCompact_closedBall 0 1
  have hmatrix_compact : IsCompact ((Metric.closedBall (0 : ℝ) 1).matrix :
      Set (Matrix (Fin n) (Fin n) ℝ)) := hball_compact.matrix
  have hS_compact : IsCompact S :=
    hmatrix_compact.of_isClosed_subset hS_closed hS_sub
  exact isCompact_iff_compactSpace.mp hS_compact

def LieAlg (n : ℕ) : Type :=
  { X : Matrix (Fin n) (Fin n) ℝ // Matrix.transpose X = -X }

theorem liealgebra_dim' (n : ℕ) :
    let soN : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) :=
      { carrier := { X | Matrix.transpose X = -X }
        zero_mem' := by simp [Matrix.transpose_zero]
        add_mem' := by
          intro a b ha hb
          show (a + b).transpose = -(a + b)
          rw [Matrix.transpose_add, ha, hb, neg_add]
        smul_mem' := by
          intro r X hX
          show (r • X).transpose = -(r • X)
          rw [Matrix.transpose_smul, hX, smul_neg] }
    Module.finrank ℝ soN = n * (n - 1) / 2 := by
  intro soN
  have hsoN : ∀ X : Matrix (Fin n) (Fin n) ℝ, X ∈ soN ↔ Matrix.transpose X = -X :=
    fun X => Iff.rfl
  rw [LinearEquiv.finrank_eq (soLinearEquiv' n soN hsoN), Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ]
  exact card_strictUpperTri n

private def adjointAction2 (U : SpecialUnitaryGroup 2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  U.val * X * (Matrix.conjTranspose U.val)

private lemma adjointAction2_skewHerm (U : SpecialUnitaryGroup 2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : Matrix.conjTranspose X = -X) :
    Matrix.conjTranspose (adjointAction2 U X) = -(adjointAction2 U X) := by
  unfold adjointAction2
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
  rw [hX]
  simp [neg_mul, Matrix.mul_assoc]

private lemma adjointAction2_trace (U : SpecialUnitaryGroup 2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjointAction2 U X).trace = X.trace := by
  unfold adjointAction2
  rw [Matrix.trace_mul_comm (U.val * X) (Matrix.conjTranspose U.val),
      ← Matrix.mul_assoc]
  have hU : Matrix.conjTranspose U.val * U.val = 1 := by
    have := U.prop.1
    exact mul_eq_one_comm.mp this
  rw [hU, Matrix.one_mul]

private def su2Coords (X : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ :=
  ![-2 * (X 0 1).im, -2 * (X 0 1).re, -2 * (X 0 0).im]

private def adjointMatrix (U : SpecialUnitaryGroup 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of (fun i j =>
    su2Coords (adjointAction2 U
      (![SpecialUnitaryGroup.SU2.T₁.val,
         SpecialUnitaryGroup.SU2.T₂.val,
         SpecialUnitaryGroup.SU2.T₃.val] j)) i)

private lemma adjointAction2_trace_prod (U : SpecialUnitaryGroup 2)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    (adjointAction2 U X * adjointAction2 U Y).trace = (X * Y).trace := by
  unfold adjointAction2
  have hU : Matrix.conjTranspose U.val * U.val = 1 :=
    mul_eq_one_comm.mp U.prop.1
  suffices h : U.val * X * (Matrix.conjTranspose U.val) *
    (U.val * Y * (Matrix.conjTranspose U.val)) =
    U.val * (X * Y) * (Matrix.conjTranspose U.val) by
    rw [h]; exact adjointAction2_trace U (X * Y)
  calc U.val * X * (Matrix.conjTranspose U.val) *
       (U.val * Y * (Matrix.conjTranspose U.val))
      = U.val * X * ((Matrix.conjTranspose U.val) * U.val) * Y *
        (Matrix.conjTranspose U.val) := by
        simp only [Matrix.mul_assoc]
    _ = U.val * X * Y * (Matrix.conjTranspose U.val) := by
        rw [hU, Matrix.mul_one]
    _ = U.val * (X * Y) * (Matrix.conjTranspose U.val) := by
        simp only [Matrix.mul_assoc]

private lemma su2Coords_inner_eq_trace
    (X Y : Matrix (Fin 2) (Fin 2) ℂ)
    (hXskew : Matrix.conjTranspose X = -X) (hXtr : X.trace = 0)
    (hYskew : Matrix.conjTranspose Y = -Y) (hYtr : Y.trace = 0) :
    ∑ i : Fin 3, su2Coords X i * su2Coords Y i = -2 * (X * Y).trace.re := by
  have hXre00 : (X 0 0).re = 0 := skewHerm_diag_re hXskew 0
  have hYre00 : (Y 0 0).re = 0 := skewHerm_diag_re hYskew 0
  have hX10_re : (X 1 0).re = -(X 0 1).re := by
    have h := skewHerm_entry_conj hXskew 0 1
    have := congr_arg Complex.re h
    simp [Complex.conj_re] at this; linarith
  have hX10_im : (X 1 0).im = (X 0 1).im := by
    have h := skewHerm_entry_conj hXskew 0 1
    have := congr_arg Complex.im h
    simp [Complex.conj_im] at this; linarith
  have hY10_re : (Y 1 0).re = -(Y 0 1).re := by
    have h := skewHerm_entry_conj hYskew 0 1
    have := congr_arg Complex.re h
    simp [Complex.conj_re] at this; linarith
  have hY10_im : (Y 1 0).im = (Y 0 1).im := by
    have h := skewHerm_entry_conj hYskew 0 1
    have := congr_arg Complex.im h
    simp [Complex.conj_im] at this; linarith
  have hX11_re : (X 1 1).re = 0 := skewHerm_diag_re hXskew 1
  have hY11_re : (Y 1 1).re = 0 := skewHerm_diag_re hYskew 1
  have hX11_im : (X 1 1).im = -(X 0 0).im := by
    have h : X 0 0 + X 1 1 = 0 := by
      have := hXtr; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at this; exact this
    have := congr_arg Complex.im h
    simp [Complex.add_im] at this; linarith
  have hY11_im : (Y 1 1).im = -(Y 0 0).im := by
    have h : Y 0 0 + Y 1 1 = 0 := by
      have := hYtr; simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at this; exact this
    have := congr_arg Complex.im h
    simp [Complex.add_im] at this; linarith
  have hLHS : ∑ i : Fin 3, su2Coords X i * su2Coords Y i =
    (-2 * (X 0 1).im) * (-2 * (Y 0 1).im) +
    (-2 * (X 0 1).re) * (-2 * (Y 0 1).re) +
    (-2 * (X 0 0).im) * (-2 * (Y 0 0).im) := by
    rw [Fin.sum_univ_three]; rfl
  rw [hLHS]
  have hRHS : -2 * (X * Y).trace.re =
    -2 * ((X 0 0 * Y 0 0 + X 0 1 * Y 1 0).re +
          (X 1 0 * Y 0 1 + X 1 1 * Y 1 1).re) := by
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
               Complex.add_re]
  rw [hRHS]
  simp only [Complex.mul_re, Complex.add_re]
  rw [hX10_re, hX10_im, hY10_re, hY10_im, hX11_re, hY11_re, hX11_im, hY11_im,
      hXre00, hYre00]
  ring

private lemma pauli_trace_orthogonal (i j : Fin 3) :
    -2 * (![SpecialUnitaryGroup.SU2.T₁.val,
             SpecialUnitaryGroup.SU2.T₂.val,
             SpecialUnitaryGroup.SU2.T₃.val] i *
           ![SpecialUnitaryGroup.SU2.T₁.val,
             SpecialUnitaryGroup.SU2.T₂.val,
             SpecialUnitaryGroup.SU2.T₃.val] j).trace.re =
    (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
          SpecialUnitaryGroup.SU2.T₃, Matrix.trace, Matrix.diag,
          Fin.sum_univ_two, Matrix.mul_apply, Matrix.one_apply] <;>
    norm_num [Complex.I_re, Complex.I_im, Complex.mul_re, Complex.mul_im,
              Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]

private lemma adjointMatrix_transpose_mul (U : SpecialUnitaryGroup 2) :
    Matrix.transpose (adjointMatrix U) * adjointMatrix U = 1 := by
  set basisVec := (![SpecialUnitaryGroup.SU2.T₁.val,
                      SpecialUnitaryGroup.SU2.T₂.val,
                      SpecialUnitaryGroup.SU2.T₃.val])
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.transpose_apply, adjointMatrix, Matrix.of_apply]
  have hskew_i : Matrix.conjTranspose (adjointAction2 U (basisVec i)) =
      -(adjointAction2 U (basisVec i)) := by
    apply adjointAction2_skewHerm
    fin_cases i <;> simp only [basisVec] <;>
      [exact SpecialUnitaryGroup.SU2.T₁.prop.1;
       exact SpecialUnitaryGroup.SU2.T₂.prop.1;
       exact SpecialUnitaryGroup.SU2.T₃.prop.1]
  have hskew_j : Matrix.conjTranspose (adjointAction2 U (basisVec j)) =
      -(adjointAction2 U (basisVec j)) := by
    apply adjointAction2_skewHerm
    fin_cases j <;> simp only [basisVec] <;>
      [exact SpecialUnitaryGroup.SU2.T₁.prop.1;
       exact SpecialUnitaryGroup.SU2.T₂.prop.1;
       exact SpecialUnitaryGroup.SU2.T₃.prop.1]
  have htr_i : (adjointAction2 U (basisVec i)).trace = 0 := by
    rw [adjointAction2_trace]
    fin_cases i <;> simp only [basisVec] <;>
      [exact SpecialUnitaryGroup.SU2.T₁.prop.2;
       exact SpecialUnitaryGroup.SU2.T₂.prop.2;
       exact SpecialUnitaryGroup.SU2.T₃.prop.2]
  have htr_j : (adjointAction2 U (basisVec j)).trace = 0 := by
    rw [adjointAction2_trace]
    fin_cases j <;> simp only [basisVec] <;>
      [exact SpecialUnitaryGroup.SU2.T₁.prop.2;
       exact SpecialUnitaryGroup.SU2.T₂.prop.2;
       exact SpecialUnitaryGroup.SU2.T₃.prop.2]
  rw [su2Coords_inner_eq_trace _ _ hskew_i htr_i hskew_j htr_j,
      adjointAction2_trace_prod]
  exact pauli_trace_orthogonal i j

lemma adjointMatrix_orthogonal (U : SpecialUnitaryGroup 2) :
    adjointMatrix U * Matrix.transpose (adjointMatrix U) = 1 :=
  mul_eq_one_comm.mp (adjointMatrix_transpose_mul U)

private lemma adjointMatrix_continuous :
    Continuous (fun U : SpecialUnitaryGroup 2 => adjointMatrix U) := by
  apply continuous_matrix
  intro i j
  simp only [adjointMatrix, Matrix.of_apply, adjointAction2, su2Coords]
  fin_cases i <;> fin_cases j <;> simp <;> fun_prop

lemma adjointMatrix_det (U : SpecialUnitaryGroup 2) :
    (adjointMatrix U).det = 1 := by
  have hdet_sq : (adjointMatrix U).det ^ 2 = 1 := by
    have h1 := congr_arg Matrix.det (adjointMatrix_orthogonal U)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith [sq_nonneg (adjointMatrix U).det]
  have hdet_one : (adjointMatrix (1 : SpecialUnitaryGroup 2)).det = 1 := by
    have h : adjointMatrix (1 : SpecialUnitaryGroup 2) = 1 := by
      ext i j
      have key : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ),
          adjointAction2 (1 : SpecialUnitaryGroup 2) X = X := by
        intro X; unfold adjointAction2
        have : (1 : SpecialUnitaryGroup 2).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
        rw [this, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      simp only [adjointMatrix, Matrix.of_apply, key]
      fin_cases i <;> fin_cases j <;>
        simp [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
              SpecialUnitaryGroup.SU2.T₃, Matrix.one_apply] <;>
        norm_num [Complex.I_re, Complex.I_im]
    rw [h, Matrix.det_one]
  haveI : ConnectedSpace (SpecialUnitaryGroup 2) :=
    SpecialUnitaryGroup.connected 2 (by omega)
  have hcont : Continuous (fun V : SpecialUnitaryGroup 2 => (adjointMatrix V).det) :=
    adjointMatrix_continuous.matrix_det
  have hmaps : Set.MapsTo (fun V : SpecialUnitaryGroup 2 => (adjointMatrix V).det)
      Set.univ {(1 : ℝ), -1} := by
    intro V _
    have hsq : (adjointMatrix V).det ^ 2 = 1 := by
      have h1 := congr_arg Matrix.det (adjointMatrix_orthogonal V)
      rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
      nlinarith [sq_nonneg (adjointMatrix V).det]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    have : ((adjointMatrix V).det - 1) * ((adjointMatrix V).det + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  have hdiscrete : IsDiscrete ({(1 : ℝ), -1} : Set ℝ) :=
    (Set.Finite.insert 1 (Set.finite_singleton (-1))).isDiscrete
  have hconst := isPreconnected_univ.constant_of_mapsTo hdiscrete
    hcont.continuousOn hmaps (Set.mem_univ (1 : SpecialUnitaryGroup 2)) (Set.mem_univ U)
  rw [← hconst]
  exact hdet_one

private def adjointToSO3 (U : SpecialUnitaryGroup 2) : SpecialOrthogonalGroup 3 :=
  ⟨adjointMatrix U, adjointMatrix_orthogonal U, adjointMatrix_det U⟩

private lemma adjointAction2_mul (U V : SpecialUnitaryGroup 2)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointAction2 (U * V) X = adjointAction2 U (adjointAction2 V X) := by
  simp only [adjointAction2]
  have hmul : (U * V).val = U.val * V.val := rfl
  rw [hmul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private lemma su2Coords_add (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i : Fin 3, su2Coords (X + Y) i = su2Coords X i + su2Coords Y i := by
  intro i; fin_cases i <;> simp [su2Coords, Complex.add_re, Complex.add_im] <;> ring

private lemma su2Coords_smul (r : ℝ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ i : Fin 3, su2Coords (r • X) i = r * su2Coords X i := by
  intro i; fin_cases i <;>
    simp [su2Coords] <;> ring

private lemma su2_basis_expansion (X : Matrix (Fin 2) (Fin 2) ℂ)
    (hskew : Matrix.conjTranspose X = -X) (htr : X.trace = 0) :
    X = su2Coords X 0 • SpecialUnitaryGroup.SU2.T₁.val +
        su2Coords X 1 • SpecialUnitaryGroup.SU2.T₂.val +
        su2Coords X 2 • SpecialUnitaryGroup.SU2.T₃.val := by
  have hre00 : (X 0 0).re = 0 := skewHerm_diag_re hskew 0
  have hre11 : (X 1 1).re = 0 := skewHerm_diag_re hskew 1
  have hconj10 : X 1 0 = -(starRingEnd ℂ (X 0 1)) := by
    have h := skewHerm_entry_conj hskew 0 1
    rw [eq_comm, neg_eq_iff_eq_neg] at h; exact h
  have htrace : X 1 1 = -X 0 0 := by
    have h : X 0 0 + X 1 1 = 0 := by
      have := htr
      simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two] at this
      exact this
    rw [← add_eq_zero_iff_eq_neg, add_comm]; exact h
  ext i j; fin_cases i <;> fin_cases j
  ·
    simp only [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
               SpecialUnitaryGroup.SU2.T₃, Matrix.smul_apply, Matrix.add_apply]
    apply Complex.ext <;> simp <;> linarith [hre00]
  ·
    simp only [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
               SpecialUnitaryGroup.SU2.T₃, Matrix.smul_apply, Matrix.add_apply]
    apply Complex.ext <;> simp <;> ring
  ·
    simp only [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
               SpecialUnitaryGroup.SU2.T₃, Matrix.smul_apply, Matrix.add_apply]
    have h10 := hconj10
    apply Complex.ext
    ·
      simp; rw [show X (1 : Fin 2) (0 : Fin 2) = X 1 0 from rfl] at *
      rw [h10]; simp [Complex.neg_re, Complex.conj_re]; ring
    ·
      simp; rw [show X (1 : Fin 2) (0 : Fin 2) = X 1 0 from rfl] at *
      rw [h10]; simp [Complex.neg_im, Complex.conj_im]; ring
  ·
    simp only [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
               SpecialUnitaryGroup.SU2.T₃, Matrix.smul_apply, Matrix.add_apply]
    have h11 := htrace
    apply Complex.ext
    ·
      simp; rw [show X (1 : Fin 2) (1 : Fin 2) = X 1 1 from rfl] at *
      rw [h11]; simp; linarith [hre00]
    ·
      simp; rw [show X (1 : Fin 2) (1 : Fin 2) = X 1 1 from rfl] at *
      rw [h11]; simp; ring

private lemma adjointMatrix_acts_on_basis (U : SpecialUnitaryGroup 2) (j : Fin 3) :
    ∀ i : Fin 3,
    su2Coords (adjointAction2 U
      (![SpecialUnitaryGroup.SU2.T₁.val,
         SpecialUnitaryGroup.SU2.T₂.val,
         SpecialUnitaryGroup.SU2.T₃.val] j)) i =
    adjointMatrix U i j := by
  intro i
  simp [adjointMatrix, Matrix.of_apply]

private lemma adjointAction2_smul (U : SpecialUnitaryGroup 2) (r : ℝ)
    (X : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointAction2 U (r • X) = r • adjointAction2 U X := by
  simp only [adjointAction2]
  rw [mul_smul_comm, smul_mul_assoc]

private lemma adjointAction2_add (U : SpecialUnitaryGroup 2)
    (X Y : Matrix (Fin 2) (Fin 2) ℂ) :
    adjointAction2 U (X + Y) = adjointAction2 U X + adjointAction2 U Y := by
  simp only [adjointAction2, Matrix.mul_add, Matrix.add_mul]

private lemma adjointToSO3_mul (U V : SpecialUnitaryGroup 2) :
    adjointToSO3 (U * V) = adjointToSO3 U * adjointToSO3 V := by
  apply Subtype.ext
  have hLHS : (adjointToSO3 (U * V)).val = adjointMatrix (U * V) := rfl
  have hRHS : (adjointToSO3 U * adjointToSO3 V).val =
    adjointMatrix U * adjointMatrix V := rfl
  rw [hLHS, hRHS]
  ext i j
  rw [Matrix.mul_apply]
  unfold adjointMatrix
  dsimp only [Matrix.of_apply]
  rw [adjointAction2_mul]
  set Tj := (![SpecialUnitaryGroup.SU2.T₁.val,
               SpecialUnitaryGroup.SU2.T₂.val,
               SpecialUnitaryGroup.SU2.T₃.val] j) with hTj_def
  set Y := adjointAction2 V Tj with hY_def
  have hTj_skew : Matrix.conjTranspose Tj = -Tj := by
    fin_cases j <;>
      simp only [hTj_def] <;>
      [exact SpecialUnitaryGroup.SU2.T₁.prop.1;
       exact SpecialUnitaryGroup.SU2.T₂.prop.1;
       exact SpecialUnitaryGroup.SU2.T₃.prop.1]
  have hTj_tr : Tj.trace = 0 := by
    fin_cases j <;>
      simp only [hTj_def] <;>
      [exact SpecialUnitaryGroup.SU2.T₁.prop.2;
       exact SpecialUnitaryGroup.SU2.T₂.prop.2;
       exact SpecialUnitaryGroup.SU2.T₃.prop.2]
  have hY_skew : Matrix.conjTranspose Y = -Y :=
    adjointAction2_skewHerm V Tj hTj_skew
  have hY_tr : Y.trace = 0 := by
    rw [hY_def, adjointAction2_trace]; exact hTj_tr
  have hY_expand := su2_basis_expansion Y hY_skew hY_tr
  set c0 := su2Coords Y 0 with hc0
  set c1 := su2Coords Y 1 with hc1
  set c2 := su2Coords Y 2 with hc2
  conv_lhs => rw [hY_expand]
  rw [adjointAction2_add, adjointAction2_add, adjointAction2_smul,
      adjointAction2_smul, adjointAction2_smul]
  rw [su2Coords_add, su2Coords_add, su2Coords_smul, su2Coords_smul, su2Coords_smul]
  rw [Fin.sum_univ_three]
  have hv0 : (![SpecialUnitaryGroup.SU2.T₁.val, SpecialUnitaryGroup.SU2.T₂.val,
                 SpecialUnitaryGroup.SU2.T₃.val] : Fin 3 → _) 0 =
    SpecialUnitaryGroup.SU2.T₁.val := rfl
  have hv1 : (![SpecialUnitaryGroup.SU2.T₁.val, SpecialUnitaryGroup.SU2.T₂.val,
                 SpecialUnitaryGroup.SU2.T₃.val] : Fin 3 → _) 1 =
    SpecialUnitaryGroup.SU2.T₂.val := rfl
  have hv2 : (![SpecialUnitaryGroup.SU2.T₁.val, SpecialUnitaryGroup.SU2.T₂.val,
                 SpecialUnitaryGroup.SU2.T₃.val] : Fin 3 → _) 2 =
    SpecialUnitaryGroup.SU2.T₃.val := rfl
  rw [hv0, hv1, hv2]
  rw [hc0, hc1, hc2]
  ring

private lemma adjointToSO3_one :
    adjointToSO3 (1 : SpecialUnitaryGroup 2) =
    (1 : SpecialOrthogonalGroup 3) := by
  apply Subtype.ext
  ext i j
  have hval_one : (1 : SpecialUnitaryGroup 2).val = (1 : Matrix (Fin 2) (Fin 2) ℂ) := rfl
  have key : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ),
      adjointAction2 (1 : SpecialUnitaryGroup 2) X = X := by
    intro X
    simp [adjointAction2, hval_one]
  simp only [adjointToSO3, adjointMatrix, Matrix.of_apply, key]
  have hval_one3 : (1 : SpecialOrthogonalGroup 3).val = (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  simp only [hval_one3]
  fin_cases i <;> fin_cases j <;>
    simp [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
          SpecialUnitaryGroup.SU2.T₃, Matrix.one_apply] <;>
    norm_num [Complex.I_re, Complex.I_im]

private def SU2_to_SO3 : SpecialUnitaryGroup 2 →* SpecialOrthogonalGroup 3 where
  toFun := adjointToSO3
  map_one' := adjointToSO3_one
  map_mul' := adjointToSO3_mul

private def negIdentitySU2 : SpecialUnitaryGroup 2 :=
  ⟨-1, by
    constructor
    · simp [Matrix.conjTranspose_neg, Matrix.conjTranspose_one]
    · simp [Matrix.det_neg, Fintype.card_fin]⟩

private lemma negIdentitySU2_ne_one : negIdentitySU2 ≠ (1 : SpecialUnitaryGroup 2) := by
  intro h
  have hval := congr_arg Subtype.val h
  have h00 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    congr_fun (congr_fun hval 0) 0
  norm_num at h00

private lemma negIdentitySU2_mem_ker : negIdentitySU2 ∈ SU2_to_SO3.ker := by
  rw [MonoidHom.mem_ker]
  have key : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ),
      adjointAction2 negIdentitySU2 X = X := by
    intro X
    simp only [adjointAction2, negIdentitySU2, Matrix.conjTranspose_neg,
               Matrix.conjTranspose_one, Matrix.neg_mul, Matrix.mul_neg,
               Matrix.one_mul, Matrix.mul_one]
    exact neg_neg _
  apply Subtype.ext
  ext i j
  simp only [SU2_to_SO3, MonoidHom.coe_mk, OneHom.coe_mk,
             adjointToSO3, adjointMatrix, Matrix.of_apply, key]
  have hval_one3 : (1 : SpecialOrthogonalGroup 3).val = (1 : Matrix (Fin 3) (Fin 3) ℝ) := rfl
  simp only [hval_one3]
  fin_cases i <;> fin_cases j <;>
    simp [su2Coords, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
          SpecialUnitaryGroup.SU2.T₃, Matrix.one_apply] <;>
    norm_num [Complex.I_re, Complex.I_im]

lemma ker_subset_pair :
    (SU2_to_SO3.ker : Set (SpecialUnitaryGroup 2)) ⊆
    {1, negIdentitySU2} := by
  intro U hU
  rw [Set.mem_insert_iff, Set.mem_singleton_iff]
  have hker : SU2_to_SO3 U = 1 := MonoidHom.mem_ker.mp hU
  have hadj_eq : adjointMatrix U = (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    have := congr_arg Subtype.val hker
    exact this
  have hU_dag : Matrix.conjTranspose U.val * U.val = 1 := mul_eq_one_comm.mp U.prop.1

  have hAd : ∀ j : Fin 3, adjointAction2 U
      (![SpecialUnitaryGroup.SU2.T₁.val, SpecialUnitaryGroup.SU2.T₂.val,
         SpecialUnitaryGroup.SU2.T₃.val] j) =
      ![SpecialUnitaryGroup.SU2.T₁.val, SpecialUnitaryGroup.SU2.T₂.val,
         SpecialUnitaryGroup.SU2.T₃.val] j := by
    intro j
    set bv := (![SpecialUnitaryGroup.SU2.T₁.val, SpecialUnitaryGroup.SU2.T₂.val,
                  SpecialUnitaryGroup.SU2.T₃.val])
    have hskew : Matrix.conjTranspose (adjointAction2 U (bv j)) =
        -(adjointAction2 U (bv j)) := by
      apply adjointAction2_skewHerm
      fin_cases j <;> simp only [bv] <;>
        [exact SpecialUnitaryGroup.SU2.T₁.prop.1;
         exact SpecialUnitaryGroup.SU2.T₂.prop.1;
         exact SpecialUnitaryGroup.SU2.T₃.prop.1]
    have htr : (adjointAction2 U (bv j)).trace = 0 := by
      rw [adjointAction2_trace]
      fin_cases j <;> simp only [bv] <;>
        [exact SpecialUnitaryGroup.SU2.T₁.prop.2;
         exact SpecialUnitaryGroup.SU2.T₂.prop.2;
         exact SpecialUnitaryGroup.SU2.T₃.prop.2]
    have hcoord_bv : ∀ k : Fin 3, su2Coords (bv j) k = if k = j then 1 else 0 := by
      intro kk
      fin_cases j <;> fin_cases kk <;>
        simp [su2Coords, bv, SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
              SpecialUnitaryGroup.SU2.T₃] <;>
        norm_num [Complex.I_re, Complex.I_im]
    have hc : ∀ k : Fin 3, su2Coords (adjointAction2 U (bv j)) k = su2Coords (bv j) k := by
      intro k
      have h1 : (adjointMatrix U) k j = (1 : Matrix (Fin 3) (Fin 3) ℝ) k j := by rw [hadj_eq]
      rw [Matrix.one_apply] at h1
      simp only [adjointMatrix, Matrix.of_apply] at h1
      rw [h1]; symm; exact hcoord_bv k
    have hskew_bv : Matrix.conjTranspose (bv j) = -(bv j) := by
      fin_cases j <;> simp [bv] <;>
        [exact SpecialUnitaryGroup.SU2.T₁.prop.1;
         exact SpecialUnitaryGroup.SU2.T₂.prop.1;
         exact SpecialUnitaryGroup.SU2.T₃.prop.1]
    have htr_bv : (bv j).trace = 0 := by
      fin_cases j <;> simp [bv] <;>
        [exact SpecialUnitaryGroup.SU2.T₁.prop.2;
         exact SpecialUnitaryGroup.SU2.T₂.prop.2;
         exact SpecialUnitaryGroup.SU2.T₃.prop.2]
    have h_lhs := su2_basis_expansion (adjointAction2 U (bv j)) hskew htr
    have h_rhs := su2_basis_expansion (bv j) hskew_bv htr_bv
    calc adjointAction2 U (bv j)
        = su2Coords (adjointAction2 U (bv j)) 0 • SpecialUnitaryGroup.SU2.T₁.val +
          su2Coords (adjointAction2 U (bv j)) 1 • SpecialUnitaryGroup.SU2.T₂.val +
          su2Coords (adjointAction2 U (bv j)) 2 • SpecialUnitaryGroup.SU2.T₃.val := h_lhs
      _ = su2Coords (bv j) 0 • SpecialUnitaryGroup.SU2.T₁.val +
          su2Coords (bv j) 1 • SpecialUnitaryGroup.SU2.T₂.val +
          su2Coords (bv j) 2 • SpecialUnitaryGroup.SU2.T₃.val := by rw [hc 0, hc 1, hc 2]
      _ = bv j := h_rhs.symm

  have derive_comm : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      adjointAction2 U X = X → U.val * X = X * U.val := by
    intro X hX
    unfold adjointAction2 at hX
    calc U.val * X = U.val * X * 1 := by rw [Matrix.mul_one]
      _ = U.val * X * (Matrix.conjTranspose U.val * U.val) := by rw [hU_dag]
      _ = (U.val * X * Matrix.conjTranspose U.val) * U.val := by
          simp only [Matrix.mul_assoc]
      _ = X * U.val := by rw [hX]

  have hcomm3 : U.val * SpecialUnitaryGroup.SU2.T₃.val =
      SpecialUnitaryGroup.SU2.T₃.val * U.val := derive_comm _ (hAd 2)

  have hcomm1 : U.val * SpecialUnitaryGroup.SU2.T₁.val =
      SpecialUnitaryGroup.SU2.T₁.val * U.val := derive_comm _ (hAd 0)

  have hU01 : U.val 0 1 = 0 := by
    have h01 := congr_fun (congr_fun hcomm3 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
               SpecialUnitaryGroup.SU2.T₃, Matrix.of_apply,
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
               mul_zero, zero_add, add_zero, zero_mul] at h01
    have : U.val 0 1 * Complex.I = 0 := by
      have h2 : U.val 0 1 * (Complex.I / 2) - (-(Complex.I / 2) * U.val 0 1) = 0 :=
        sub_eq_zero.mpr h01
      ring_nf at h2 ⊢; exact h2
    exact (mul_eq_zero.mp this).resolve_right Complex.I_ne_zero

  have hU10 : U.val 1 0 = 0 := by
    have h10 := congr_fun (congr_fun hcomm3 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
               SpecialUnitaryGroup.SU2.T₃, Matrix.of_apply,
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
               mul_zero, zero_add, add_zero, zero_mul] at h10
    have : U.val 1 0 * Complex.I = 0 := by
      have h2 : U.val 1 0 * (-(Complex.I / 2)) - (Complex.I / 2 * U.val 1 0) = 0 :=
        sub_eq_zero.mpr h10
      have h3 : -(U.val 1 0 * Complex.I) = 0 := by ring_nf; ring_nf at h2; exact h2
      exact neg_eq_zero.mp h3
    exact (mul_eq_zero.mp this).resolve_right Complex.I_ne_zero

  have hU_diag : U.val 0 0 = U.val 1 1 := by
    have h01 := congr_fun (congr_fun hcomm1 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two,
               SpecialUnitaryGroup.SU2.T₁, Matrix.of_apply,
               Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
               hU01, hU10, mul_zero, zero_mul, zero_add, add_zero] at h01
    have h : U.val 0 0 - U.val 1 1 = 0 := by
      have h2 : (-(Complex.I / 2)) * (U.val 0 0 - U.val 1 1) = 0 := by
        have : U.val 0 0 * (-(Complex.I / 2)) = (-(Complex.I / 2)) * U.val 1 1 := h01
        linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left (by simp [Complex.I_ne_zero])
    exact sub_eq_zero.mp h

  have hdet : U.val.det = 1 := U.prop.2
  rw [Matrix.det_fin_two, hU01, hU10] at hdet
  simp only [mul_zero, sub_zero] at hdet
  rw [hU_diag] at hdet
  have hU11_pm : U.val 1 1 = 1 ∨ U.val 1 1 = -1 := by
    have h_prod : (U.val 1 1 - 1) * (U.val 1 1 + 1) = 0 := by
      have : U.val 1 1 * U.val 1 1 - 1 = 0 := sub_eq_zero.mpr hdet
      linear_combination this
    rcases mul_eq_zero.mp h_prod with h | h
    · left; exact sub_eq_zero.mp h
    · right; have := add_eq_zero_iff_eq_neg.mp h; exact this
  rcases hU11_pm with h11 | h11
  ·
    left; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
    · show U.val 0 0 = _; rw [hU_diag, h11]; rfl
    · show U.val 0 1 = _; rw [hU01]; rfl
    · show U.val 1 0 = _; rw [hU10]; rfl
    · show U.val 1 1 = _; rw [h11]; rfl
  ·
    right; apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j
    · show U.val 0 0 = _; rw [hU_diag, h11]; simp [negIdentitySU2]
    · show U.val 0 1 = _; rw [hU01]; simp [negIdentitySU2]
    · show U.val 1 0 = _; rw [hU10]; simp [negIdentitySU2]
    · show U.val 1 1 = _; rw [h11]; simp [negIdentitySU2]

private lemma ker_ncard :
    Set.ncard (SU2_to_SO3.ker : Set (SpecialUnitaryGroup 2)) = 2 := by
  have h1 : (1 : SpecialUnitaryGroup 2) ∈ SU2_to_SO3.ker :=
    SU2_to_SO3.ker.one_mem
  have h2 : negIdentitySU2 ∈ SU2_to_SO3.ker := negIdentitySU2_mem_ker
  have hne : (1 : SpecialUnitaryGroup 2) ≠ negIdentitySU2 :=
    Ne.symm negIdentitySU2_ne_one
  have hsub : (SU2_to_SO3.ker : Set (SpecialUnitaryGroup 2)) ⊆ {1, negIdentitySU2} :=
    ker_subset_pair
  have hpair_sub : {1, negIdentitySU2} ⊆
      (SU2_to_SO3.ker : Set (SpecialUnitaryGroup 2)) := by
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact h1
    · exact h2
  have heq : (SU2_to_SO3.ker : Set (SpecialUnitaryGroup 2)) = {1, negIdentitySU2} :=
    Set.Subset.antisymm hsub hpair_sub
  rw [heq, Set.ncard_pair hne]

private def su2ZRot (φ : ℝ) : SpecialUnitaryGroup 2 :=
  ⟨!![⟨Real.cos φ, -(Real.sin φ)⟩, 0;
      0, ⟨Real.cos φ, Real.sin φ⟩], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
        (try apply Complex.ext) <;> simp [Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]
    · simp only [Matrix.det_fin_two]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]⟩

private def su2YRot (φ : ℝ) : SpecialUnitaryGroup 2 :=
  ⟨!![⟨Real.cos φ, 0⟩, ⟨-Real.sin φ, 0⟩;
      ⟨Real.sin φ, 0⟩, ⟨Real.cos φ, 0⟩], by
    constructor
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
        (try apply Complex.ext) <;> simp [Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]
    · simp only [Matrix.det_fin_two]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;>
        nlinarith [Real.sin_sq_add_cos_sq φ]⟩

private def su2OfQuat (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    SpecialUnitaryGroup 2 :=
  ⟨!![⟨a, b⟩, ⟨-c, d⟩; ⟨c, d⟩, ⟨a, -b⟩], by
    constructor
    ·
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
        (try apply Complex.ext) <;> simp [Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im] <;>
        nlinarith
    ·
      simp only [Matrix.det_fin_two]
      apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
      · nlinarith
      · ring⟩

private lemma adjointMatrix_su2OfQuat (a b c d : ℝ) (h : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    adjointMatrix (su2OfQuat a b c d h) = Matrix.of (fun i j : Fin 3 =>
      ![![a^2+d^2-b^2-c^2,  2*(a*b-c*d),   2*(a*c+b*d)],
        ![-2*(a*b+c*d),      a^2-b^2+c^2-d^2, 2*(a*d-b*c)],
        ![-2*(a*c-b*d),      -2*(a*d+b*c),  a^2+b^2-c^2-d^2]] i j) := by
  ext i j
  simp only [adjointMatrix, Matrix.of_apply, adjointAction2, su2Coords, su2OfQuat]
  fin_cases i <;> fin_cases j <;>
    simp [SpecialUnitaryGroup.SU2.T₁, SpecialUnitaryGroup.SU2.T₂,
          SpecialUnitaryGroup.SU2.T₃, Matrix.mul_apply, Fin.sum_univ_two,
          Matrix.conjTranspose_apply,
          Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im] <;>
    ring_nf <;> nlinarith

private lemma frobenius_of_orthogonal (R : SpecialOrthogonalGroup 3) :
    ∑ i : Fin 3, ∑ j : Fin 3, R.val i j ^ 2 = 3 := by
  have hRRT : R.val * R.val.transpose = 1 := R.prop.1
  have : ∀ i : Fin 3, ∑ j : Fin 3, R.val i j ^ 2 = 1 := by
    intro i
    have h := congr_fun (congr_fun hRRT i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq,
               Fin.sum_univ_three] at h
    rw [Fin.sum_univ_three]; simp only [sq]; linarith
  rw [Fin.sum_univ_three]; simp_rw [this]; norm_num

private lemma antisym_sq_identity (R : SpecialOrthogonalGroup 3) :
    (R.val 0 1 - R.val 1 0) ^ 2 + (R.val 0 2 - R.val 2 0) ^ 2 +
    (R.val 1 2 - R.val 2 1) ^ 2 =
    (1 + (R.val 0 0 + R.val 1 1 + R.val 2 2)) *
    (3 - (R.val 0 0 + R.val 1 1 + R.val 2 2)) := by
  have hRRT : R.val * R.val.transpose = 1 := R.prop.1
  have hrow0 : R.val 0 0 ^ 2 + R.val 0 1 ^ 2 + R.val 0 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hRRT 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hrow1 : R.val 1 0 ^ 2 + R.val 1 1 ^ 2 + R.val 1 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hRRT 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hrow2 : R.val 2 0 ^ 2 + R.val 2 1 ^ 2 + R.val 2 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hRRT 2) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hort01 : R.val 0 0 * R.val 1 0 + R.val 0 1 * R.val 1 1 + R.val 0 2 * R.val 1 2 = 0 := by
    have h := congr_fun (congr_fun hRRT 0) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hort02 : R.val 0 0 * R.val 2 0 + R.val 0 1 * R.val 2 1 + R.val 0 2 * R.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hRRT 0) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hort12 : R.val 1 0 * R.val 2 0 + R.val 1 1 * R.val 2 1 + R.val 1 2 * R.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hRRT 1) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hdet := R.prop.2
  rw [Matrix.det_fin_three] at hdet
  have hRTR : R.val.transpose * R.val = 1 := mul_eq_one_comm.mp R.prop.1
  have key : R.val 0 1 * R.val 1 0 + R.val 0 2 * R.val 2 0 + R.val 1 2 * R.val 2 1 =
      R.val 0 0 * R.val 1 1 + R.val 0 0 * R.val 2 2 + R.val 1 1 * R.val 2 2 -
      (R.val 0 0 + R.val 1 1 + R.val 2 2) := by
    have hadj_eq : R.val.adjugate = R.val.transpose := by
      have h1 : R.val * R.val.adjugate = 1 := by
        have := Matrix.mul_adjugate R.val
        rw [R.prop.2, one_smul] at this; exact this
      have h2 : R.val.transpose * R.val = 1 := mul_eq_one_comm.mp R.prop.1
      calc R.val.adjugate = 1 * R.val.adjugate := (Matrix.one_mul _).symm
        _ = (R.val.transpose * R.val) * R.val.adjugate := by rw [h2]
        _ = R.val.transpose * (R.val * R.val.adjugate) := by rw [Matrix.mul_assoc]
        _ = R.val.transpose * 1 := by rw [h1]
        _ = R.val.transpose := Matrix.mul_one _
    have hadj := Matrix.adjugate_fin_three R.val
    have hcof00 : R.val 1 1 * R.val 2 2 - R.val 1 2 * R.val 2 1 = R.val 0 0 := by
      have h := congr_fun (congr_fun hadj_eq 0) 0
      rw [hadj] at h
      simp [Matrix.transpose_apply] at h; linarith
    have hcof11 : R.val 0 0 * R.val 2 2 - R.val 0 2 * R.val 2 0 = R.val 1 1 := by
      have h := congr_fun (congr_fun hadj_eq 1) 1
      rw [hadj] at h
      simp [Matrix.transpose_apply] at h; linarith
    have hcof22 : R.val 0 0 * R.val 1 1 - R.val 0 1 * R.val 1 0 = R.val 2 2 := by
      have h := congr_fun (congr_fun hadj_eq 2) 2
      rw [hadj] at h
      simp [Matrix.transpose_apply] at h; linarith
    linarith
  nlinarith [sq_nonneg (R.val 0 0 + R.val 1 1 + R.val 2 2)]

private lemma trace_bound (R : SpecialOrthogonalGroup 3) :
    -1 ≤ R.val 0 0 + R.val 1 1 + R.val 2 2 ∧
    R.val 0 0 + R.val 1 1 + R.val 2 2 ≤ 3 := by
  have h := antisym_sq_identity R
  constructor
  · nlinarith [sq_nonneg (R.val 0 1 - R.val 1 0), sq_nonneg (R.val 0 2 - R.val 2 0),
               sq_nonneg (R.val 1 2 - R.val 2 1)]
  · have hRRT : R.val * R.val.transpose = 1 := R.prop.1
    have hrow0 : R.val 0 0 ^ 2 + R.val 0 1 ^ 2 + R.val 0 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRRT 0) 0
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hrow1 : R.val 1 0 ^ 2 + R.val 1 1 ^ 2 + R.val 1 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRRT 1) 1
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hrow2 : R.val 2 0 ^ 2 + R.val 2 1 ^ 2 + R.val 2 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRRT 2) 2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    nlinarith [sq_nonneg (R.val 0 0 - 1), sq_nonneg (R.val 1 1 - 1), sq_nonneg (R.val 2 2 - 1)]

set_option maxHeartbeats 1600000 in
lemma surj_of_trace_pos (R : SpecialOrthogonalGroup 3)
    (htr : 0 < 1 + R.val 0 0 + R.val 1 1 + R.val 2 2) :
    R ∈ Set.range SU2_to_SO3 := by
  set tr := R.val 0 0 + R.val 1 1 + R.val 2 2
  set a := Real.sqrt ((1 + tr) / 4) with ha_def
  have ha_pos : 0 < a := Real.sqrt_pos_of_pos (by linarith)
  have ha_sq : a ^ 2 = (1 + tr) / 4 := Real.sq_sqrt (by linarith)
  set b := (R.val 0 1 - R.val 1 0) / (4 * a) with hb_def
  set c := (R.val 0 2 - R.val 2 0) / (4 * a) with hc_def
  set d := (R.val 1 2 - R.val 2 1) / (4 * a) with hd_def
  have hunit : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    rw [ha_sq, hb_def, hc_def, hd_def]
    have ha4 : (4 * a) ^ 2 = 4 * (1 + tr) := by nlinarith [ha_sq]
    have ha4_ne : (4 * a) ≠ 0 := by positivity
    field_simp
    have h := antisym_sq_identity R
    nlinarith [ha_sq]
  set U := su2OfQuat a b c d hunit
  suffices h : adjointMatrix U = R.val from
    ⟨U, Subtype.ext h⟩
  rw [adjointMatrix_su2OfQuat]
  have hRRT : R.val * R.val.transpose = 1 := R.prop.1
  have hrow0 : R.val 0 0^2 + R.val 0 1^2 + R.val 0 2^2 = 1 := by
    have h := congr_fun (congr_fun hRRT 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hrow1 : R.val 1 0^2 + R.val 1 1^2 + R.val 1 2^2 = 1 := by
    have h := congr_fun (congr_fun hRRT 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hrow2 : R.val 2 0^2 + R.val 2 1^2 + R.val 2 2^2 = 1 := by
    have h := congr_fun (congr_fun hRRT 2) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hRTR : R.val.transpose * R.val = 1 := mul_eq_one_comm.mp R.prop.1
  have hadj_eq : R.val.adjugate = R.val.transpose := by
    have h1 : R.val * R.val.adjugate = 1 := by
      have := Matrix.mul_adjugate R.val; rw [R.prop.2, one_smul] at this; exact this
    calc R.val.adjugate = 1 * R.val.adjugate := (Matrix.one_mul _).symm
      _ = (R.val.transpose * R.val) * R.val.adjugate := by rw [hRTR]
      _ = R.val.transpose * (R.val * R.val.adjugate) := by rw [Matrix.mul_assoc]
      _ = R.val.transpose * 1 := by rw [h1]
      _ = R.val.transpose := Matrix.mul_one _
  have hadj := Matrix.adjugate_fin_three R.val
  have hcofs : ∀ i j : Fin 3,
      (Matrix.adjugate R.val) i j = R.val j i := by
    intros i j
    have h := congr_fun (congr_fun hadj_eq i) j
    rw [Matrix.transpose_apply] at h; exact h
  have hcof00 : R.val 1 1 * R.val 2 2 - R.val 1 2 * R.val 2 1 = R.val 0 0 := by
    have h := hcofs 0 0; rw [hadj] at h
    simp at h; linarith
  have hcof11 : R.val 0 0 * R.val 2 2 - R.val 0 2 * R.val 2 0 = R.val 1 1 := by
    have h := hcofs 1 1; rw [hadj] at h
    simp at h; linarith
  have hcof22 : R.val 0 0 * R.val 1 1 - R.val 0 1 * R.val 1 0 = R.val 2 2 := by
    have h := hcofs 2 2; rw [hadj] at h
    simp at h; linarith
  have hcof01 : -(R.val 0 1 * R.val 2 2) + R.val 0 2 * R.val 2 1 = R.val 1 0 := by
    have h := hcofs 0 1; rw [hadj] at h; simp at h; linarith
  have hcof02 : R.val 0 1 * R.val 1 2 - R.val 0 2 * R.val 1 1 = R.val 2 0 := by
    have h := hcofs 0 2; rw [hadj] at h; simp at h; linarith
  have hcof10 : -(R.val 1 0 * R.val 2 2) + R.val 1 2 * R.val 2 0 = R.val 0 1 := by
    have h := hcofs 1 0; rw [hadj] at h; simp at h; linarith
  have hcof12 : -(R.val 0 0 * R.val 1 2) + R.val 0 2 * R.val 1 0 = R.val 2 1 := by
    have h := hcofs 1 2; rw [hadj] at h; simp at h; linarith
  have hcof20 : R.val 1 0 * R.val 2 1 - R.val 1 1 * R.val 2 0 = R.val 0 2 := by
    have h := hcofs 2 0; rw [hadj] at h; simp at h; linarith
  have hcof21 : -(R.val 0 0 * R.val 2 1) + R.val 0 1 * R.val 2 0 = R.val 1 2 := by
    have h := hcofs 2 1; rw [hadj] at h; simp at h; linarith
  have hort01c : R.val 0 0 * R.val 0 1 + R.val 1 0 * R.val 1 1 + R.val 2 0 * R.val 2 1 = 0 := by
    have h := congr_fun (congr_fun hRTR 0) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hort02c : R.val 0 0 * R.val 0 2 + R.val 1 0 * R.val 1 2 + R.val 2 0 * R.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hRTR 0) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hort12c : R.val 0 1 * R.val 0 2 + R.val 1 1 * R.val 1 2 + R.val 2 1 * R.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hRTR 1) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hcol0 : R.val 0 0 ^ 2 + R.val 1 0 ^ 2 + R.val 2 0 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hRTR 0) 0
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hcol1 : R.val 0 1 ^ 2 + R.val 1 1 ^ 2 + R.val 2 1 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hRTR 1) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hcol2 : R.val 0 2 ^ 2 + R.val 1 2 ^ 2 + R.val 2 2 ^ 2 = 1 := by
    have h := congr_fun (congr_fun hRTR 2) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
    simp only [sq]; linarith
  have hort01r : R.val 0 0 * R.val 1 0 + R.val 0 1 * R.val 1 1 + R.val 0 2 * R.val 1 2 = 0 := by
    have h := congr_fun (congr_fun hRRT 0) 1
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hort02r : R.val 0 0 * R.val 2 0 + R.val 0 1 * R.val 2 1 + R.val 0 2 * R.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hRRT 0) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have hort12r : R.val 1 0 * R.val 2 0 + R.val 1 1 * R.val 2 1 + R.val 1 2 * R.val 2 2 = 0 := by
    have h := congr_fun (congr_fun hRRT 1) 2
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.one_apply] at h
    linarith
  have ha_ne : a ≠ 0 := ne_of_gt ha_pos
  have h4a_ne : (4 * a) ≠ 0 := by positivity
  have h4a_sq : (4 * a) ^ 2 = 4 * (1 + tr) := by
    have := ha_sq; ring_nf; ring_nf at this; linarith
  have hab : a * b = (R.val 0 1 - R.val 1 0) / 4 := by
    rw [hb_def]; field_simp
  have hac : a * c = (R.val 0 2 - R.val 2 0) / 4 := by
    rw [hc_def]; field_simp
  have had' : a * d = (R.val 1 2 - R.val 2 1) / 4 := by
    rw [hd_def]; field_simp
  have hb_sq : b ^ 2 = (R.val 0 1 - R.val 1 0) ^ 2 / (4 * a) ^ 2 := by
    rw [hb_def]; ring
  have hc_sq : c ^ 2 = (R.val 0 2 - R.val 2 0) ^ 2 / (4 * a) ^ 2 := by
    rw [hc_def]; ring
  have hd_sq : d ^ 2 = (R.val 1 2 - R.val 2 1) ^ 2 / (4 * a) ^ 2 := by
    rw [hd_def]; ring
  have hcd : c * d = (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) / (4 * a) ^ 2 := by
    rw [hc_def, hd_def]; ring
  have hbc : b * c = (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) / (4 * a) ^ 2 := by
    rw [hb_def, hc_def]; ring
  have hbd : b * d = (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) / (4 * a) ^ 2 := by
    rw [hb_def, hd_def]; ring
  have hdet := R.prop.2
  rw [Matrix.det_fin_three] at hdet
  have htr_pos : 0 < 1 + tr := by linarith
  ext i j; fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  ·
    have hR12R21 : R.val 1 2 * R.val 2 1 = R.val 1 1 * R.val 2 2 - R.val 0 0 := by
      linarith [hcof00]
    have hpure : tr ^ 2 - 1 + (R.val 1 2 - R.val 2 1) ^ 2 = 2 * R.val 0 0 * (1 + tr) := by
      have hR12sq : R.val 1 2 ^ 2 = 1 - R.val 1 1 ^ 2 - R.val 1 0 ^ 2 := by linarith [hrow1]
      have hR21sq : R.val 2 1 ^ 2 = 1 - R.val 2 2 ^ 2 - R.val 2 0 ^ 2 := by linarith [hrow2]
      have hcol0' : R.val 1 0 ^ 2 + R.val 2 0 ^ 2 = 1 - R.val 0 0 ^ 2 := by linarith [hcol0]
      have hR12R21_exp : (R.val 1 2 - R.val 2 1) ^ 2 =
          (1 + R.val 0 0) ^ 2 - (R.val 1 1 + R.val 2 2) ^ 2 := by
        linear_combination hR12sq + hR21sq - 2 * hR12R21 - hcol0'
      rw [hR12R21_exp]; ring
    have h2 : a ^ 2 + d ^ 2 - b ^ 2 - c ^ 2 = 2 * a ^ 2 + 2 * d ^ 2 - 1 := by linarith [hunit]
    rw [h2]
    have ha2_ne : a ^ 2 ≠ 0 := by positivity
    suffices hmul : (2 * a ^ 2 + 2 * d ^ 2 - 1) * (4 * a ^ 2) = R.val 0 0 * (4 * a ^ 2) by
      have h4a2_ne : 4 * a ^ 2 ≠ 0 := by positivity
      exact mul_right_cancel₀ h4a2_ne hmul
    have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have had2 : (a * d) ^ 2 = (R.val 1 2 - R.val 2 1) ^ 2 / 16 := by
      rw [had']; ring
    have ha4 : a ^ 4 = (1 + tr) ^ 2 / 16 := by
      have h := ha_sq
      have h2 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      rw [h2, h]; ring
    have hda2 : d ^ 2 * a ^ 2 = (R.val 1 2 - R.val 2 1) ^ 2 / 16 := by
      have h1 : d ^ 2 * a ^ 2 = (a * d) ^ 2 := by ring
      rw [h1, had']; ring
    linear_combination 8 * ha4 + 8 * hda2 - h4a2 - h4a2 * R.val 0 0 + (1/2) * hpure
  ·
    have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have hcda2 : c * d * a ^ 2 = (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) / 16 := by
      have : c * d * a ^ 2 = (a * c) * (a * d) := by ring
      rw [this, hac, had']; ring
    have hpure : -(R.val 0 1 + R.val 1 0) * (1 + tr) =
        (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) := by
      have h1 : R.val 0 2 * R.val 1 2 = -(R.val 0 0 * R.val 1 0 + R.val 0 1 * R.val 1 1) := by linarith [hort01r]
      have h2 : R.val 2 0 * R.val 2 1 = -(R.val 0 0 * R.val 0 1 + R.val 1 0 * R.val 1 1) := by linarith [hort01c]
      have h3 : R.val 0 2 * R.val 2 1 = R.val 1 0 + R.val 0 1 * R.val 2 2 := by linarith [hcof01]
      have h4 : R.val 1 2 * R.val 2 0 = R.val 0 1 + R.val 1 0 * R.val 2 2 := by linarith [hcof10]
      have hexp : (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) =
          R.val 0 2 * R.val 1 2 - R.val 0 2 * R.val 2 1 -
          R.val 2 0 * R.val 1 2 + R.val 2 0 * R.val 2 1 := by ring
      rw [hexp]; linarith [h1, h2, h3, h4]
    have ha2_ne : (4 : ℝ) * a ^ 2 ≠ 0 := by positivity
    suffices hmul : 2 * (a * b - c * d) * (4 * a ^ 2) = R.val 0 1 * (4 * a ^ 2) from
      mul_right_cancel₀ ha2_ne hmul
    have hab_a2 : 8 * a ^ 2 * (a * b) = (1 + tr) * (R.val 0 1 - R.val 1 0) / 2 := by
      rw [hab, ha_sq]; ring
    have hcd_a2 : 8 * (c * d * a ^ 2) = (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) / 2 := by
      rw [hcda2]; ring
    have hgoal_expand : 2 * (a * b - c * d) * (4 * a ^ 2) =
        8 * a ^ 2 * (a * b) - 8 * (c * d * a ^ 2) := by ring
    rw [hgoal_expand, hab_a2, hcd_a2, h4a2]; linarith [hpure]
  · have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have hbda2 : b * d * a ^ 2 = (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) / 16 := by
      have : b * d * a ^ 2 = (a * b) * (a * d) := by ring
      rw [this, hab, had']; ring
    have hpure : (R.val 0 2 + R.val 2 0) * (1 + tr) =
        (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) := by
      have h1 : R.val 0 1 * R.val 1 2 = R.val 2 0 + R.val 0 2 * R.val 1 1 := by linarith [hcof02]
      have h2 : R.val 1 0 * R.val 2 1 = R.val 0 2 + R.val 1 1 * R.val 2 0 := by linarith [hcof20]
      have h3 : R.val 0 1 * R.val 2 1 = -(R.val 0 0 * R.val 2 0 + R.val 0 2 * R.val 2 2) := by linarith [hort02r]
      have h4 : R.val 1 0 * R.val 1 2 = -(R.val 0 0 * R.val 0 2 + R.val 2 0 * R.val 2 2) := by linarith [hort02c]
      have hexp : (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) =
          R.val 0 1 * R.val 1 2 - R.val 0 1 * R.val 2 1 -
          R.val 1 0 * R.val 1 2 + R.val 1 0 * R.val 2 1 := by ring
      rw [hexp]; linarith [h1, h2, h3, h4]
    have ha2_ne : (4 : ℝ) * a ^ 2 ≠ 0 := by positivity
    suffices hmul : 2 * (a * c + b * d) * (4 * a ^ 2) = R.val 0 2 * (4 * a ^ 2) from
      mul_right_cancel₀ ha2_ne hmul
    have hac_a2 : 8 * a ^ 2 * (a * c) = (1 + tr) * (R.val 0 2 - R.val 2 0) / 2 := by
      rw [hac, ha_sq]; ring
    have hbd_a2 : 8 * (b * d * a ^ 2) = (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) / 2 := by
      rw [hbda2]; ring
    have hgoal_expand : 2 * (a * c + b * d) * (4 * a ^ 2) =
        8 * a ^ 2 * (a * c) + 8 * (b * d * a ^ 2) := by ring
    rw [hgoal_expand, hac_a2, hbd_a2, h4a2]; linarith [hpure]
  · have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have hcda2 : c * d * a ^ 2 = (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) / 16 := by
      have : c * d * a ^ 2 = (a * c) * (a * d) := by ring
      rw [this, hac, had']; ring
    have hpure : -(R.val 0 1 + R.val 1 0) * (1 + tr) =
        (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) := by
      have h1 : R.val 0 2 * R.val 1 2 = -(R.val 0 0 * R.val 1 0 + R.val 0 1 * R.val 1 1) := by linarith [hort01r]
      have h2 : R.val 2 0 * R.val 2 1 = -(R.val 0 0 * R.val 0 1 + R.val 1 0 * R.val 1 1) := by linarith [hort01c]
      have h3 : R.val 0 2 * R.val 2 1 = R.val 1 0 + R.val 0 1 * R.val 2 2 := by linarith [hcof01]
      have h4 : R.val 1 2 * R.val 2 0 = R.val 0 1 + R.val 1 0 * R.val 2 2 := by linarith [hcof10]
      have hexp : (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) =
          R.val 0 2 * R.val 1 2 - R.val 0 2 * R.val 2 1 -
          R.val 2 0 * R.val 1 2 + R.val 2 0 * R.val 2 1 := by ring
      rw [hexp]; linarith [h1, h2, h3, h4]
    have ha2_ne : (4 : ℝ) * a ^ 2 ≠ 0 := by positivity
    suffices hmul : -2 * (a * b + c * d) * (4 * a ^ 2) = R.val 1 0 * (4 * a ^ 2) from
      mul_right_cancel₀ ha2_ne hmul
    have hab_a2 : 8 * a ^ 2 * (a * b) = (1 + tr) * (R.val 0 1 - R.val 1 0) / 2 := by
      rw [hab, ha_sq]; ring
    have hcd_a2 : 8 * (c * d * a ^ 2) = (R.val 0 2 - R.val 2 0) * (R.val 1 2 - R.val 2 1) / 2 := by
      rw [hcda2]; ring
    have hgoal_expand : -2 * (a * b + c * d) * (4 * a ^ 2) =
        -(8 * a ^ 2 * (a * b)) - 8 * (c * d * a ^ 2) := by ring
    rw [hgoal_expand, hab_a2, hcd_a2, h4a2]; linarith [hpure]
  · have hR12R21 : R.val 0 2 * R.val 2 0 = R.val 0 0 * R.val 2 2 - R.val 1 1 := by
      linarith [hcof11]
    have hR02sq : R.val 0 2 ^ 2 = 1 - R.val 0 0 ^ 2 - R.val 0 1 ^ 2 := by linarith [hrow0]
    have hR20sq : R.val 2 0 ^ 2 = 1 - R.val 2 2 ^ 2 - R.val 2 1 ^ 2 := by linarith [hrow2]
    have hcol1' : R.val 0 1 ^ 2 + R.val 2 1 ^ 2 = 1 - R.val 1 1 ^ 2 := by linarith [hcol1]
    have hR12R21_exp : (R.val 0 2 - R.val 2 0) ^ 2 =
        (1 + R.val 1 1) ^ 2 - (R.val 0 0 + R.val 2 2) ^ 2 := by
      linear_combination hR02sq + hR20sq - 2 * hR12R21 - hcol1'
    have hpure : tr ^ 2 - 1 + (R.val 0 2 - R.val 2 0) ^ 2 = 2 * R.val 1 1 * (1 + tr) := by
      rw [hR12R21_exp]; ring
    have h2 : a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2 = 2 * a ^ 2 + 2 * c ^ 2 - 1 := by linarith [hunit]
    rw [h2]
    have ha2_ne : a ^ 2 ≠ 0 := by positivity
    have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    suffices hmul : (2 * a ^ 2 + 2 * c ^ 2 - 1) * (4 * a ^ 2) = R.val 1 1 * (4 * a ^ 2) from
      mul_right_cancel₀ (show (4 : ℝ) * a ^ 2 ≠ 0 by positivity) hmul
    have ha4 : a ^ 4 = (1 + tr) ^ 2 / 16 := by
      have h := ha_sq
      have h2 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      rw [h2, h]; ring
    have hca2 : c ^ 2 * a ^ 2 = (R.val 0 2 - R.val 2 0) ^ 2 / 16 := by
      have h1 : c ^ 2 * a ^ 2 = (a * c) ^ 2 := by ring
      rw [h1, hac]; ring
    linear_combination 8 * ha4 + 8 * hca2 - h4a2 - h4a2 * R.val 1 1 + (1/2) * hpure
  · have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have hbca2 : b * c * a ^ 2 = (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) / 16 := by
      have : b * c * a ^ 2 = (a * b) * (a * c) := by ring
      rw [this, hab, hac]; ring
    have hpure : -(R.val 1 2 + R.val 2 1) * (1 + tr) =
        (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) := by
      have h1 : R.val 0 1 * R.val 0 2 = -(R.val 1 1 * R.val 1 2 + R.val 2 1 * R.val 2 2) := by linarith [hort12c]
      have h2 : R.val 1 0 * R.val 2 0 = -(R.val 1 1 * R.val 2 1 + R.val 1 2 * R.val 2 2) := by linarith [hort12r]
      have h3 : R.val 0 1 * R.val 2 0 = R.val 1 2 + R.val 0 0 * R.val 2 1 := by linarith [hcof21]
      have h4 : R.val 1 0 * R.val 0 2 = R.val 2 1 + R.val 0 0 * R.val 1 2 := by linarith [hcof12]
      have hexp : (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) =
          R.val 0 1 * R.val 0 2 - R.val 0 1 * R.val 2 0 -
          R.val 1 0 * R.val 0 2 + R.val 1 0 * R.val 2 0 := by ring
      rw [hexp]; linarith [h1, h2, h3, h4]
    have ha2_ne : (4 : ℝ) * a ^ 2 ≠ 0 := by positivity
    suffices hmul : 2 * (a * d - b * c) * (4 * a ^ 2) = R.val 1 2 * (4 * a ^ 2) from
      mul_right_cancel₀ ha2_ne hmul
    have had_a2 : 8 * a ^ 2 * (a * d) = (1 + tr) * (R.val 1 2 - R.val 2 1) / 2 := by
      rw [had', ha_sq]; ring
    have hbc_a2 : 8 * (b * c * a ^ 2) = (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) / 2 := by
      rw [hbca2]; ring
    have hgoal_expand : 2 * (a * d - b * c) * (4 * a ^ 2) =
        8 * a ^ 2 * (a * d) - 8 * (b * c * a ^ 2) := by ring
    rw [hgoal_expand, had_a2, hbc_a2, h4a2]; linarith [hpure]
  · have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have hbda2 : b * d * a ^ 2 = (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) / 16 := by
      have : b * d * a ^ 2 = (a * b) * (a * d) := by ring
      rw [this, hab, had']; ring
    have hpure : (R.val 0 2 + R.val 2 0) * (1 + tr) =
        (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) := by
      have h1 : R.val 0 1 * R.val 1 2 = R.val 2 0 + R.val 0 2 * R.val 1 1 := by linarith [hcof02]
      have h2 : R.val 1 0 * R.val 2 1 = R.val 0 2 + R.val 1 1 * R.val 2 0 := by linarith [hcof20]
      have h3 : R.val 0 1 * R.val 2 1 = -(R.val 0 0 * R.val 2 0 + R.val 0 2 * R.val 2 2) := by linarith [hort02r]
      have h4 : R.val 1 0 * R.val 1 2 = -(R.val 0 0 * R.val 0 2 + R.val 2 0 * R.val 2 2) := by linarith [hort02c]
      have hexp : (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) =
          R.val 0 1 * R.val 1 2 - R.val 0 1 * R.val 2 1 -
          R.val 1 0 * R.val 1 2 + R.val 1 0 * R.val 2 1 := by ring
      rw [hexp]; linarith [h1, h2, h3, h4]
    have ha2_ne : (4 : ℝ) * a ^ 2 ≠ 0 := by positivity
    suffices hmul : -2 * (a * c - b * d) * (4 * a ^ 2) = R.val 2 0 * (4 * a ^ 2) from
      mul_right_cancel₀ ha2_ne hmul
    have hac_a2 : 8 * a ^ 2 * (a * c) = (1 + tr) * (R.val 0 2 - R.val 2 0) / 2 := by
      rw [hac, ha_sq]; ring
    have hbd_a2 : 8 * (b * d * a ^ 2) = (R.val 0 1 - R.val 1 0) * (R.val 1 2 - R.val 2 1) / 2 := by
      rw [hbda2]; ring
    have hgoal_expand : -2 * (a * c - b * d) * (4 * a ^ 2) =
        -(8 * a ^ 2 * (a * c)) + 8 * (b * d * a ^ 2) := by ring
    rw [hgoal_expand, hac_a2, hbd_a2, h4a2]; linarith [hpure]
  · have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    have hbca2 : b * c * a ^ 2 = (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) / 16 := by
      have : b * c * a ^ 2 = (a * b) * (a * c) := by ring
      rw [this, hab, hac]; ring
    have hpure : -(R.val 1 2 + R.val 2 1) * (1 + tr) =
        (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) := by
      have h1 : R.val 0 1 * R.val 0 2 = -(R.val 1 1 * R.val 1 2 + R.val 2 1 * R.val 2 2) := by linarith [hort12c]
      have h2 : R.val 1 0 * R.val 2 0 = -(R.val 1 1 * R.val 2 1 + R.val 1 2 * R.val 2 2) := by linarith [hort12r]
      have h3 : R.val 0 1 * R.val 2 0 = R.val 1 2 + R.val 0 0 * R.val 2 1 := by linarith [hcof21]
      have h4 : R.val 1 0 * R.val 0 2 = R.val 2 1 + R.val 0 0 * R.val 1 2 := by linarith [hcof12]
      have hexp : (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) =
          R.val 0 1 * R.val 0 2 - R.val 0 1 * R.val 2 0 -
          R.val 1 0 * R.val 0 2 + R.val 1 0 * R.val 2 0 := by ring
      rw [hexp]; linarith [h1, h2, h3, h4]
    have ha2_ne : (4 : ℝ) * a ^ 2 ≠ 0 := by positivity
    suffices hmul : -2 * (a * d + b * c) * (4 * a ^ 2) = R.val 2 1 * (4 * a ^ 2) from
      mul_right_cancel₀ ha2_ne hmul
    have had_a2 : 8 * a ^ 2 * (a * d) = (1 + tr) * (R.val 1 2 - R.val 2 1) / 2 := by
      rw [had', ha_sq]; ring
    have hbc_a2 : 8 * (b * c * a ^ 2) = (R.val 0 1 - R.val 1 0) * (R.val 0 2 - R.val 2 0) / 2 := by
      rw [hbca2]; ring
    have hgoal_expand : -2 * (a * d + b * c) * (4 * a ^ 2) =
        -(8 * a ^ 2 * (a * d)) - 8 * (b * c * a ^ 2) := by ring
    rw [hgoal_expand, had_a2, hbc_a2, h4a2]; linarith [hpure]
  · have hR01R10 : R.val 0 1 * R.val 1 0 = R.val 0 0 * R.val 1 1 - R.val 2 2 := by
      linarith [hcof22]
    have hR01sq : R.val 0 1 ^ 2 = 1 - R.val 0 0 ^ 2 - R.val 0 2 ^ 2 := by linarith [hrow0]
    have hR10sq : R.val 1 0 ^ 2 = 1 - R.val 1 1 ^ 2 - R.val 1 2 ^ 2 := by linarith [hrow1]
    have hcol2' : R.val 0 2 ^ 2 + R.val 1 2 ^ 2 = 1 - R.val 2 2 ^ 2 := by linarith [hcol2]
    have hR01R10_exp : (R.val 0 1 - R.val 1 0) ^ 2 =
        (1 + R.val 2 2) ^ 2 - (R.val 0 0 + R.val 1 1) ^ 2 := by
      linear_combination hR01sq + hR10sq - 2 * hR01R10 - hcol2'
    have hpure : tr ^ 2 - 1 + (R.val 0 1 - R.val 1 0) ^ 2 = 2 * R.val 2 2 * (1 + tr) := by
      rw [hR01R10_exp]; ring
    have h2 : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 - 1 := by linarith [hunit]
    rw [h2]
    have ha2_ne : a ^ 2 ≠ 0 := by positivity
    have h4a2 : 4 * a ^ 2 = 1 + tr := by linarith [ha_sq]
    suffices hmul : (2 * a ^ 2 + 2 * b ^ 2 - 1) * (4 * a ^ 2) = R.val 2 2 * (4 * a ^ 2) from
      mul_right_cancel₀ (show (4 : ℝ) * a ^ 2 ≠ 0 by positivity) hmul
    have ha4 : a ^ 4 = (1 + tr) ^ 2 / 16 := by
      have h := ha_sq
      have h2 : a ^ 4 = a ^ 2 * a ^ 2 := by ring
      rw [h2, h]; ring
    have hba2 : b ^ 2 * a ^ 2 = (R.val 0 1 - R.val 1 0) ^ 2 / 16 := by
      have h1 : b ^ 2 * a ^ 2 = (a * b) ^ 2 := by ring
      rw [h1, hab]; ring
    linear_combination 8 * ha4 + 8 * hba2 - h4a2 - h4a2 * R.val 2 2 + (1/2) * hpure

set_option maxHeartbeats 6400000 in
private lemma surj_of_trace_neg1_case22 (R : SpecialOrthogonalGroup 3)
    (htr_eq : R.val 0 0 + R.val 1 1 + R.val 2 2 = -1)
    (hsym01 : R.val 0 1 = R.val 1 0)
    (hsym02 : R.val 0 2 = R.val 2 0)
    (hsym12 : R.val 1 2 = R.val 2 1)
    (hrow0 : R.val 0 0 ^ 2 + R.val 0 1 ^ 2 + R.val 0 2 ^ 2 = 1)
    (_hrow1 : R.val 1 0 ^ 2 + R.val 1 1 ^ 2 + R.val 1 2 ^ 2 = 1)
    (_hrow2 : R.val 2 0 ^ 2 + R.val 2 1 ^ 2 + R.val 2 2 ^ 2 = 1)
    (hort01 : R.val 0 0 * R.val 0 1 + R.val 0 1 * R.val 1 1 + R.val 0 2 * R.val 1 2 = 0)
    (_hort02 : R.val 0 0 * R.val 0 2 + R.val 0 1 * R.val 1 2 + R.val 0 2 * R.val 2 2 = 0)
    (_hort12 : R.val 0 1 * R.val 0 2 + R.val 1 1 * R.val 1 2 + R.val 1 2 * R.val 2 2 = 0)
    (hcof00 : R.val 1 1 * R.val 2 2 - R.val 1 2 ^ 2 = R.val 0 0)
    (hcof11 : R.val 0 0 * R.val 2 2 - R.val 0 2 ^ 2 = R.val 1 1)
    (hcof22 : R.val 0 0 * R.val 1 1 - R.val 0 1 ^ 2 = R.val 2 2)
    (h22 : 0 < 1 + R.val 2 2) :
    R ∈ Set.range SU2_to_SO3 := by
  set b := Real.sqrt ((1 + R.val 2 2) / 2) with hb_def
  have hb_pos : 0 < b := Real.sqrt_pos_of_pos (by linarith)
  have hb_sq : b ^ 2 = (1 + R.val 2 2) / 2 := Real.sq_sqrt (by linarith)
  have hb_ne : b ≠ 0 := ne_of_gt hb_pos
  have h2b_ne : (2 * b) ≠ 0 := by positivity
  set c := -(R.val 1 2) / (2 * b) with hc_def
  set d := R.val 0 2 / (2 * b) with hd_def
  have hc_sq : c ^ 2 = R.val 1 2 ^ 2 / (4 * b ^ 2) := by rw [hc_def]; ring
  have hd_sq : d ^ 2 = R.val 0 2 ^ 2 / (4 * b ^ 2) := by rw [hd_def]; ring
  have hunit : (0 : ℝ) ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1 := by
    rw [hc_sq, hd_sq, hb_sq]
    have h4b2 : 4 * b ^ 2 = 2 * (1 + R.val 2 2) := by linarith [hb_sq]
    have h4b2_ne : (4 : ℝ) * b ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hsym02, hsym12]
  set U := su2OfQuat 0 b c d hunit
  have hbc : b * c = -(R.val 1 2) / 2 := by rw [hc_def]; field_simp
  have hbd : b * d = R.val 0 2 / 2 := by rw [hd_def]; field_simp
  have hcd : c * d = -(R.val 1 2 * R.val 0 2) / (4 * b ^ 2) := by
    rw [hc_def, hd_def]; ring
  have hc_sq' : c ^ 2 = (1 + R.val 1 1) / 2 := by
    rw [hc_sq, hb_sq]
    have h2R22 : 2 * ((1 + R.val 2 2) / 2) = 1 + R.val 2 2 := by ring
    field_simp
    nlinarith [hcof00]
  have hd_sq' : d ^ 2 = (1 + R.val 0 0) / 2 := by
    rw [hd_sq, hb_sq]
    field_simp
    nlinarith [hcof11]
  suffices h : adjointMatrix U = R.val from
    ⟨U, Subtype.ext h⟩
  rw [adjointMatrix_su2OfQuat]
  have hort_key : R.val 0 2 * R.val 1 2 = R.val 0 1 * (1 + R.val 2 2) := by
    nlinarith [hort01]
  have h2b2 : 2 * b ^ 2 = 1 + R.val 2 2 := by linarith [hb_sq]
  have h2bc : 2 * (b * c) = -(R.val 1 2) := by nlinarith [hbc]
  have h2bd : 2 * (b * d) = R.val 0 2 := by nlinarith [hbd]
  have hcd4 : 4 * b ^ 2 * (c * d) = -(R.val 1 2 * R.val 0 2) := by
    have : 4 * b ^ 2 * (c * d) = (2 * (b * c)) * (2 * (b * d)) := by ring
    rw [this, h2bc, h2bd]; ring
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  · linarith [hd_sq', hunit]
  ·
    have h2b2_ne : (2 : ℝ) * b ^ 2 ≠ 0 := by positivity
    have hcd_val : 2 * (c * d) = -(R.val 0 1) := by
      have h4b2_eq : 4 * b ^ 2 = 2 * (1 + R.val 2 2) := by linarith [hb_sq]
      have h1 : 4 * b ^ 2 * (c * d) + R.val 0 1 * (1 + R.val 2 2) = 0 := by
        nlinarith [hort_key, hcd4]
      have h3 : (1 + R.val 2 2) * (2 * (c * d) + R.val 0 1) = 0 := by
        linear_combination h1 - (c * d) * h4b2_eq
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exfalso; linarith [h22]
      · linarith
    linarith
  · nlinarith [hbd]
  · have hcd_val : 2 * (c * d) = -(R.val 0 1) := by
      have h4b2_eq : 4 * b ^ 2 = 2 * (1 + R.val 2 2) := by linarith [hb_sq]
      have h1 : 4 * b ^ 2 * (c * d) + R.val 0 1 * (1 + R.val 2 2) = 0 := by
        nlinarith [hort_key, hcd4]
      have h3 : (1 + R.val 2 2) * (2 * (c * d) + R.val 0 1) = 0 := by
        linear_combination h1 - (c * d) * h4b2_eq
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exfalso; linarith [h22]
      · linarith
    nlinarith [hsym01]
  · linarith [hc_sq', hunit]
  · nlinarith [hbc]
  · nlinarith [hbd, hsym02]
  · nlinarith [hbc, hsym12]
  · linarith [hb_sq, hunit]

set_option maxHeartbeats 3200000 in
private lemma surj_of_trace_neg1_case11 (R : SpecialOrthogonalGroup 3)
    (htr_eq : R.val 0 0 + R.val 1 1 + R.val 2 2 = -1)
    (hsym01 : R.val 0 1 = R.val 1 0)
    (hsym02 : R.val 0 2 = R.val 2 0)
    (hsym12 : R.val 1 2 = R.val 2 1)
    (hrow0 : R.val 0 0 ^ 2 + R.val 0 1 ^ 2 + R.val 0 2 ^ 2 = 1)
    (_hort01 : R.val 0 0 * R.val 0 1 + R.val 0 1 * R.val 1 1 + R.val 0 2 * R.val 1 2 = 0)
    (hcof22 : R.val 0 0 * R.val 1 1 - R.val 0 1 ^ 2 = R.val 2 2)
    (h22_eq : R.val 2 2 = -1)
    (hR02_zero : R.val 0 2 = 0) (hR12_zero : R.val 1 2 = 0)
    (h11 : 0 < 1 + R.val 1 1) :
    R ∈ Set.range SU2_to_SO3 := by
  have hR00R11 : R.val 0 0 = -(R.val 1 1) := by linarith
  set cv := Real.sqrt ((1 + R.val 1 1) / 2) with hc_def
  have hc_pos : 0 < cv := Real.sqrt_pos_of_pos (by linarith)
  have hc_sq : cv ^ 2 = (1 + R.val 1 1) / 2 := Real.sq_sqrt (by linarith)
  have hc_ne : cv ≠ 0 := ne_of_gt hc_pos
  set dv := -(R.val 0 1) / (2 * cv) with hd_def
  have hd_sq : dv ^ 2 = R.val 0 1 ^ 2 / (4 * cv ^ 2) := by rw [hd_def]; ring
  have hunit : (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + cv ^ 2 + dv ^ 2 = 1 := by
    simp only [zero_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add]
    rw [hd_sq, hc_sq]
    have h4c2_ne : (4 : ℝ) * cv ^ 2 ≠ 0 := by positivity
    field_simp
    nlinarith [hR02_zero]
  set U := su2OfQuat 0 0 cv dv hunit
  have hcvdv : cv * dv = -(R.val 0 1) / 2 := by rw [hd_def]; field_simp
  have hdv_sq' : dv ^ 2 = 1 - cv ^ 2 := by linarith [hunit]
  suffices h : adjointMatrix U = R.val from ⟨U, Subtype.ext h⟩
  rw [adjointMatrix_su2OfQuat]
  have hR10 : R.val 1 0 = R.val 0 1 := hsym01.symm
  have hR20 : R.val 2 0 = R.val 0 2 := hsym02.symm
  have hR21 : R.val 2 1 = R.val 1 2 := hsym12.symm
  have h2cvdv : 2 * cv * dv = -(R.val 0 1) := by nlinarith [hcvdv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply]
  all_goals (first
    | linarith [hc_sq, hR00R11, hdv_sq']
    | nlinarith [h2cvdv]
    | linarith [hR02_zero]
    | linarith [hR12_zero]
    | linarith [hc_sq, hunit]
    | nlinarith [h2cvdv, hR10]
    | linarith [hR02_zero, hR20]
    | linarith [hR12_zero, hR21]
    | linarith [hunit, h22_eq])

set_option maxHeartbeats 3200000 in
lemma SU2_to_SO3_surjective : Function.Surjective SU2_to_SO3 := by
  intro R
  by_cases htr : 0 < 1 + R.val 0 0 + R.val 1 1 + R.val 2 2
  · exact surj_of_trace_pos R htr
  ·
    push_neg at htr
    have htr_eq : R.val 0 0 + R.val 1 1 + R.val 2 2 = -1 := by
      have := (trace_bound R).1; linarith
    have hasq := antisym_sq_identity R
    have hasq_zero : (R.val 0 1 - R.val 1 0) ^ 2 + (R.val 0 2 - R.val 2 0) ^ 2 +
        (R.val 1 2 - R.val 2 1) ^ 2 = 0 := by
      have : (1 + (R.val 0 0 + R.val 1 1 + R.val 2 2)) *
             (3 - (R.val 0 0 + R.val 1 1 + R.val 2 2)) = 0 := by
        rw [htr_eq]; ring
      linarith
    have hsq01 : (R.val 0 1 - R.val 1 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (R.val 0 2 - R.val 2 0), sq_nonneg (R.val 1 2 - R.val 2 1)]
    have hsq02 : (R.val 0 2 - R.val 2 0) ^ 2 = 0 := by
      nlinarith [sq_nonneg (R.val 0 1 - R.val 1 0), sq_nonneg (R.val 1 2 - R.val 2 1)]
    have hsq12 : (R.val 1 2 - R.val 2 1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (R.val 0 1 - R.val 1 0), sq_nonneg (R.val 0 2 - R.val 2 0)]
    have hsym01 : R.val 0 1 = R.val 1 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq01)
    have hsym02 : R.val 0 2 = R.val 2 0 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq02)
    have hsym12 : R.val 1 2 = R.val 2 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq12)
    have hRRT : R.val * R.val.transpose = 1 := R.prop.1
    have hRTR : R.val.transpose * R.val = 1 := mul_eq_one_comm.mp R.prop.1
    have hrow0 : R.val 0 0 ^ 2 + R.val 0 1 ^ 2 + R.val 0 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRRT 0) 0
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hrow1 : R.val 1 0 ^ 2 + R.val 1 1 ^ 2 + R.val 1 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRRT 1) 1
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hrow2 : R.val 2 0 ^ 2 + R.val 2 1 ^ 2 + R.val 2 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRRT 2) 2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hcol0 : R.val 0 0 ^ 2 + R.val 1 0 ^ 2 + R.val 2 0 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRTR 0) 0
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hcol2 : R.val 0 2 ^ 2 + R.val 1 2 ^ 2 + R.val 2 2 ^ 2 = 1 := by
      have h := congr_fun (congr_fun hRTR 2) 2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      simp only [sq]; linarith
    have hort01 : R.val 0 0 * R.val 0 1 + R.val 0 1 * R.val 1 1 + R.val 0 2 * R.val 1 2 = 0 := by
      have h := congr_fun (congr_fun hRRT 0) 1
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      rw [← hsym01] at h; linarith
    have hort02 : R.val 0 0 * R.val 0 2 + R.val 0 1 * R.val 1 2 + R.val 0 2 * R.val 2 2 = 0 := by
      have h := congr_fun (congr_fun hRRT 0) 2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      rw [← hsym02, ← hsym12] at h; linarith
    have hort12 : R.val 0 1 * R.val 0 2 + R.val 1 1 * R.val 1 2 + R.val 1 2 * R.val 2 2 = 0 := by
      have h := congr_fun (congr_fun hRRT 1) 2
      simp [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three] at h
      rw [← hsym01, ← hsym02, ← hsym12] at h; linarith
    have hadj_eq : R.val.adjugate = R.val.transpose := by
      have h1 : R.val * R.val.adjugate = 1 := by
        have := Matrix.mul_adjugate R.val; rw [R.prop.2, one_smul] at this; exact this
      calc R.val.adjugate = 1 * R.val.adjugate := (Matrix.one_mul _).symm
        _ = (R.val.transpose * R.val) * R.val.adjugate := by rw [hRTR]
        _ = R.val.transpose * (R.val * R.val.adjugate) := by rw [Matrix.mul_assoc]
        _ = R.val.transpose * 1 := by rw [h1]
        _ = R.val.transpose := Matrix.mul_one _
    have hadj := Matrix.adjugate_fin_three R.val
    have hcof00 : R.val 1 1 * R.val 2 2 - R.val 1 2 ^ 2 = R.val 0 0 := by
      have h := congr_fun (congr_fun hadj_eq 0) 0
      rw [hadj] at h; simp [Matrix.transpose_apply] at h
      rw [← hsym12] at h; nlinarith
    have hcof11 : R.val 0 0 * R.val 2 2 - R.val 0 2 ^ 2 = R.val 1 1 := by
      have h := congr_fun (congr_fun hadj_eq 1) 1
      rw [hadj] at h; simp [Matrix.transpose_apply] at h
      rw [← hsym02] at h; nlinarith
    have hcof22 : R.val 0 0 * R.val 1 1 - R.val 0 1 ^ 2 = R.val 2 2 := by
      have h := congr_fun (congr_fun hadj_eq 2) 2
      rw [hadj] at h; simp [Matrix.transpose_apply] at h
      rw [← hsym01] at h; nlinarith
    have hdiag_sum : (1 + R.val 0 0) + (1 + R.val 1 1) + (1 + R.val 2 2) = 2 := by linarith
    have hd0 : 0 ≤ 1 + R.val 0 0 := by nlinarith [sq_nonneg (R.val 0 1), sq_nonneg (R.val 0 2)]
    have hd1 : 0 ≤ 1 + R.val 1 1 := by nlinarith [sq_nonneg (R.val 1 0), sq_nonneg (R.val 1 2)]
    have hd2 : 0 ≤ 1 + R.val 2 2 := by nlinarith [sq_nonneg (R.val 2 0), sq_nonneg (R.val 2 1)]
    by_cases h22 : 0 < 1 + R.val 2 2
    ·
      exact surj_of_trace_neg1_case22 R htr_eq hsym01 hsym02 hsym12
        hrow0 hrow1 hrow2 hort01 hort02 hort12
        hcof00 hcof11 hcof22 h22
    · push_neg at h22
      have h22_eq : R.val 2 2 = -1 := by linarith
      have hrow2_zero : R.val 2 0 ^ 2 + R.val 2 1 ^ 2 = 0 := by nlinarith
      have hR20_zero : R.val 2 0 = 0 := by
        have := sq_nonneg (R.val 2 1); nlinarith [sq_nonneg (R.val 2 0)]
      have hR21_zero : R.val 2 1 = 0 := by
        have := sq_nonneg (R.val 2 0); nlinarith [sq_nonneg (R.val 2 1)]
      have hR02_zero : R.val 0 2 = 0 := by linarith [hsym02]
      have hR12_zero : R.val 1 2 = 0 := by linarith [hsym12]
      by_cases h11 : 0 < 1 + R.val 1 1
      ·
        exact surj_of_trace_neg1_case11 R htr_eq hsym01 hsym02 hsym12
          hrow0 hort01 hcof22 h22_eq hR02_zero hR12_zero h11
      · push_neg at h11
        have h11_eq : R.val 1 1 = -1 := by linarith
        have h00_eq : R.val 0 0 = 1 := by linarith
        have hR01_zero : R.val 0 1 = 0 := by nlinarith [sq_nonneg (R.val 0 1)]
        have hunit : (0:ℝ) ^ 2 + (0:ℝ) ^ 2 + (0:ℝ) ^ 2 + (1:ℝ) ^ 2 = 1 := by norm_num
        refine ⟨su2OfQuat 0 0 0 1 hunit, Subtype.ext ?_⟩
        show adjointMatrix (su2OfQuat 0 0 0 1 hunit) = R.val
        rw [adjointMatrix_su2OfQuat]
        have hR10 : R.val 1 0 = 0 := by linarith [hsym01]
        have hR20 : R.val 2 0 = 0 := by linarith [hsym02]
        have hR21 : R.val 2 1 = 0 := by linarith [hsym12]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.of_apply] <;>
          linarith [h00_eq, h11_eq, h22_eq, hR01_zero, hR02_zero, hR12_zero,
                    hR10, hR20, hR21]

theorem SU2_double_covers_SO3 :
    ∃ (ρ : SpecialUnitaryGroup 2 →* SpecialOrthogonalGroup 3),
      Function.Surjective ρ ∧ Set.ncard (ρ.ker : Set (SpecialUnitaryGroup 2)) = 2 :=
  ⟨SU2_to_SO3, SU2_to_SO3_surjective, ker_ncard⟩

end SpecialOrthogonalGroup

def SO_into_O (n : ℕ) (A : SpecialOrthogonalGroup n) :
    { B : Matrix (Fin n) (Fin n) ℝ // B * Matrix.transpose B = 1 } :=
  ⟨A.val, A.prop.1⟩

def bakryEmeryCurvature_SUN (N : ℕ) : ℝ := N / 4

theorem bakryEmeryCurvature_SUN_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < bakryEmeryCurvature_SUN N := by
  unfold bakryEmeryCurvature_SUN
  exact div_pos (Nat.cast_pos.mpr hN) (by norm_num)

def logSobolevConstant_SUN (N : ℕ) : ℝ := bakryEmeryCurvature_SUN N

theorem logSobolevConstant_eq_curvature (N : ℕ) :
    logSobolevConstant_SUN N = bakryEmeryCurvature_SUN N := rfl

theorem logSobolevConstant_SUN_pos (N : ℕ) (hN : 1 ≤ N) :
    0 < logSobolevConstant_SUN N :=
  bakryEmeryCurvature_SUN_pos N hN

theorem bakryEmeryCurvature_SU2 :
    bakryEmeryCurvature_SUN 2 = 1 / 2 := by
  unfold bakryEmeryCurvature_SUN; norm_num

theorem bakryEmeryCurvature_SU3 :
    bakryEmeryCurvature_SUN 3 = 3 / 4 := by
  unfold bakryEmeryCurvature_SUN; norm_num

def killingFormCoefficient_SUN (N : ℕ) : ℝ := 2 * N

end PhysProof

end

namespace PhysProof
assert_no_sorry SpecialOrthogonalGroup.adjointMatrix_orthogonal
assert_no_sorry SpecialOrthogonalGroup.SU2_double_covers_SO3
assert_no_sorry SpecialOrthogonalGroup.SU2_to_SO3_surjective
assert_no_sorry SpecialOrthogonalGroup.adjointMatrix_det
assert_no_sorry SpecialOrthogonalGroup.ker_subset_pair
assert_no_sorry SpecialOrthogonalGroup.surj_of_trace_pos
end PhysProof
