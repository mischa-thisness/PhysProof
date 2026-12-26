import PhysProof.QuantumInfo.Channel
import Mathlib.Analysis.CStarAlgebra.Matrix
import PhysProof.Util.AssertPureKernel

/-! Complex Matrix Powers and Channel Adjoints — Spectral complex powers of a positive definite complex matrix, the trace adjoint of a linear matrix map, and a trace bound by the operator norm. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder

namespace PhysProof.QuantumInfo.ChannelAdjoint

variable {m n : Type*} [Fintype m] [Fintype n]

section ComplexPower

variable [DecidableEq m] {A B : Matrix m m ℂ}

def posDefCpow (hA : A.PosDef) (z : ℂ) : Matrix m m ℂ :=
  (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
    Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ z) *
    star (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ)

theorem posDefCpow_def (hA : A.PosDef) (z : ℂ) :
    posDefCpow hA z = (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) *
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ z) *
      star (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ) :=
  rfl

theorem posDefCpow_add (hA : A.PosDef) (w z : ℂ) :
    posDefCpow hA (w + z) = posDefCpow hA w * posDefCpow hA z := by
  have hU := Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary
  have hD : Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ (w + z)) =
      Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ w) *
        Matrix.diagonal (fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ z) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    exact Complex.cpow_add w z (Complex.ofReal_ne_zero.mpr (hA.eigenvalues_pos i).ne')
  simp only [posDefCpow, hD, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (star (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ))
    (hA.isHermitian.eigenvectorUnitary : Matrix m m ℂ), hU, Matrix.one_mul]

theorem posDefCpow_zero (hA : A.PosDef) : posDefCpow hA 0 = 1 := by
  simp only [posDefCpow, Complex.cpow_zero, Matrix.diagonal_one, Matrix.mul_one]
  exact Unitary.coe_mul_star_self hA.isHermitian.eigenvectorUnitary

theorem posDefCpow_one (hA : A.PosDef) : posDefCpow hA 1 = A := by
  have h := hA.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  simp only [posDefCpow, Complex.cpow_one]
  exact h.symm

theorem conjTranspose_posDefCpow (hA : A.PosDef) (z : ℂ) :
    (posDefCpow hA z)ᴴ = posDefCpow hA (star z) := by
  have hD : star (fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ z) =
      fun i => (hA.isHermitian.eigenvalues i : ℂ) ^ star z := by
    funext i
    have harg : (hA.isHermitian.eigenvalues i : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg (hA.eigenvalues_pos i).le]
      exact Real.pi_pos.ne
    have h := Complex.cpow_conj (hA.isHermitian.eigenvalues i : ℂ) z harg
    rw [Complex.conj_ofReal] at h
    exact h.symm
  simp only [posDefCpow, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose, hD, Matrix.mul_assoc]

theorem isHermitian_posDefCpow_ofReal (hA : A.PosDef) (r : ℝ) :
    (posDefCpow hA (r : ℂ)).IsHermitian := by
  rw [Matrix.IsHermitian, conjTranspose_posDefCpow, Complex.star_def, Complex.conj_ofReal]

theorem posDef_conj_posDefCpow_ofReal (hA : A.PosDef) (hB : B.PosDef) (r : ℝ) :
    (posDefCpow hB (r : ℂ) * A * posDefCpow hB (r : ℂ)).PosDef := by
  have hinv : posDefCpow hB (-(r : ℂ)) * posDefCpow hB (r : ℂ) = 1 := by
    rw [← posDefCpow_add, neg_add_cancel, posDefCpow_zero]
  have hinj : Function.Injective (posDefCpow hB (r : ℂ)).mulVec := fun x y hxy => by
    have h := congrArg (posDefCpow hB (-(r : ℂ))).mulVec hxy
    simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using h
  have h := hA.conjTranspose_mul_mul_same hinj
  rwa [(isHermitian_posDefCpow_ofReal hB r).eq] at h

theorem posDef_posDefCpow_ofReal (hA : A.PosDef) (r : ℝ) :
    (posDefCpow hA (r : ℂ)).PosDef := by
  have h := posDef_conj_posDefCpow_ofReal (Matrix.PosDef.one (n := m) (R := ℂ)) hA (r / 2)
  rwa [Matrix.mul_one, ← posDefCpow_add, ← Complex.ofReal_add, add_halves] at h

theorem posDefCpow_I_mul_mem_unitaryGroup (hA : A.PosDef) (t : ℝ) :
    posDefCpow hA (Complex.I * (t : ℂ)) ∈ Matrix.unitaryGroup m ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, conjTranspose_posDefCpow,
    ← posDefCpow_add]
  have hz : Complex.I * (t : ℂ) + star (Complex.I * (t : ℂ)) = 0 := by
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hz, posDefCpow_zero]

end ComplexPower

section Adjoint

def IsPositiveMap (Φ : MatrixMap m n ℂ) : Prop :=
  ∀ ⦃X : Matrix m m ℂ⦄, X.PosSemidef → (Φ X).PosSemidef

variable [DecidableEq m]

def adjointMap (Φ : MatrixMap m n ℂ) : MatrixMap n m ℂ where
  toFun P := Matrix.of fun i j => (P * Φ (Matrix.single j i 1)).trace
  map_add' P Q := by
    ext i j
    simp only [Matrix.of_apply, Matrix.add_apply, Matrix.add_mul, Matrix.trace_add]
  map_smul' c P := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.trace_smul,
      RingHom.id_apply]

omit [Fintype m] in
theorem adjointMap_apply (Φ : MatrixMap m n ℂ) (P : Matrix n n ℂ) (i j : m) :
    adjointMap Φ P i j = (P * Φ (Matrix.single j i 1)).trace :=
  rfl

theorem trace_adjointMap_mul (Φ : MatrixMap m n ℂ) (P : Matrix n n ℂ) (X : Matrix m m ℂ) :
    (adjointMap Φ P * X).trace = (P * Φ X).trace := by
  have hΦ : Φ X = ∑ j : m, ∑ i : m, X j i • Φ (Matrix.single j i 1) := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single X]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hΦ]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul,
    ← adjointMap_apply]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem adjointMap_one [DecidableEq n] {Φ : MatrixMap m n ℂ} (hΦ : Φ.IsTracePreserving) :
    adjointMap Φ 1 = 1 := by
  ext i j
  rw [adjointMap_apply, Matrix.one_mul, hΦ, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Matrix.trace_single_eq_same, ite_eq_left rfl]
  · rw [Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm hij), ite_eq_right hij]

open scoped Matrix.Norms.L2Operator in
theorem exists_eq_conjTranspose_mul_self {P : Matrix n n ℂ}
    (hP : P.PosSemidef) : ∃ R : Matrix n n ℂ, P = Rᴴ * R := by
  classical
  exact CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg

omit [Fintype m] [DecidableEq m] in
theorem trace_mul_nonneg {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  obtain ⟨R, rfl⟩ := exists_eq_conjTranspose_mul_self hQ
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hP.mul_mul_conjTranspose_same R).trace_nonneg

theorem IsPositiveMap.adjointMap {Φ : MatrixMap m n ℂ} (hΦ : IsPositiveMap Φ) :
    IsPositiveMap (adjointMap Φ) := by
  intro P hP
  rw [Matrix.posSemidef_iff_dotProduct_mulVec_of_complex]
  intro x
  have h := trace_mul_nonneg hP (hΦ (Matrix.posSemidef_vecMulVec_self_star x))
  rwa [← trace_adjointMap_mul, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm] at h

end Adjoint

section TraceBound

open scoped Matrix.Norms.L2Operator

theorem norm_dotProduct_mulVec_le [DecidableEq n] (Y : Matrix n n ℂ) (x : n → ℂ) :
    ‖star x ⬝ᵥ Y *ᵥ x‖ ≤ ‖Y‖ * (star x ⬝ᵥ x).re := by
  let v : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have h1 : star x ⬝ᵥ Y *ᵥ x = inner ℂ v (WithLp.toLp 2 (Y *ᵥ x) : EuclideanSpace ℂ n) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have h2 : (star x ⬝ᵥ x).re = ‖v‖ * ‖v‖ := by
    have h := inner_self_eq_norm_mul_norm (𝕜 := ℂ) v
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    exact h
  rw [h1, h2]
  calc ‖inner ℂ v (WithLp.toLp 2 (Y *ᵥ x) : EuclideanSpace ℂ n)‖
      ≤ ‖v‖ * ‖(WithLp.toLp 2 (Y *ᵥ x) : EuclideanSpace ℂ n)‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖Y‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (Matrix.l2_opNorm_mulVec Y v) (norm_nonneg v)
    _ = ‖Y‖ * (‖v‖ * ‖v‖) := by ring

theorem norm_trace_mul_posSemidef_le [DecidableEq n] (Y : Matrix n n ℂ) {P : Matrix n n ℂ}
    (hP : P.PosSemidef) : ‖(Y * P).trace‖ ≤ ‖Y‖ * P.trace.re := by
  obtain ⟨R, rfl⟩ := exists_eq_conjTranspose_mul_self hP
  have h1 : (Y * (Rᴴ * R)).trace = ∑ i : n, star (star (R i)) ⬝ᵥ Y *ᵥ star (R i) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [star_star]
    rfl
  have h2 : (Rᴴ * R).trace.re = ∑ i : n, (star (star (R i)) ⬝ᵥ star (R i)).re := by
    rw [Matrix.trace_mul_comm, ← Complex.re_sum]
    simp only [star_star]
    rfl
  rw [h1, h2, Finset.mul_sum]
  exact (norm_sum_le _ _).trans
    (Finset.sum_le_sum fun i _ => norm_dotProduct_mulVec_le Y (star (R i)))

end TraceBound

theorem sum_vecMulVec_orthonormalBasis [DecidableEq n] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ (EuclideanSpace ℂ n)) :
    ∑ i : ι, Matrix.vecMulVec (b i).ofLp (star (b i).ofLp) = 1 := by
  ext x y
  have h := b.sum_inner_mul_inner (EuclideanSpace.single x (1 : ℂ))
    (EuclideanSpace.single y (1 : ℂ))
  simpa [Matrix.sum_apply, Matrix.vecMulVec_apply, EuclideanSpace.inner_single_left,
    EuclideanSpace.inner_single_right, Matrix.one_apply, eq_comm] using h

end PhysProof.QuantumInfo.ChannelAdjoint

assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.posDefCpow_add
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.conjTranspose_posDefCpow
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.posDef_conj_posDefCpow_ofReal
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.posDefCpow_I_mul_mem_unitaryGroup
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.trace_adjointMap_mul
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.adjointMap_one
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.IsPositiveMap.adjointMap
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.norm_trace_mul_posSemidef_le
assert_pure_kernel PhysProof.QuantumInfo.ChannelAdjoint.sum_vecMulVec_orthonormalBasis
