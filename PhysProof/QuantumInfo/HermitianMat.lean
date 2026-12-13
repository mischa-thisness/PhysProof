import PhysProof.QuantumInfo.Prob
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Hermitian Matrices and Matrix Utilities — Loewner order, Hilbert-Schmidt inner product, CFC, exp, log, rpow, partial trace, and kernel support. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

notation "𝐔[" n "]" => Matrix.unitaryGroup n ℂ

section MatrixHelpers

namespace Matrix

variable {a b d e R : Type*}

private theorem unitary_mul_conjTranspose [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) : U.val * U.valᴴ = 1 :=
  Unitary.coe_mul_star_self U

private theorem unitary_conjTranspose_mul [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) : U.valᴴ * U.val = 1 :=
  Unitary.coe_star_mul_self U

private theorem euclidean_inner_eq [Fintype d] (x y : EuclideanSpace ℂ d) :
    inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]

def traceLeft [Fintype a] [AddCommMonoid R]
    (M : Matrix (a × b) (a × b) R) : Matrix b b R :=
  Matrix.of fun i j => ∑ k : a, M (k, i) (k, j)

def traceRight [Fintype b] [AddCommMonoid R]
    (M : Matrix (a × b) (a × b) R) : Matrix a a R :=
  Matrix.of fun i j => ∑ k : b, M (i, k) (j, k)

@[simp]
theorem traceLeft_apply [Fintype a] [AddCommMonoid R]
    (M : Matrix (a × b) (a × b) R) (i j : b) :
    M.traceLeft i j = ∑ k : a, M (k, i) (k, j) := rfl

@[simp]
theorem traceRight_apply [Fintype b] [AddCommMonoid R]
    (M : Matrix (a × b) (a × b) R) (i j : a) :
    M.traceRight i j = ∑ k : b, M (i, k) (j, k) := rfl

theorem traceLeft_trace [Fintype a] [Fintype b] [AddCommMonoid R]
    (M : Matrix (a × b) (a × b) R) :
    M.traceLeft.trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceLeft_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

theorem traceRight_trace [Fintype a] [Fintype b] [AddCommMonoid R]
    (M : Matrix (a × b) (a × b) R) :
    M.traceRight.trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, traceRight_apply, Fintype.sum_prod_type]

theorem IsHermitian.traceLeft [Fintype a] [AddCommMonoid R] [StarAddMonoid R]
    {M : Matrix (a × b) (a × b) R} (hM : M.IsHermitian) :
    M.traceLeft.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, traceLeft_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrFun₂ hM (k, i) (k, j)
  simpa [Matrix.conjTranspose_apply] using h

theorem IsHermitian.traceRight [Fintype b] [AddCommMonoid R] [StarAddMonoid R]
    {M : Matrix (a × b) (a × b) R} (hM : M.IsHermitian) :
    M.traceRight.IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, traceRight_apply, star_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h := congrFun₂ hM (i, k) (j, k)
  simpa [Matrix.conjTranspose_apply] using h

private theorem dotProduct_traceLeft [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (M : Matrix (a × b) (a × b) ℂ) (x : b → ℂ) :
    star x ⬝ᵥ M.traceLeft.mulVec x =
      ∑ k : a, star (fun p : a × b => if p.1 = k then x p.2 else 0) ⬝ᵥ
        M.mulVec (fun p : a × b => if p.1 = k then x p.2 else 0) := by
  have h1 : star x ⬝ᵥ M.traceLeft.mulVec x =
      ∑ k : a, ∑ i : b, ∑ j : b, star (x i) * M (k, i) (k, j) * x j := by
    have ha : star x ⬝ᵥ M.traceLeft.mulVec x =
        ∑ i : b, ∑ j : b, ∑ k : a, star (x i) * M (k, i) (k, j) * x j := by
      simp only [dotProduct, Matrix.mulVec, traceLeft_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [ha, Finset.sum_comm_cycle]
  have h2 : (∑ k : a, star (fun p : a × b => if p.1 = k then x p.2 else 0) ⬝ᵥ
      M.mulVec (fun p : a × b => if p.1 = k then x p.2 else 0)) =
      ∑ k : a, ∑ i : b, ∑ j : b, star (x i) * M (k, i) (k, j) * x j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    have hinner : ∀ p1 : a, ∀ p2 : b,
        (∑ q1 : a, ∑ q2 : b, M (p1, p2) (q1, q2) * if q1 = k then x q2 else 0) =
        ∑ j : b, M (p1, p2) (k, j) * x j := fun p1 p2 => by
      have hite : ∀ q1 : a, (∑ q2 : b, M (p1, p2) (q1, q2) * if q1 = k then x q2 else 0) =
          if q1 = k then ∑ q2 : b, M (p1, p2) (q1, q2) * x q2 else 0 := fun q1 => by
        split_ifs <;> simp
      simp_rw [hite]
      simp
    simp_rw [hinner]
    have houter : ∀ p1 : a,
        (∑ p2 : b, star (if p1 = k then x p2 else 0) * ∑ j : b, M (p1, p2) (k, j) * x j) =
        if p1 = k then ∑ i : b, ∑ j : b, star (x i) * M (p1, i) (k, j) * x j else 0 := fun p1 => by
      split_ifs with hp
      · simp only [Finset.mul_sum, mul_assoc]
      · simp
    simp_rw [houter]
    simp
  exact h1.trans h2.symm

private theorem dotProduct_traceRight [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (M : Matrix (a × b) (a × b) ℂ) (x : a → ℂ) :
    star x ⬝ᵥ M.traceRight.mulVec x =
      ∑ k : b, star (fun p : a × b => if p.2 = k then x p.1 else 0) ⬝ᵥ
        M.mulVec (fun p : a × b => if p.2 = k then x p.1 else 0) := by
  have h1 : star x ⬝ᵥ M.traceRight.mulVec x =
      ∑ k : b, ∑ i : a, ∑ j : a, star (x i) * M (i, k) (j, k) * x j := by
    have ha : star x ⬝ᵥ M.traceRight.mulVec x =
        ∑ i : a, ∑ j : a, ∑ k : b, star (x i) * M (i, k) (j, k) * x j := by
      simp only [dotProduct, Matrix.mulVec, traceRight_apply, Pi.star_apply,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by ring
    rw [ha, Finset.sum_comm_cycle]
  have h2 : (∑ k : b, star (fun p : a × b => if p.2 = k then x p.1 else 0) ⬝ᵥ
      M.mulVec (fun p : a × b => if p.2 = k then x p.1 else 0)) =
      ∑ k : b, ∑ i : a, ∑ j : a, star (x i) * M (i, k) (j, k) * x j := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
    have hinner : ∀ p1 : a, ∀ p2 : b,
        (∑ q1 : a, ∑ q2 : b, M (p1, p2) (q1, q2) * if q2 = k then x q1 else 0) =
        ∑ j : a, M (p1, p2) (j, k) * x j := fun p1 p2 => by
      refine Finset.sum_congr rfl fun q1 _ => ?_
      simp [mul_ite]
    simp_rw [hinner]
    refine Finset.sum_congr rfl fun i _ => ?_
    have houter : ∀ p2 : b,
        star (if p2 = k then x i else 0) * (∑ j : a, M (i, p2) (j, k) * x j) =
        if p2 = k then ∑ j : a, star (x i) * M (i, p2) (j, k) * x j else 0 := fun p2 => by
      split_ifs with hp
      · simp only [Finset.mul_sum, mul_assoc]
      · simp
    simp_rw [houter]
    simp
  exact h1.trans h2.symm

theorem PosSemidef.traceLeft [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {M : Matrix (a × b) (a × b) ℂ} (hM : M.PosSemidef) :
    M.traceLeft.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨hM.1.traceLeft, fun x => ?_⟩
  rw [dotProduct_traceLeft]
  exact Finset.sum_nonneg fun k _ => hM.2 _

theorem PosSemidef.traceRight [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {M : Matrix (a × b) (a × b) ℂ} (hM : M.PosSemidef) :
    M.traceRight.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨hM.1.traceRight, fun x => ?_⟩
  rw [dotProduct_traceRight]
  exact Finset.sum_nonneg fun k _ => hM.2 _

theorem PosDef.traceRight [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] [Nonempty b]
    {M : Matrix (a × b) (a × b) ℂ} (hM : M.PosDef) :
    M.traceRight.PosDef := by
  have hps := (Matrix.posSemidef_iff_dotProduct_mulVec).mp hM.posSemidef
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hM ⊢
  refine ⟨hM.1.traceRight, fun x hx => ?_⟩
  let f : b → a × b → ℂ := fun k p => if p.2 = k then x p.1 else 0
  have hsum : star x ⬝ᵥ M.traceRight.mulVec x = ∑ k : b, star (f k) ⬝ᵥ M.mulVec (f k) :=
    dotProduct_traceRight M x
  rw [hsum]
  obtain ⟨k₀⟩ := ‹Nonempty b›
  have hne : f k₀ ≠ 0 := by
    intro h0
    apply hx
    funext i
    have hi := congrFun h0 (i, k₀)
    simpa [f] using hi
  have hpos : (0 : ℂ) < star (f k₀) ⬝ᵥ M.mulVec (f k₀) := hM.2 hne
  have hle : star (f k₀) ⬝ᵥ M.mulVec (f k₀) ≤ ∑ k : b, star (f k) ⬝ᵥ M.mulVec (f k) :=
    Finset.single_le_sum (fun k _ => hps.2 (f k)) (Finset.mem_univ k₀)
  exact lt_of_lt_of_le hpos hle

theorem trace_mul_kron_one_right [Fintype a] [Fintype b] [DecidableEq b]
    (M : Matrix (a × b) (a × b) ℂ) (X : Matrix a a ℂ) :
    (M * (X ⊗ₖ (1 : Matrix b b ℂ))).trace = (M.traceRight * X).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kronecker_apply, Matrix.one_apply, traceRight_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_comm

theorem trace_mul_one_kron_right [Fintype a] [Fintype b] [DecidableEq a]
    (M : Matrix (a × b) (a × b) ℂ) (Y : Matrix b b ℂ) :
    (M * ((1 : Matrix a a ℂ) ⊗ₖ Y)).trace = (M.traceLeft * Y).trace := by
  have h1 : (M * ((1 : Matrix a a ℂ) ⊗ₖ Y)).trace =
      ∑ i : a, ∑ j : b, ∑ k : b, M (i, j) (i, k) * Y k j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kronecker_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Finset.sum_ite_eq']
  have h2 : (M.traceLeft * Y).trace =
      ∑ j : b, ∑ k : b, ∑ i : a, M (i, j) (i, k) * Y k j := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, traceLeft_apply, Finset.sum_mul]
  rw [h1, h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Finset.sum_comm

theorem PosSemidef.outer_self_conj [Fintype d] (v : d → ℂ) :
    (Matrix.vecMulVec v (star v)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · have h : star x ⬝ᵥ (Matrix.vecMulVec v (star v)).mulVec x =
        star (star v ⬝ᵥ x) * (star v ⬝ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
        star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h]
    exact star_mul_self_nonneg _

theorem PosSemidef.PosSemidef_kronecker [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    {A : Matrix a a ℂ} {B : Matrix b b ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (A ⊗ₖ B).PosSemidef := by
  let UA := hA.isHermitian.eigenvectorUnitary.val
  let UB := hB.isHermitian.eigenvectorUnitary.val
  let evA := hA.isHermitian.eigenvalues
  let evB := hB.isHermitian.eigenvalues
  have hUA : A = UA * Matrix.diagonal (fun i => (evA i : ℂ)) * UAᴴ := by
    simpa [UA, evA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.isHermitian.spectral_theorem
  have hUB : B = UB * Matrix.diagonal (fun j => (evB j : ℂ)) * UBᴴ := by
    simpa [UB, evB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hB.isHermitian.spectral_theorem
  have hdiag : (Matrix.diagonal (fun p : a × b =>
      ((evA p.1 * evB p.2 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro p
    exact Complex.zero_le_real.mpr
      (mul_nonneg (hA.eigenvalues_nonneg p.1) (hB.eigenvalues_nonneg p.2))
  have hU := hdiag.mul_mul_conjTranspose_same (UA ⊗ₖ UB)
  have heq : (UA ⊗ₖ UB) *
      Matrix.diagonal (fun p : a × b => ((evA p.1 * evB p.2 : ℝ) : ℂ)) *
      (UA ⊗ₖ UB)ᴴ = A ⊗ₖ B := by
    rw [Matrix.conjTranspose_kronecker, hUA, hUB, Matrix.mul_kronecker_mul,
      Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.kronecker_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  rwa [heq] at hU

theorem unitary_row_sum_norm_sq [Fintype d] [DecidableEq d] {U : Matrix d d ℂ}
    (hU : U * Uᴴ = 1) (i : d) : ∑ j : d, ‖U i j‖ ^ 2 = 1 := by
  have hi := congrFun₂ hU i i
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hi
  have hi' : (∑ j : d, ((‖U i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    refine (Finset.sum_congr rfl fun j _ => ?_).trans hi
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre := congrArg Complex.re hi'
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre

theorem unitary_col_sum_norm_sq [Fintype d] [DecidableEq d] {U : Matrix d d ℂ}
    (hU : Uᴴ * U = 1) (j : d) : ∑ i : d, ‖U i j‖ ^ 2 = 1 := by
  have hj := congrFun₂ hU j j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hj
  have hj' : (∑ i : d, ((‖U i j‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans hj
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hre := congrArg Complex.re hj'
  simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using hre

theorem unitaryGroup_row_norm [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (i : d) : ∑ j : d, ‖U.val i j‖ ^ 2 = 1 :=
  unitary_row_sum_norm_sq (unitary_mul_conjTranspose U) i

theorem isometry_preserves_norm [Fintype d] [Fintype e] [DecidableEq d]
    (V : Matrix e d ℂ) (hV : Vᴴ * V = 1) (x : EuclideanSpace ℂ d) :
    ‖(WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ e)‖ = ‖x‖ := by
  have hsq : ‖(WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ e)‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hdot : (∑ i : e, ((‖(V *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ)) =
        (∑ j : d, ((‖x.ofLp j‖ ^ 2 : ℝ) : ℂ)) := by
      have h1 : (∑ i : e, ((‖(V *ᵥ x.ofLp) i‖ ^ 2 : ℝ) : ℂ)) =
          star (V *ᵥ x.ofLp) ⬝ᵥ (V *ᵥ x.ofLp) := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h2 : (∑ j : d, ((‖x.ofLp j‖ ^ 2 : ℝ) : ℂ)) = star x.ofLp ⬝ᵥ x.ofLp := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have h3 : star (V *ᵥ x.ofLp) ⬝ᵥ (V *ᵥ x.ofLp) = star x.ofLp ⬝ᵥ ((Vᴴ * V) *ᵥ x.ofLp) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ← Matrix.dotProduct_mulVec]
      rw [h1, h2, h3, hV, Matrix.one_mulVec]
    have hre := congrArg Complex.re hdot
    simpa only [Complex.re_sum, Complex.ofReal_re] using hre
  have hnn1 : 0 ≤ ‖(WithLp.toLp 2 (V *ᵥ x.ofLp) : EuclideanSpace ℂ e)‖ := norm_nonneg _
  have hnn2 : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

end Matrix

theorem isClosed_unitaryGroup {d : Type*} [Fintype d] [DecidableEq d] :
    IsClosed (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) := by
  have heq : (Matrix.unitaryGroup d ℂ : Set (Matrix d d ℂ)) =
      {U : Matrix d d ℂ | Uᴴ * U = 1} := by
    ext U
    exact Matrix.mem_unitaryGroup_iff'
  rw [heq]
  exact isClosed_eq ((continuous_star.comp continuous_id).mul continuous_id) continuous_const

theorem _root_.Equiv.Perm.permMatrix_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {R : Type*} [CommRing R] [StarRing R] (σ : Equiv.Perm n) :
    σ.permMatrix R ∈ Matrix.unitaryGroup n R := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_permMatrix,
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]

end MatrixHelpers

theorem sqrt_two_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

theorem inv_sqrt_two_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
  rw [inv_pow, sqrt_two_sq]

theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← sq]
  exact inv_sqrt_two_sq

syntax "matrix_expand" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| matrix_expand) =>
    `(tactic| (
      try apply Subtype.ext
      ext i j
      (try fin_cases i) <;> (try fin_cases j) <;>
        (simp [Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four];
         try ring_nf;
         try simp [sqrt_two_sq, inv_sqrt_two_sq, inv_sqrt_two_mul_self];
         try norm_num;
         try ring)))
  | `(tactic| matrix_expand [$ls,*]) =>
    `(tactic| (
      try apply Subtype.ext
      ext i j
      (try fin_cases i) <;> (try fin_cases j) <;>
        (simp [$ls,*, Matrix.mul_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Matrix.kroneckerMap, Fin.sum_univ_two, Fin.sum_univ_three, Fin.sum_univ_four];
         try ring_nf;
         try simp [sqrt_two_sq, inv_sqrt_two_sq, inv_sqrt_two_mul_self];
         try norm_num;
         try ring)))

def HermitianMat (d 𝕜 : Type*) [Star 𝕜] : Type _ :=
  { M : Matrix d d 𝕜 // M.IsHermitian }

namespace HermitianMat

section Basic

variable {d 𝕜 : Type*} [Star 𝕜]

def mat (A : HermitianMat d 𝕜) : Matrix d d 𝕜 := A.1

theorem H (A : HermitianMat d 𝕜) : A.mat.IsHermitian := A.2

@[ext]
theorem ext {A B : HermitianMat d 𝕜} (h : A.mat = B.mat) : A = B :=
  Subtype.ext h

@[simp]
theorem mat_mk (M : Matrix d d 𝕜) (hM : M.IsHermitian) :
    mat (⟨M, hM⟩ : HermitianMat d 𝕜) = M := rfl

theorem mat_apply (A : HermitianMat d 𝕜) (i j : d) : A.mat i j = A.1 i j := rfl

@[simp]
theorem conjTranspose_mat (A : HermitianMat d 𝕜) : A.matᴴ = A.mat := A.2

end Basic

section Algebra

variable {d : Type*} [Fintype d]

instance : AddCommGroup (HermitianMat d ℂ) where
  zero := ⟨0, Matrix.isHermitian_zero⟩
  add A B := ⟨A.mat + B.mat, A.H.add B.H⟩
  neg A := ⟨-A.mat, A.H.neg⟩
  sub A B := ⟨A.mat - B.mat, A.H.sub B.H⟩
  nsmul n A := ⟨(n : ℂ) • A.mat, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_natCast, A.H.eq]⟩
  zsmul z A := ⟨(z : ℂ) • A.mat, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      map_intCast, A.H.eq]⟩
  add_assoc A B C := ext (add_assoc A.mat B.mat C.mat)
  zero_add A := ext (zero_add A.mat)
  add_zero A := ext (add_zero A.mat)
  nsmul_zero A := ext (by change ((0 : ℕ) : ℂ) • A.mat = 0; simp)
  nsmul_succ n A := ext (by
    change (((n + 1 : ℕ) : ℂ) • A.mat) = ((n : ℂ) • A.mat) + A.mat
    push_cast; rw [add_smul, one_smul])
  zsmul_zero' A := ext (by change ((0 : ℤ) : ℂ) • A.mat = 0; simp)
  zsmul_succ' n A := ext (by
    change (((Int.ofNat n.succ) : ℂ) • A.mat) = (((Int.ofNat n) : ℂ) • A.mat) + A.mat
    rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_natCast,
      Nat.cast_succ, add_smul, one_smul])
  zsmul_neg' n A := ext (by
    change (((Int.negSucc n) : ℂ) • A.mat) = -(((n.succ : ℕ) : ℂ) • A.mat)
    rw [Int.cast_negSucc, neg_smul])
  neg_add_cancel A := ext (neg_add_cancel A.mat)
  add_comm A B := ext (add_comm A.mat B.mat)
  sub_eq_add_neg A B := ext (sub_eq_add_neg A.mat B.mat)

instance [DecidableEq d] : One (HermitianMat d ℂ) := ⟨⟨1, Matrix.isHermitian_one⟩⟩

instance : Module ℝ (HermitianMat d ℂ) where
  smul r A := ⟨(r : ℂ) • A.mat, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, A.H.eq]⟩
  one_smul A := ext (by change (1 : ℂ) • A.mat = A.mat; simp)
  mul_smul r s A := ext (by
    change ((r * s : ℝ) : ℂ) • A.mat = (r : ℂ) • ((s : ℂ) • A.mat)
    simp [mul_smul])
  smul_zero r := ext (by change (r : ℂ) • (0 : Matrix d d ℂ) = 0; simp)
  smul_add r A B := ext (by
    change (r : ℂ) • (A.mat + B.mat) = (r : ℂ) • A.mat + (r : ℂ) • B.mat
    simp [smul_add])
  add_smul r s A := ext (by
    change ((r + s : ℝ) : ℂ) • A.mat = (r : ℂ) • A.mat + (s : ℂ) • A.mat
    simp [add_smul])
  zero_smul A := ext (by change (0 : ℂ) • A.mat = 0; simp)

@[simp] theorem mat_zero : (0 : HermitianMat d ℂ).mat = 0 := rfl
@[simp] theorem mat_one [DecidableEq d] : (1 : HermitianMat d ℂ).mat = 1 := rfl
@[simp] theorem mat_add (A B : HermitianMat d ℂ) : (A + B).mat = A.mat + B.mat := rfl
@[simp] theorem mat_neg (A : HermitianMat d ℂ) : (-A).mat = -A.mat := rfl
@[simp] theorem mat_sub (A B : HermitianMat d ℂ) : (A - B).mat = A.mat - B.mat := rfl
@[simp] theorem mat_smul (r : ℝ) (A : HermitianMat d ℂ) : (r • A).mat = (r : ℂ) • A.mat := rfl

@[simp]
theorem mat_finset_sum {ι : Type*} (f : ι → HermitianMat d ℂ) (s : Finset ι) :
    (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

instance [DecidableEq d] : Pow (HermitianMat d ℂ) ℕ :=
  ⟨fun A n => ⟨A.mat ^ n, A.H.pow n⟩⟩

@[simp]
theorem mat_pow [DecidableEq d] (A : HermitianMat d ℂ) (n : ℕ) : (A ^ n).mat = A.mat ^ n := rfl

instance : PartialOrder (HermitianMat d ℂ) where
  le A B := (B.mat - A.mat).PosSemidef
  le_refl A := by simpa using Matrix.PosSemidef.zero
  le_trans A B C hAB hBC := by
    have h := hBC.add hAB
    have heq : (C.mat - B.mat) + (B.mat - A.mat) = C.mat - A.mat := by abel
    rwa [heq] at h
  le_antisymm A B hAB hBA := by
    classical
    apply ext
    have h0 : B.mat - A.mat = 0 := by
      have hAB' := (Matrix.posSemidef_iff_dotProduct_mulVec).mp hAB
      have hBA' := (Matrix.posSemidef_iff_dotProduct_mulVec).mp
        (by simpa [neg_sub] using hBA : (-(B.mat - A.mat)).PosSemidef)
      have hspec : ∀ v : d → ℂ, star v ⬝ᵥ (B.mat - A.mat).mulVec v = 0 := fun v => by
        have h1 := hAB'.2 v
        have h2 := hBA'.2 v
        simp only [Matrix.neg_mulVec, dotProduct_neg] at h2
        exact le_antisymm (neg_nonneg.mp h2) h1
      have hherm := hAB.isHermitian
      have hdiag : ∀ k, hherm.eigenvalues k = 0 := fun k => by
        have hv := hspec (hherm.eigenvectorBasis k).ofLp
        have hev : (B.mat - A.mat).mulVec (hherm.eigenvectorBasis k).ofLp =
            (hherm.eigenvalues k : ℂ) • (hherm.eigenvectorBasis k).ofLp :=
          hherm.mulVec_eigenvectorBasis k
        rw [hev, dotProduct_smul, smul_eq_mul] at hv
        have hnorm : star (hherm.eigenvectorBasis k).ofLp ⬝ᵥ
            (hherm.eigenvectorBasis k).ofLp = 1 := by
          rw [← Matrix.euclidean_inner_eq, inner_self_eq_norm_sq_to_K,
            hherm.eigenvectorBasis.orthonormal.1 k]
          norm_num
        rw [hnorm, mul_one] at hv
        exact_mod_cast hv
      rw [hherm.spectral_theorem]
      have hzero : Matrix.diagonal (RCLike.ofReal ∘ hherm.eigenvalues : d → ℂ) = 0 := by
        ext i j; simp [Matrix.diagonal_apply, hdiag]
      rw [hzero, map_zero]
    exact (sub_eq_zero.mp h0).symm

theorem zero_le_iff {A : HermitianMat d ℂ} : 0 ≤ A ↔ A.mat.PosSemidef := by
  change (A.mat - 0).PosSemidef ↔ A.mat.PosSemidef
  simp

theorem le_iff {A B : HermitianMat d ℂ} : A ≤ B ↔ (B.mat - A.mat).PosSemidef := Iff.rfl

instance : IsOrderedAddMonoid (HermitianMat d ℂ) where
  add_le_add_left A B h C := by
    rw [le_iff] at h ⊢
    rw [mat_add, mat_add]
    simpa [add_sub_add_left_eq_sub] using h

instance : PosSMulMono ℝ (HermitianMat d ℂ) where
  smul_le_smul_of_nonneg_left r hr A B h := by
    rw [le_iff, mat_smul, mat_smul, ← smul_sub]
    exact h.smul (Complex.zero_le_real.mpr hr)

instance [DecidableEq d] : ZeroLEOneClass (HermitianMat d ℂ) where
  zero_le_one := zero_le_iff.mpr Matrix.PosSemidef.one

end Algebra

section TraceAndInner

variable {d : Type*} [Fintype d]

def trace (A : HermitianMat d ℂ) : ℝ := A.mat.trace.re

theorem trace_eq_re_trace (A : HermitianMat d ℂ) : A.trace = A.mat.trace.re := rfl

@[simp]
theorem trace_zero : (0 : HermitianMat d ℂ).trace = 0 := by
  simp [trace]

@[simp]
theorem trace_one [DecidableEq d] : (1 : HermitianMat d ℂ).trace = Fintype.card d := by
  simp [trace]

@[simp]
theorem trace_add (A B : HermitianMat d ℂ) : (A + B).trace = A.trace + B.trace := by
  simp [trace]

@[simp]
theorem trace_sub (A B : HermitianMat d ℂ) : (A - B).trace = A.trace - B.trace := by
  simp [trace]

@[simp]
theorem trace_neg (A : HermitianMat d ℂ) : (-A).trace = -A.trace := by
  simp [trace]

@[simp]
theorem trace_smul (r : ℝ) (A : HermitianMat d ℂ) : (r • A).trace = r * A.trace := by
  simp [trace]

theorem trace_eq_trace_complex (A : HermitianMat d ℂ) : (A.trace : ℂ) = A.mat.trace := by
  have him : A.mat.trace.im = 0 := by
    have hstar : star A.mat.trace = A.mat.trace := by
      rw [← Matrix.trace_conjTranspose, A.H.eq]
    have h := congrArg Complex.im hstar
    simp at h
    linarith
  exact Complex.ext rfl (by simpa using him.symm)

theorem sum_eigenvalues_eq_trace [DecidableEq d] (A : HermitianMat d ℂ) :
    ∑ i, A.H.eigenvalues i = A.trace := by
  have h := A.H.trace_eq_sum_eigenvalues
  have hre := congrArg Complex.re h
  simpa [trace] using hre.symm

theorem trace_nonneg {A : HermitianMat d ℂ} (hA : 0 ≤ A) : 0 ≤ A.trace := by
  classical
  rw [← sum_eigenvalues_eq_trace]
  exact Finset.sum_nonneg fun i _ => (zero_le_iff.mp hA).eigenvalues_nonneg i

theorem trace_pos [Nonempty d] {A : HermitianMat d ℂ} (hA : A.mat.PosDef) : 0 < A.trace := by
  classical
  rw [← sum_eigenvalues_eq_trace]
  obtain ⟨i₀⟩ := ‹Nonempty d›
  exact Finset.sum_pos (fun i _ => hA.eigenvalues_pos i) ⟨i₀, Finset.mem_univ i₀⟩

theorem trace_eq_one_iff (A : HermitianMat d ℂ) : A.trace = 1 ↔ A.mat.trace = 1 := by
  constructor
  · intro h; rw [← trace_eq_trace_complex, h, Complex.ofReal_one]
  · intro h; simp [trace, h]

private theorem inner_re_mul_nonneg (A : HermitianMat d ℂ) :
    0 ≤ (A.mat * A.mat).trace.re := by
  have h : (A.mat * A.mat).trace.re = ∑ i, ∑ j, ‖A.mat i j‖ ^ 2 := by
    have hmul : (A.mat * A.mat).trace = ∑ i, ∑ j, ((‖A.mat i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hj : A.mat j i = star (A.mat i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun₂ A.H.eq j i).symm
      rw [hj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hmul
    simpa only [Complex.re_sum, Complex.ofReal_re] using hre
  rw [h]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem inner_re_mul_self_eq_zero {A : HermitianMat d ℂ}
    (h : (A.mat * A.mat).trace.re = 0) : A = 0 := by
  have hsum : ∑ i, ∑ j, ‖A.mat i j‖ ^ 2 = 0 := by
    have hmul : (A.mat * A.mat).trace = ∑ i, ∑ j, ((‖A.mat i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hj : A.mat j i = star (A.mat i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun₂ A.H.eq j i).symm
      rw [hj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hmul
    simp only [Complex.re_sum, Complex.ofReal_re] at hre
    linarith
  apply ext
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)

@[instance_reducible]
private def innerProductSpaceCore : InnerProductSpace.Core ℝ (HermitianMat d ℂ) where
  inner A B := (A.mat * B.mat).trace.re
  conj_inner_symm A B := by
    simp only [starRingEnd_apply, star_trivial]
    exact congrArg Complex.re (Matrix.trace_mul_comm B.mat A.mat)
  re_inner_nonneg A := inner_re_mul_nonneg A
  definite A h := inner_re_mul_self_eq_zero h
  add_left A B C := by
    change ((A.mat + B.mat) * C.mat).trace.re = (A.mat * C.mat).trace.re + (B.mat * C.mat).trace.re
    rw [add_mul, Matrix.trace_add, Complex.add_re]
  smul_left A B r := by
    change (((r : ℂ) • A.mat) * B.mat).trace.re = r * (A.mat * B.mat).trace.re
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

instance : NormedAddCommGroup (HermitianMat d ℂ) :=
  innerProductSpaceCore.toNormedAddCommGroup

instance : InnerProductSpace ℝ (HermitianMat d ℂ) :=
  InnerProductSpace.ofCore innerProductSpaceCore.toCore

theorem inner_eq_re_trace (A B : HermitianMat d ℂ) :
    ⟪A, B⟫ = (A.mat * B.mat).trace.re := rfl

theorem inner_eq_trace_rc (A B : HermitianMat d ℂ) :
    (⟪A, B⟫ : ℂ) = (A.mat * B.mat).trace := by
  have him : (A.mat * B.mat).trace.im = 0 := by
    have hstar : star (A.mat * B.mat).trace = (A.mat * B.mat).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, A.H.eq, B.H.eq,
        Matrix.trace_mul_comm]
    have h := congrArg Complex.im hstar
    simp at h
    linarith
  exact Complex.ext rfl (by simpa using him.symm)

theorem inner_comm (A B : HermitianMat d ℂ) : ⟪A, B⟫ = ⟪B, A⟫ := by
  exact congrArg Complex.re (Matrix.trace_mul_comm A.mat B.mat)

theorem inner_add_left (A B C : HermitianMat d ℂ) : ⟪A + B, C⟫ = ⟪A, C⟫ + ⟪B, C⟫ := by
  simp only [inner_eq_re_trace, mat_add, add_mul, Matrix.trace_add, Complex.add_re]

theorem inner_add_right (A B C : HermitianMat d ℂ) : ⟪A, B + C⟫ = ⟪A, B⟫ + ⟪A, C⟫ := by
  simp only [inner_eq_re_trace, mat_add, mul_add, Matrix.trace_add, Complex.add_re]

theorem inner_sub_left (A B C : HermitianMat d ℂ) : ⟪A, B - C⟫ = ⟪A, B⟫ - ⟪A, C⟫ := by
  simp only [inner_eq_re_trace, mat_sub, mul_sub, Matrix.trace_sub, Complex.sub_re]

theorem inner_sub_right (A B C : HermitianMat d ℂ) : ⟪A - B, C⟫ = ⟪A, C⟫ - ⟪B, C⟫ := by
  simp only [inner_eq_re_trace, mat_sub, sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem inner_smul_left (A B : HermitianMat d ℂ) (r : ℝ) : ⟪r • A, B⟫ = r * ⟪A, B⟫ := by
  simp only [inner_eq_re_trace, mat_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem inner_smul_right (A B : HermitianMat d ℂ) (r : ℝ) : ⟪A, r • B⟫ = r * ⟪A, B⟫ := by
  simp only [inner_eq_re_trace, mat_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul]

theorem inner_neg_left (A B : HermitianMat d ℂ) : ⟪-A, B⟫ = -⟪A, B⟫ := by
  simp only [inner_eq_re_trace, mat_neg, neg_mul, Matrix.trace_neg, Complex.neg_re]

theorem inner_neg_right (A B : HermitianMat d ℂ) : ⟪A, -B⟫ = -⟪A, B⟫ := by
  simp only [inner_eq_re_trace, mat_neg, mul_neg, Matrix.trace_neg, Complex.neg_re]

@[simp]
theorem inner_zero_left (B : HermitianMat d ℂ) : ⟪0, B⟫ = 0 := by
  simp [inner_eq_re_trace]

@[simp]
theorem inner_zero_right (A : HermitianMat d ℂ) : ⟪A, 0⟫ = 0 := by
  simp [inner_eq_re_trace]

@[simp]
theorem inner_one [DecidableEq d] (A : HermitianMat d ℂ) : ⟪A, 1⟫ = A.trace := by
  simp [inner_eq_re_trace, trace]

@[simp]
theorem one_inner [DecidableEq d] (A : HermitianMat d ℂ) : ⟪1, A⟫ = A.trace := by
  simp [inner_eq_re_trace, trace]

def innerₗ (C : HermitianMat d ℂ) : HermitianMat d ℂ →ₗ[ℝ] ℝ where
  toFun A := ⟪C, A⟫
  map_add' A B := inner_add_right C A B
  map_smul' r A := by simp [inner_smul_right]

theorem inner_ge_zero {A B : HermitianMat d ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ ⟪A, B⟫ := by
  classical
  have hpsA := zero_le_iff.mp hA
  have hpsB := zero_le_iff.mp hB
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  let S : Matrix d d ℂ := UA * Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)) * UAᴴ
  have hSherm : Sᴴ = S := by
    have hd : (Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)))ᴴ =
        Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ)) := by
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      split_ifs <;> simp_all
    simp only [S, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd,
      Matrix.mul_assoc]
  have hSsq : S * S = A.mat := by
    have hspec : A.mat = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
      simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using A.H.spectral_theorem
    rw [hspec]
    simp only [S, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc UAᴴ UA, Matrix.unitary_conjTranspose_mul, Matrix.one_mul,
      ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
    have hdiag : Matrix.diagonal (fun i => (Real.sqrt (ev i) : ℂ) * (Real.sqrt (ev i) : ℂ)) =
        Matrix.diagonal (fun i => (ev i : ℂ)) := by
      congr 1; funext i
      exact_mod_cast Real.mul_self_sqrt (hpsA.eigenvalues_nonneg i)
    rw [hdiag]
  have htr : (A.mat * B.mat).trace = (S * B.mat * Sᴴ).trace := by
    calc (A.mat * B.mat).trace
      _ = (S * S * B.mat).trace := by rw [hSsq]
      _ = (S * (S * B.mat)).trace := by rw [Matrix.mul_assoc]
      _ = (S * B.mat * S).trace := Matrix.trace_mul_comm S (S * B.mat)
      _ = (S * B.mat * Sᴴ).trace := by rw [hSherm]
  rw [inner_eq_re_trace, htr]
  have hpsd : (S * B.mat * Sᴴ).PosSemidef := hpsB.mul_mul_conjTranspose_same S
  exact trace_nonneg (A := ⟨_, hpsd.isHermitian⟩) (zero_le_iff.mpr hpsd)

theorem inner_mono {E A B : HermitianMat d ℂ} (hE : 0 ≤ E) (hAB : A ≤ B) :
    ⟪E, A⟫ ≤ ⟪E, B⟫ := by
  have h : 0 ≤ ⟪E, B - A⟫ := inner_ge_zero hE (sub_nonneg.mpr hAB)
  rw [inner_sub_left] at h
  linarith

theorem inner_mono' {A E F : HermitianMat d ℂ} (hA : 0 ≤ A) (hEF : E ≤ F) :
    ⟪E, A⟫ ≤ ⟪F, A⟫ := by
  rw [inner_comm E A, inner_comm F A]
  exact inner_mono hA hEF

theorem le_trace_smul_one [DecidableEq d] {A : HermitianMat d ℂ} (hA : 0 ≤ A) : A ≤ A.trace • 1 := by
  rw [le_iff]
  have hps := zero_le_iff.mp hA
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  have hev : ∀ i, ev i ≤ A.trace := fun i => by
    rw [← sum_eigenvalues_eq_trace]
    exact Finset.single_le_sum (fun j _ => hps.eigenvalues_nonneg j) (Finset.mem_univ i)
  have hdiag : (Matrix.diagonal (fun i => ((A.trace - ev i : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact Complex.zero_le_real.mpr (sub_nonneg.mpr (hev i))
  have hU := hdiag.mul_mul_conjTranspose_same UA
  have heq : UA * Matrix.diagonal (fun i => ((A.trace - ev i : ℝ) : ℂ)) * UAᴴ =
      (A.trace • (1 : HermitianMat d ℂ)).mat - A.mat := by
    have hdiag_sub : Matrix.diagonal (fun i => ((A.trace - ev i : ℝ) : ℂ)) =
        (A.trace : ℂ) • (1 : Matrix d d ℂ) - Matrix.diagonal (fun i => (ev i : ℂ)) := by
      ext i j
      simp [Matrix.diagonal, Matrix.one_apply]
      split_ifs <;> simp
    have hspec : A.mat = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
      simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Function.comp_def] using A.H.spectral_theorem
    rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.unitary_mul_conjTranspose, hspec]
    rfl
  rwa [heq] at hU

theorem norm_eq_sum_eigenvalues_sq [DecidableEq d] (A : HermitianMat d ℂ) :
    ‖A‖ ^ 2 = ∑ i, A.H.eigenvalues i ^ 2 := by
  have h1 : ‖A‖ ^ 2 = ⟪A, A⟫ := (real_inner_self_eq_norm_sq A).symm
  rw [h1, inner_eq_re_trace]
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  have hspec : A.mat = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
    simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using A.H.spectral_theorem
  have hmul : A.mat * A.mat = UA * Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) * UAᴴ := by
    rw [hspec]
    have h1' : (UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ) *
        (UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ) =
        UA * (Matrix.diagonal (fun i => (ev i : ℂ)) *
          ((UAᴴ * UA) * Matrix.diagonal (fun i => (ev i : ℂ)))) * UAᴴ := by
      simp only [Matrix.mul_assoc]
    have hd : Matrix.diagonal (fun i => (ev i : ℂ) * (ev i : ℂ)) =
        Matrix.diagonal (fun i => ((ev i ^ 2 : ℝ) : ℂ)) := by
      congr 1; funext i; simp [sq]
    rw [h1', Matrix.unitary_conjTranspose_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal, hd]
  rw [hmul, Matrix.trace_mul_cycle, Matrix.unitary_conjTranspose_mul, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  rfl

end TraceAndInner

section DiagonalConjKron

variable {d e a b : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

def diagonal (𝕜 : Type*) [RCLike 𝕜] {n : Type*} [DecidableEq n] (f : n → ℝ) :
    HermitianMat n 𝕜 :=
  ⟨Matrix.diagonal (fun i => (f i : 𝕜)), by
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all⟩

@[simp]
theorem diagonal_mat (f : d → ℝ) :
    (diagonal ℂ f).mat = Matrix.diagonal (fun i => (f i : ℂ)) := by
  ext i j
  simp [diagonal, Matrix.diagonal_apply]

@[simp]
theorem diagonal_zero {n : Type*} [Fintype n] [DecidableEq n] :
    diagonal ℂ (0 : n → ℝ) = 0 := by
  apply ext
  rw [diagonal_mat, mat_zero]
  ext i j
  simp [Matrix.diagonal_apply]

@[simp]
theorem diagonal_one : diagonal ℂ (1 : d → ℝ) = 1 := by
  apply ext
  rw [diagonal_mat, mat_one]
  ext i j
  simp [Matrix.diagonal_apply, Matrix.one_apply]

theorem diagonal_add_apply (f g : d → ℝ) :
    diagonal ℂ (f + g) = diagonal ℂ f + diagonal ℂ g := by
  apply ext
  rw [diagonal_mat, mat_add, diagonal_mat, diagonal_mat]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, Pi.add_apply, Complex.ofReal_add]
  split_ifs <;> simp

theorem diagonal_sub (f g : d → ℝ) :
    diagonal ℂ (f - g) = diagonal ℂ f - diagonal ℂ g := by
  apply ext
  rw [diagonal_mat, mat_sub, diagonal_mat, diagonal_mat]
  ext i j
  simp only [Matrix.sub_apply, Matrix.diagonal_apply, Pi.sub_apply, Complex.ofReal_sub]
  split_ifs <;> simp

theorem diagonal_mul (r : ℝ) (f : d → ℝ) :
    r • diagonal ℂ f = diagonal ℂ (fun i => r * f i) := by
  apply ext
  rw [mat_smul, diagonal_mat, diagonal_mat]
  ext i j
  simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul]
  split_ifs <;> simp

theorem trace_diagonal (f : d → ℝ) : (diagonal ℂ f).trace = ∑ i, f i := by
  simp [trace, diagonal_mat, Matrix.trace_diagonal]

def conj (C : Matrix e d ℂ) : HermitianMat d ℂ →ₗ[ℝ] HermitianMat e ℂ where
  toFun A := ⟨C * A.mat * Cᴴ, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, A.H.eq, Matrix.mul_assoc]⟩
  map_add' A B := by
    apply ext
    change C * (A.mat + B.mat) * Cᴴ = C * A.mat * Cᴴ + C * B.mat * Cᴴ
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' r A := by
    apply ext
    change C * ((r : ℂ) • A.mat) * Cᴴ = (r : ℂ) • (C * A.mat * Cᴴ)
    rw [Matrix.mul_smul, Matrix.smul_mul]

def conjLinear (𝕜 : Type*) [Semiring 𝕜] [Module 𝕜 (HermitianMat d ℂ)] [Module 𝕜 (HermitianMat e ℂ)]
    (C : Matrix e d ℂ) : HermitianMat d ℂ →ₗ[ℝ] HermitianMat e ℂ :=
  conj C

@[simp]
theorem conjLinear_apply (C : Matrix e d ℂ) (A : HermitianMat d ℂ) :
    conjLinear ℝ C A = A.conj C := rfl

@[simp]
theorem conj_apply_mat (C : Matrix e d ℂ) (A : HermitianMat d ℂ) :
    (A.conj C).mat = C * A.mat * Cᴴ := rfl

theorem conj_conj {f : Type*} [Fintype f] [DecidableEq f]
    (A : HermitianMat d ℂ) (C : Matrix e d ℂ) (D : Matrix f e ℂ) :
    (A.conj C).conj D = A.conj (D * C) := by
  apply ext
  simp [Matrix.mul_assoc, Matrix.conjTranspose_mul]

theorem conj_one (A : HermitianMat d ℂ) : A.conj 1 = A := by
  apply ext
  simp

theorem conj_one_unitary (U : Matrix.unitaryGroup d ℂ) :
    (1 : HermitianMat d ℂ).conj U.val = 1 := by
  apply ext
  simp [Matrix.unitary_mul_conjTranspose]

theorem conj_nonneg (C : Matrix e d ℂ) {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    0 ≤ A.conj C :=
  zero_le_iff.mpr ((zero_le_iff.mp hA).mul_mul_conjTranspose_same C)

theorem conj_posDef {A : HermitianMat d ℂ} (hA : A.mat.PosDef) {C : Matrix d d ℂ}
    (hC : IsUnit C) : (A.conj C).mat.PosDef := by
  have hdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨(A.conj C).H, fun x hx => ?_⟩
  have hne : Cᴴ.mulVec x ≠ 0 := by
    intro hz
    apply hx
    have hdet' : Cᴴ.det ≠ 0 := by
      rw [Matrix.det_conjTranspose]
      exact star_ne_zero.mpr hdet
    have hinj := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
      (isUnit_iff_ne_zero.mpr hdet'))
    exact hinj (hz.trans (Matrix.mulVec_zero _).symm)
  have hq : star x ⬝ᵥ (C * A.mat * Cᴴ).mulVec x =
      star (Cᴴ.mulVec x) ⬝ᵥ A.mat.mulVec (Cᴴ.mulVec x) := by
    calc star x ⬝ᵥ (C * A.mat * Cᴴ).mulVec x
      _ = star x ⬝ᵥ (C * (A.mat * Cᴴ)).mulVec x := by rw [Matrix.mul_assoc]
      _ = star x ⬝ᵥ C.mulVec (A.mat.mulVec (Cᴴ.mulVec x)) := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      _ = (star x ᵥ* C) ⬝ᵥ A.mat.mulVec (Cᴴ.mulVec x) := Matrix.dotProduct_mulVec _ _ _
      _ = star (Cᴴ.mulVec x) ⬝ᵥ A.mat.mulVec (Cᴴ.mulVec x) := by
          rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
  rw [conj_apply_mat, hq]
  exact hA.2 hne

theorem continuous_of_continuous_mat {X : Type*} [TopologicalSpace X]
    {f : X → HermitianMat d ℂ} (hf : Continuous (fun x => (f x).mat)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ x : X,
      ‖f x - f x₀‖ = Real.sqrt (∑ i : d, ∑ j : d, ‖(f x).mat i j - (f x₀).mat i j‖ ^ 2) := fun x => by
    have hsq : ‖f x - f x₀‖ ^ 2 = ∑ i : d, ∑ j : d, ‖(f x).mat i j - (f x₀).mat i j‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_eq_re_trace]
      have hmul : ((f x - f x₀).mat * (f x - f x₀).mat).trace =
          ∑ i : d, ∑ j : d, ((‖(f x).mat i j - (f x₀).mat i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mat_sub, Matrix.sub_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hji : (f x).mat j i - (f x₀).mat j i = star ((f x).mat i j - (f x₀).mat i j) := by
          have h1 : (f x).mat j i = star ((f x).mat i j) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun₂ (f x).H.eq j i).symm
          have h2 : (f x₀).mat j i = star ((f x₀).mat i j) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun₂ (f x₀).H.eq j i).symm
          rw [h1, h2, star_sub]
        rw [hji, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hmul
      simpa only [Complex.re_sum, Complex.ofReal_re] using hre
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  simp_rw [hnorm_eq]
  have htend_d : ∀ (s : Finset d) (g : d → X → ℝ),
      (∀ i ∈ s, Filter.Tendsto (g i) (nhds x₀) (nhds 0)) →
      Filter.Tendsto (fun x => ∑ i ∈ s, g i x) (nhds x₀) (nhds 0) := by
    intro s g hg
    classical
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have := (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
      simpa using this
  have hsq_tend : Filter.Tendsto
      (fun x => ∑ i : d, ∑ j : d, ‖(f x).mat i j - (f x₀).mat i j‖ ^ 2) (nhds x₀) (nhds 0) := by
    refine htend_d Finset.univ _ fun i _ => htend_d Finset.univ _ fun j _ => ?_
    have hent : Continuous (fun x => (f x).mat i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hf)
    have ht : Filter.Tendsto (fun x => ‖(f x).mat i j - (f x₀).mat i j‖) (nhds x₀) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hent.continuousAt
    simpa using ht.pow 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Function.comp_def] using hsqrt

theorem continuous_conj (A : HermitianMat d ℂ) :
    Continuous (fun C : Matrix e d ℂ => A.conj C) := by
  have hsum_d : ∀ (s : Finset d) (f : d → Matrix e d ℂ → ℂ),
      (∀ x ∈ s, Continuous (f x)) → Continuous (fun C => ∑ x ∈ s, f x C) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hcoord : ∀ (r : e) (c : d), Continuous (fun C : Matrix e d ℂ => C r c) := fun r c =>
    (continuous_apply c).comp (continuous_apply r)
  have hentry_cont : ∀ i j : e, Continuous (fun C : Matrix e d ℂ => (A.conj C).mat i j) := by
    intro i j
    simp only [conj_apply_mat, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine hsum_d Finset.univ _ fun k _ => ?_
    refine Continuous.mul ?_ (continuous_star.comp (hcoord j k))
    refine hsum_d Finset.univ _ fun l _ => ?_
    exact (hcoord i l).mul continuous_const
  rw [continuous_iff_continuousAt]
  intro C₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have htend_e : ∀ (s : Finset e) (f : e → Matrix e d ℂ → ℝ),
      (∀ x ∈ s, Filter.Tendsto (f x) (nhds C₀) (nhds 0)) →
      Filter.Tendsto (fun C => ∑ x ∈ s, f x C) (nhds C₀) (nhds 0) := by
    intro s f hf
    classical
    induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      simpa using (hf a (Finset.mem_insert_self a s)).add
        (ih fun x hx => hf x (Finset.mem_insert_of_mem hx))
  have hsq_tend : Filter.Tendsto (fun C : Matrix e d ℂ => ‖A.conj C - A.conj C₀‖ ^ 2)
      (nhds C₀) (nhds 0) := by
    have hn : ∀ C : Matrix e d ℂ, ‖A.conj C - A.conj C₀‖ ^ 2 =
        ∑ i : e, ∑ j : e, ‖(A.conj C).mat i j - (A.conj C₀).mat i j‖ ^ 2 := fun C => by
      rw [← real_inner_self_eq_norm_sq, inner_eq_re_trace]
      have hmul : ((A.conj C - A.conj C₀).mat * (A.conj C - A.conj C₀).mat).trace =
          ∑ i, ∑ j, ((‖(A.conj C - A.conj C₀).mat i j‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hj : (A.conj C - A.conj C₀).mat j i = star ((A.conj C - A.conj C₀).mat i j) := by
          rw [← Matrix.conjTranspose_apply, (A.conj C - A.conj C₀).H.eq]
        rw [hj, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hmul
      simpa only [Complex.re_sum, Complex.ofReal_re, mat_sub, Matrix.sub_apply] using hre
    simp_rw [hn]
    refine htend_e Finset.univ _ fun i _ => htend_e Finset.univ _ fun j _ => ?_
    have hc : Filter.Tendsto (fun C : Matrix e d ℂ => ‖(A.conj C).mat i j - (A.conj C₀).mat i j‖)
        (nhds C₀) (nhds 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp (hentry_cont i j).continuousAt
    simpa using hc.pow 2
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using hsqrt

theorem eq_conj_diagonal (A : HermitianMat d ℂ) :
    A = (diagonal ℂ A.H.eigenvalues).conj A.H.eigenvectorUnitary.val := by
  apply ext
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
    diagonal_mat, conj_apply_mat] using A.H.spectral_theorem

theorem inner_eq_doubly_stochastic_sum (A B : HermitianMat d ℂ) :
    ⟪A, B⟫ = ∑ i, ∑ j, A.H.eigenvalues i * B.H.eigenvalues j *
      ‖(A.H.eigenvectorUnitary.valᴴ * B.H.eigenvectorUnitary.val) i j‖ ^ 2 := by
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  let evA := A.H.eigenvalues
  let evB := B.H.eigenvalues
  let W := UAᴴ * UB
  have hA : A.mat = UA * (diagonal ℂ evA).mat * UAᴴ :=
    congrArg mat A.eq_conj_diagonal
  have hB : B.mat = UB * (diagonal ℂ evB).mat * UBᴴ :=
    congrArg mat B.eq_conj_diagonal
  have htr : (A.mat * B.mat).trace =
      ((diagonal ℂ evA).mat * ((diagonal ℂ evB).conj W).mat).trace := by
    rw [hA, hB]
    simp only [conj_apply_mat, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm UA]
    simp only [Matrix.mul_assoc, W, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  rw [inner_eq_re_trace, htr]
  have hsum : ((diagonal ℂ evA).mat * ((diagonal ℂ evB).conj W).mat).trace =
      ∑ i, ∑ j, ((evA i * evB j * ‖W i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [conj_apply_mat, diagonal_mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.diagonal_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (∑ k : d, (if i = k then (evA i : ℂ) else 0) *
        ∑ l : d, (∑ m : d, W k m * if m = l then (evB m : ℂ) else 0) * star (W i l)) =
        (evA i : ℂ) * ∑ j : d, W i j * (evB j : ℂ) * star (W i j) := by
      simp [ite_mul, mul_ite]
    rw [hi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc : W i j * star (W i j) = ((‖W i j‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, Complex.ofReal_mul, ← hc]
    ring
  have hre := congrArg Complex.re hsum
  simpa only [Complex.re_sum, Complex.ofReal_re] using hre

def kronecker (A : HermitianMat a ℂ) (B : HermitianMat b ℂ) : HermitianMat (a × b) ℂ :=
  ⟨A.mat ⊗ₖ B.mat, by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, A.H.eq, B.H.eq]⟩

scoped[Kronecker] infixl:70 " ⊗ₖ " => HermitianMat.kronecker

@[simp]
theorem kronecker_mat (A : HermitianMat a ℂ) (B : HermitianMat b ℂ) :
    (A ⊗ₖ B).mat = A.mat ⊗ₖ B.mat := rfl

theorem kronecker_nonneg {A : HermitianMat a ℂ} {B : HermitianMat b ℂ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) : 0 ≤ A ⊗ₖ B :=
  zero_le_iff.mpr ((zero_le_iff.mp hA).PosSemidef_kronecker (zero_le_iff.mp hB))

theorem kronecker_one_one :
    (1 : HermitianMat a ℂ) ⊗ₖ (1 : HermitianMat b ℂ) = 1 := by
  apply ext
  simp [Matrix.one_kronecker_one]

theorem add_kronecker (A₁ A₂ : HermitianMat a ℂ) (B : HermitianMat b ℂ) :
    (A₁ + A₂) ⊗ₖ B = A₁ ⊗ₖ B + A₂ ⊗ₖ B := by
  apply ext
  exact Matrix.add_kronecker A₁.mat A₂.mat B.mat

theorem kronecker_add (A : HermitianMat a ℂ) (B₁ B₂ : HermitianMat b ℂ) :
    A ⊗ₖ (B₁ + B₂) = A ⊗ₖ B₁ + A ⊗ₖ B₂ := by
  apply ext
  exact Matrix.kronecker_add A.mat B₁.mat B₂.mat

theorem PosDef_kronecker (A : HermitianMat a ℂ) (B : HermitianMat b ℂ)
    (hA : A.mat.PosDef) (hB : B.mat.PosDef) : (A ⊗ₖ B).mat.PosDef := by
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  let evA := A.H.eigenvalues
  let evB := B.H.eigenvalues
  have hUA : A.mat = UA * Matrix.diagonal (fun i => (evA i : ℂ)) * UAᴴ := by
    simpa [UA, evA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using A.H.spectral_theorem
  have hUB : B.mat = UB * Matrix.diagonal (fun j => (evB j : ℂ)) * UBᴴ := by
    simpa [UB, evB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using B.H.spectral_theorem
  let D : HermitianMat (a × b) ℂ := diagonal ℂ (fun p : a × b => evA p.1 * evB p.2)
  have hdiag : D.mat.PosDef := by
    rw [diagonal_mat, Matrix.posDef_diagonal_iff]
    intro p
    exact Complex.zero_lt_real.mpr (mul_pos (hA.eigenvalues_pos p.1) (hB.eigenvalues_pos p.2))
  let U : Matrix.unitaryGroup (a × b) ℂ :=
    ⟨UA ⊗ₖ UB, Matrix.kronecker_mem_unitary A.H.eigenvectorUnitary.property
      B.H.eigenvectorUnitary.property⟩
  have hmat : (A ⊗ₖ B).mat = (D.conj U.val).mat := by
    simp only [kronecker_mat, conj_apply_mat, D, diagonal_mat, U, Matrix.conjTranspose_kronecker]
    rw [hUA, hUB, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [Matrix.kronecker_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  rw [hmat]
  exact conj_posDef hdiag (Unitary.isUnit_coe (U := U))

def traceLeft (A : HermitianMat (a × b) ℂ) : HermitianMat b ℂ :=
  ⟨A.mat.traceLeft, A.H.traceLeft⟩

def traceRight (A : HermitianMat (a × b) ℂ) : HermitianMat a ℂ :=
  ⟨A.mat.traceRight, A.H.traceRight⟩

@[simp]
theorem traceLeft_mat (A : HermitianMat (a × b) ℂ) : A.traceLeft.mat = A.mat.traceLeft := rfl

@[simp]
theorem traceRight_mat (A : HermitianMat (a × b) ℂ) : A.traceRight.mat = A.mat.traceRight := rfl

theorem traceLeft_nonneg {A : HermitianMat (a × b) ℂ} (hA : 0 ≤ A) : 0 ≤ A.traceLeft :=
  zero_le_iff.mpr (zero_le_iff.mp hA).traceLeft

theorem traceRight_nonneg {A : HermitianMat (a × b) ℂ} (hA : 0 ≤ A) : 0 ≤ A.traceRight :=
  zero_le_iff.mpr (zero_le_iff.mp hA).traceRight

end DiagonalConjKron

section CFCAndKernel

variable {d e a b : Type*} [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]
  [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

def cfc (A : HermitianMat d ℂ) (f : ℝ → ℝ) : HermitianMat d ℂ :=
  (diagonal ℂ (fun i => f (A.H.eigenvalues i))).conj A.H.eigenvectorUnitary.val

theorem cfc_mat_eq (A : HermitianMat d ℂ) (f : ℝ → ℝ) :
    (A.cfc f).mat = A.H.eigenvectorUnitary.val *
      Matrix.diagonal (fun i => (f (A.H.eigenvalues i) : ℂ)) *
      A.H.eigenvectorUnitary.valᴴ := by
  simp only [cfc, conj_apply_mat, diagonal_mat]

@[simp]
theorem cfc_id (A : HermitianMat d ℂ) : A.cfc id = A := by
  apply ext
  rw [cfc_mat_eq]
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
    A.H.spectral_theorem.symm

theorem mat_cfc_mul_apply (A : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    (A.cfc (fun x => f x * g x)).mat = (A.cfc f).mat * (A.cfc g).mat := by
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  rw [cfc_mat_eq, cfc_mat_eq, cfc_mat_eq]
  change UA * Matrix.diagonal (fun i => ((f (ev i) * g (ev i) : ℝ) : ℂ)) * UAᴴ =
    (UA * Matrix.diagonal (fun i => (f (ev i) : ℂ)) * UAᴴ) *
    (UA * Matrix.diagonal (fun i => (g (ev i) : ℂ)) * UAᴴ)
  symm
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc UAᴴ UA, Matrix.unitary_conjTranspose_mul, Matrix.one_mul,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal]
  have hd : Matrix.diagonal (fun i => (f (ev i) : ℂ) * (g (ev i) : ℂ)) =
      Matrix.diagonal (fun i => ((f (ev i) * g (ev i) : ℝ) : ℂ)) := by
    congr 1; funext i; simp
  rw [hd]

theorem trace_cfc_eq (A : HermitianMat d ℂ) (f : ℝ → ℝ) :
    (A.cfc f).trace = ∑ i, f (A.H.eigenvalues i) := by
  simp only [trace, cfc_mat_eq]
  rw [Matrix.trace_mul_cycle, Matrix.unitary_conjTranspose_mul, Matrix.one_mul,
    Matrix.trace_diagonal]
  simp

theorem trace_mul_cfc (A : HermitianMat d ℂ) (f : ℝ → ℝ) :
    (A.mat * (A.cfc f).mat).trace.re = ∑ i, A.H.eigenvalues i * f (A.H.eigenvalues i) := by
  have h1 : A.mat = (A.cfc id).mat := by rw [cfc_id]
  have hmul : A.mat * (A.cfc f).mat = (A.cfc (fun x => x * f x)).mat := by
    rw [h1, ← mat_cfc_mul_apply]
    rfl
  rw [hmul]
  exact trace_cfc_eq A (fun x => x * f x)

theorem cfc_nonneg_of_nonneg (A : HermitianMat d ℂ) (f : ℝ → ℝ)
    (hf : ∀ i, 0 ≤ f (A.H.eigenvalues i)) : 0 ≤ A.cfc f := by
  apply conj_nonneg
  rw [zero_le_iff, diagonal_mat, Matrix.posSemidef_diagonal_iff]
  intro i
  exact Complex.zero_le_real.mpr (hf i)

theorem cfc_congr_of_nonneg (A : HermitianMat d ℂ) (f g : ℝ → ℝ)
    (hA : 0 ≤ A) (hfg : ∀ x, 0 ≤ x → f x = g x) : A.cfc f = A.cfc g := by
  apply ext
  simp only [cfc_mat_eq]
  congr 2
  congr 1
  funext i
  exact congrArg Complex.ofReal (hfg _ ((zero_le_iff.mp hA).eigenvalues_nonneg i))

theorem cfc_congr_of_posDef (A : HermitianMat d ℂ) {f g : ℝ → ℝ}
    (hA : A.mat.PosDef) (hfg : ∀ x, 0 < x → f x = g x) : A.cfc f = A.cfc g := by
  apply ext
  simp only [cfc_mat_eq]
  congr 2
  congr 1
  funext i
  exact congrArg Complex.ofReal (hfg _ (hA.eigenvalues_pos i))

theorem cfc_eq_of_eigenvector_basis (A : HermitianMat d ℂ) (f : ℝ → ℝ)
    (U : Matrix.unitaryGroup d ℂ) (lam : d → ℝ)
    (hA : A.mat = U.val * Matrix.diagonal (fun i => (lam i : ℂ)) * U.valᴴ) :
    (A.cfc f).mat = U.val * Matrix.diagonal (fun i => (f (lam i) : ℂ)) * U.valᴴ := by
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  let V := UAᴴ * U.val
  have hUA_mul : UA * UAᴴ = 1 := Matrix.unitary_mul_conjTranspose A.H.eigenvectorUnitary
  have hUA_mul' : UAᴴ * UA = 1 := Matrix.unitary_conjTranspose_mul A.H.eigenvectorUnitary
  have hU_mul : U.val * U.valᴴ = 1 := Matrix.unitary_mul_conjTranspose U
  have hU_mul' : U.valᴴ * U.val = 1 := Matrix.unitary_conjTranspose_mul U
  have hV_mul : UA * V = U.val := by
    simp only [V, ← Matrix.mul_assoc, hUA_mul, Matrix.one_mul]
  have h1 : A.mat = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
    simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using A.H.spectral_theorem
  have hcomm : Matrix.diagonal (fun i => (ev i : ℂ)) * V =
      V * Matrix.diagonal (fun i => (lam i : ℂ)) := by
    have h2 : UAᴴ * A.mat * U.val = Matrix.diagonal (fun i => (ev i : ℂ)) * V := by
      rw [h1]
      simp only [Matrix.mul_assoc, V]
      rw [← Matrix.mul_assoc UAᴴ UA, hUA_mul', Matrix.one_mul]
    have h3 : UAᴴ * A.mat * U.val = V * Matrix.diagonal (fun i => (lam i : ℂ)) := by
      rw [hA]
      simp only [Matrix.mul_assoc, V]
      rw [hU_mul', Matrix.mul_one]
    exact h2.symm.trans h3
  have hcomm_f : Matrix.diagonal (fun i => (f (ev i) : ℂ)) * V =
      V * Matrix.diagonal (fun i => (f (lam i) : ℂ)) := by
    ext i j
    have hij := congrFun₂ hcomm i j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij ⊢
    by_cases hVij : V i j = 0
    · simp [hVij]
    · have hij' : (ev i : ℂ) * V i j = (lam j : ℂ) * V i j := by
        simpa [mul_comm (V i j)] using hij
      have heq : (ev i : ℂ) = (lam j : ℂ) := mul_right_cancel₀ hVij hij'
      have heq' : ev i = lam j := by exact_mod_cast heq
      rw [heq', mul_comm]
  calc (A.cfc f).mat
    _ = UA * Matrix.diagonal (fun i => (f (ev i) : ℂ)) * UAᴴ := cfc_mat_eq A f
    _ = UA * Matrix.diagonal (fun i => (f (ev i) : ℂ)) * (V * U.valᴴ) := by
        simp only [V, Matrix.mul_assoc, hU_mul, Matrix.mul_one]
    _ = UA * (Matrix.diagonal (fun i => (f (ev i) : ℂ)) * V) * U.valᴴ := by
        simp only [Matrix.mul_assoc]
    _ = UA * (V * Matrix.diagonal (fun i => (f (lam i) : ℂ))) * U.valᴴ := by
        rw [hcomm_f]
    _ = U.val * Matrix.diagonal (fun i => (f (lam i) : ℂ)) * U.valᴴ := by
        simp only [← Matrix.mul_assoc, hV_mul]

theorem cfc_comp (A : HermitianMat d ℂ) (f g : ℝ → ℝ) :
    (A.cfc g).cfc f = A.cfc (f ∘ g) := by
  apply ext
  rw [cfc_eq_of_eigenvector_basis (A.cfc g) f A.H.eigenvectorUnitary (g ∘ A.H.eigenvalues)
    (cfc_mat_eq A g)]
  exact (cfc_mat_eq A (f ∘ g)).symm

theorem cfc_diagonal (f : d → ℝ) (h : ℝ → ℝ) :
    (diagonal ℂ f).cfc h = diagonal ℂ (h ∘ f) := by
  apply ext
  have h1 : (diagonal ℂ f).mat = (1 : Matrix.unitaryGroup d ℂ).val *
      Matrix.diagonal (fun i => (f i : ℂ)) * (1 : Matrix.unitaryGroup d ℂ).valᴴ := by
    simp [diagonal_mat]
  simpa [diagonal_mat] using cfc_eq_of_eigenvector_basis (diagonal ℂ f) h 1 f h1

theorem cfc_conj_unitary (A : HermitianMat d ℂ) (f : ℝ → ℝ) (U : Matrix.unitaryGroup d ℂ) :
    (A.conj U.val).cfc f = (A.cfc f).conj U.val := by
  apply ext
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  let W : Matrix.unitaryGroup d ℂ := U * A.H.eigenvectorUnitary
  have hW : W.val = U.val * UA := rfl
  have hspec : A.mat = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
    simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using A.H.spectral_theorem
  have hA : (A.conj U.val).mat = W.val *
      Matrix.diagonal (fun i => (ev i : ℂ)) * W.valᴴ := by
    rw [conj_apply_mat, hW, Matrix.conjTranspose_mul, hspec]
    simp only [Matrix.mul_assoc]
  rw [cfc_eq_of_eigenvector_basis (A.conj U.val) f W ev hA]
  rw [conj_apply_mat, cfc_mat_eq, hW, Matrix.conjTranspose_mul]
  simp only [UA, ev, Matrix.mul_assoc]

theorem cfc_conj (A : HermitianMat d ℂ) (f : ℝ → ℝ) (U : Matrix.unitaryGroup d ℂ) :
    (A.conj U.val).cfc f = (A.cfc f).conj U.val :=
  cfc_conj_unitary A f U

def exp (A : HermitianMat d ℂ) : HermitianMat d ℂ := A.cfc Real.exp

theorem exp_pos (A : HermitianMat d ℂ) : A.exp.mat.PosDef := by
  let D : HermitianMat d ℂ := diagonal ℂ (fun i => Real.exp (A.H.eigenvalues i))
  have hdiag : D.mat.PosDef := by
    rw [diagonal_mat, Matrix.posDef_diagonal_iff]
    intro i
    exact Complex.zero_lt_real.mpr (Real.exp_pos _)
  exact conj_posDef hdiag (Unitary.isUnit_coe (U := A.H.eigenvectorUnitary))

theorem exp_nonneg (A : HermitianMat d ℂ) : 0 ≤ A.exp :=
  zero_le_iff.mpr A.exp_pos.posSemidef

def log (A : HermitianMat d ℂ) : HermitianMat d ℂ := A.cfc Real.log

@[simp]
theorem log_one : (1 : HermitianMat d ℂ).log = 0 := by
  rw [← diagonal_one, log, cfc_diagonal]
  apply ext
  rw [diagonal_mat, mat_zero]
  ext i j
  simp [Matrix.diagonal_apply]

def sqrt (A : HermitianMat d ℂ) : HermitianMat d ℂ := A.cfc Real.sqrt

theorem sqrt_nonneg (A : HermitianMat d ℂ) : 0 ≤ A.sqrt :=
  cfc_nonneg_of_nonneg A Real.sqrt fun _ => Real.sqrt_nonneg _

theorem sqrt_sq {A : HermitianMat d ℂ} (hA : 0 ≤ A) : A.sqrt ^ 2 = A := by
  apply ext
  rw [mat_pow, sq, sqrt, ← mat_cfc_mul_apply]
  have h : A.cfc (fun x => Real.sqrt x * Real.sqrt x) = A.cfc id :=
    cfc_congr_of_nonneg A _ _ hA fun x hx => Real.mul_self_sqrt hx
  rw [h, cfc_id]

instance : HPow (HermitianMat d ℂ) ℝ (HermitianMat d ℂ) :=
  ⟨fun A r => A.cfc (fun x => x ^ r)⟩

theorem rpow_def (A : HermitianMat d ℂ) (r : ℝ) : A ^ r = A.cfc (fun x => x ^ r) := rfl

theorem pow_half_mul {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    (A ^ (1 / 2 : ℝ)).mat * (A ^ (1 / 2 : ℝ)).mat = A.mat := by
  rw [rpow_def, ← mat_cfc_mul_apply]
  have h : A.cfc (fun x => x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ)) = A.cfc id := by
    refine cfc_congr_of_nonneg A _ _ hA fun x hx => ?_
    rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hx, id_eq]
  rw [h, cfc_id]

def posPart (A : HermitianMat d ℂ) : HermitianMat d ℂ := A.cfc (fun x => max x 0)

postfix:max "⁺" => HermitianMat.posPart

theorem posPart_eq_cfc_max (A : HermitianMat d ℂ) : A⁺ = A.cfc (fun x => max x 0) := rfl

theorem posPart_nonneg (A : HermitianMat d ℂ) : 0 ≤ A⁺ :=
  cfc_nonneg_of_nonneg A _ fun _ => le_max_right _ _

theorem posPart_le (A : HermitianMat d ℂ) : A ≤ A⁺ := by
  rw [le_iff]
  have hdiff : A⁺ - A = A.cfc (fun x => max x 0 - x) := by
    apply ext
    rw [mat_sub, posPart_eq_cfc_max, cfc_mat_eq, cfc_mat_eq]
    have hA : A.mat = A.H.eigenvectorUnitary.val *
        Matrix.diagonal (fun i => (A.H.eigenvalues i : ℂ)) * A.H.eigenvectorUnitary.valᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
        A.H.spectral_theorem
    conv_lhs => rhs; rw [hA]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]
    split_ifs <;> simp
  rw [← mat_sub, hdiff]
  exact zero_le_iff.mp (cfc_nonneg_of_nonneg A _ fun i => sub_nonneg.mpr (le_max_left _ _))

def projLE (c : ℝ) (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  A.cfc (fun x => if c ≤ x then 1 else 0)

theorem projLE_zero_cfc (A : HermitianMat d ℂ) :
    projLE 0 A = A.cfc (fun x => if 0 ≤ x then 1 else 0) := rfl

theorem projLE_nonneg (c : ℝ) (A : HermitianMat d ℂ) : 0 ≤ projLE c A :=
  cfc_nonneg_of_nonneg A _ fun _ => by split_ifs <;> norm_num

theorem projLE_le_one (c : ℝ) (A : HermitianMat d ℂ) : projLE c A ≤ 1 := by
  rw [le_iff]
  have h1 : (1 : HermitianMat d ℂ) = A.cfc (fun _ => 1) := by
    apply ext
    simp [cfc_mat_eq, Matrix.diagonal_one, Matrix.unitary_mul_conjTranspose]
  have hdiff : (1 : HermitianMat d ℂ) - projLE c A =
      A.cfc (fun x => 1 - if c ≤ x then 1 else 0) := by
    apply ext
    conv_lhs => rw [mat_sub, h1, projLE]
    simp only [cfc_mat_eq, ← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    simp only [Matrix.sub_apply, Matrix.diagonal_apply, Complex.ofReal_sub]
    split_ifs <;> simp
  rw [← mat_sub, hdiff]
  exact zero_le_iff.mp (cfc_nonneg_of_nonneg A _ fun _ => by split_ifs <;> norm_num)

theorem projLE_sq (c : ℝ) (A : HermitianMat d ℂ) : (projLE c A) ^ 2 = projLE c A := by
  apply ext
  rw [mat_pow, sq, projLE, ← mat_cfc_mul_apply]
  congr 1
  apply ext
  simp only [cfc_mat_eq]
  congr 2
  congr 1
  funext i
  split_ifs <;> simp

def toLin (A : HermitianMat d ℂ) : EuclideanSpace ℂ d →ₗ[ℂ] EuclideanSpace ℂ d :=
  (EuclideanSpace.equiv d ℂ).symm.toLinearMap.comp
    ((Matrix.toLin' A.mat).comp (EuclideanSpace.equiv d ℂ).toLinearMap)

def ker (A : HermitianMat d ℂ) : Submodule ℂ (EuclideanSpace ℂ d) :=
  LinearMap.ker A.toLin

def support (A : HermitianMat d ℂ) : Submodule ℂ (EuclideanSpace ℂ d) :=
  LinearMap.range A.toLin

theorem mem_ker_iff_mulVec_zero (A : HermitianMat d ℂ) (v : EuclideanSpace ℂ d) :
    v ∈ A.ker ↔ A.mat.mulVec v.ofLp = 0 := by
  change (WithLp.toLp 2 (A.mat.mulVec v.ofLp) : EuclideanSpace ℂ d) = 0 ↔ _
  constructor
  · intro h; exact congrArg WithLp.ofLp h
  · intro h; exact WithLp.ofLp_injective 2 (by simpa using h)

theorem mulVec_eq_zero_iff_inner_eigenvector_zero (A : HermitianMat d ℂ)
    (v : EuclideanSpace ℂ d) :
    A.mat.mulVec v.ofLp = 0 ↔
      ∀ i, A.H.eigenvalues i ≠ 0 → inner ℂ (A.H.eigenvectorBasis i) v = 0 := by
  have hinner : ∀ i, inner ℂ (A.H.eigenvectorBasis i) (WithLp.toLp 2 (A.mat.mulVec v.ofLp)) =
      (A.H.eigenvalues i : ℂ) * inner ℂ (A.H.eigenvectorBasis i) v := fun i => by
    rw [Matrix.euclidean_inner_eq, Matrix.euclidean_inner_eq]
    have h2 : star (A.H.eigenvectorBasis i).ofLp ⬝ᵥ A.mat.mulVec v.ofLp =
        star (A.mat.mulVec (A.H.eigenvectorBasis i).ofLp) ⬝ᵥ v.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, A.H.eq]
    rw [h2, A.H.mulVec_eigenvectorBasis]
    simp [dotProduct, Finset.mul_sum, mul_assoc]
  constructor
  · intro hv i hi
    have h := hinner i
    rw [hv] at h
    simp only [WithLp.toLp_zero, _root_.inner_zero_right] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Complex.ofReal_ne_zero.mpr hi)
  · intro h
    have hw : (WithLp.toLp 2 (A.mat.mulVec v.ofLp) : EuclideanSpace ℂ d) = 0 := by
      rw [← A.H.eigenvectorBasis.sum_repr (WithLp.toLp 2 (A.mat.mulVec v.ofLp))]
      apply Finset.sum_eq_zero
      intro i _
      rw [OrthonormalBasis.repr_apply_apply, hinner]
      by_cases hi : A.H.eigenvalues i = 0
      · simp [hi]
      · simp [h i hi]
    exact congrArg WithLp.ofLp hw

def supportProj (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  A.cfc (fun x => if x = 0 then 0 else 1)

theorem supportProj_eq_cfc (A : HermitianMat d ℂ) :
    A.supportProj = A.cfc (fun x => if x = 0 then 0 else 1) := rfl

theorem inner_supportProj_self (A : HermitianMat d ℂ) : ⟪A, A.supportProj⟫ = A.trace := by
  rw [inner_eq_re_trace, supportProj_eq_cfc, trace_mul_cfc, ← sum_eigenvalues_eq_trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs with h <;> simp [h]

theorem supportProjection_ker (A : HermitianMat d ℂ) : A.supportProj.ker = A.ker := by
  ext v
  rw [mem_ker_iff_mulVec_zero, mem_ker_iff_mulVec_zero,
    mulVec_eq_zero_iff_inner_eigenvector_zero A v]
  have hspec : ∀ i, A.supportProj.mat.mulVec (A.H.eigenvectorBasis i).ofLp =
      ((if A.H.eigenvalues i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) •
        (A.H.eigenvectorBasis i).ofLp := fun i => by
    have hU : A.H.eigenvectorUnitary.valᴴ.mulVec (A.H.eigenvectorBasis i).ofLp =
        Pi.single i 1 := by
      ext j
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.single_apply]
      have hin : inner ℂ (A.H.eigenvectorBasis j) (A.H.eigenvectorBasis i) =
          ∑ x, star ((A.H.eigenvectorBasis j).ofLp x) * (A.H.eigenvectorBasis i).ofLp x := by
        simpa [dotProduct] using
          Matrix.euclidean_inner_eq (A.H.eigenvectorBasis j) (A.H.eigenvectorBasis i)
      rw [← hin]
      by_cases hij : j = i
      · subst hij
        rw [inner_self_eq_norm_sq_to_K, A.H.eigenvectorBasis.orthonormal.1 j]
        simp
      · rw [A.H.eigenvectorBasis.orthonormal.2 hij, if_neg hij]
    rw [supportProj_eq_cfc, cfc_mat_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU]
    ext k
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply, Pi.single_apply, mul_comm]
  have hinner : ∀ i, inner ℂ (A.H.eigenvectorBasis i)
      (WithLp.toLp 2 (A.supportProj.mat.mulVec v.ofLp)) =
      ((if A.H.eigenvalues i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ) *
        inner ℂ (A.H.eigenvectorBasis i) v := fun i => by
    rw [Matrix.euclidean_inner_eq, Matrix.euclidean_inner_eq]
    have h2 : star (A.H.eigenvectorBasis i).ofLp ⬝ᵥ A.supportProj.mat.mulVec v.ofLp =
        star (A.supportProj.mat.mulVec (A.H.eigenvectorBasis i).ofLp) ⬝ᵥ v.ofLp := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, A.supportProj.H.eq]
    rw [h2, hspec]
    simp only [dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
      Finset.mul_sum, mul_assoc]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp
  constructor
  · intro hv i hi
    have h := hinner i
    rw [hv] at h
    simp only [WithLp.toLp_zero, _root_.inner_zero_right, hi, ↓reduceIte,
      Complex.ofReal_one, one_mul] at h
    exact h.symm
  · intro h
    have hw : (WithLp.toLp 2 (A.supportProj.mat.mulVec v.ofLp) : EuclideanSpace ℂ d) = 0 := by
      rw [← A.H.eigenvectorBasis.sum_repr (WithLp.toLp 2 (A.supportProj.mat.mulVec v.ofLp))]
      apply Finset.sum_eq_zero
      intro i _
      rw [OrthonormalBasis.repr_apply_apply, hinner]
      by_cases hi : A.H.eigenvalues i = 0
      · simp [hi]
      · simp [hi, h i hi]
    exact congrArg WithLp.ofLp hw

theorem ker_orthogonal_eq_support (A : HermitianMat d ℂ) : A.kerᗮ = A.support := by
  have hadj : ∀ x y : EuclideanSpace ℂ d, inner ℂ (A.toLin x) y = inner ℂ x (A.toLin y) := by
    intro x y
    rw [Matrix.euclidean_inner_eq, Matrix.euclidean_inner_eq]
    change star (A.mat.mulVec x.ofLp) ⬝ᵥ y.ofLp = star x.ofLp ⬝ᵥ A.mat.mulVec y.ofLp
    rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, A.H.eq]
  apply le_antisymm
  · intro x hx
    by_contra hnot
    have hdecomp : x ∈ A.support ⊔ A.supportᗮ := by
      rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]
      trivial
    obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.mp hdecomp
    have hwker : w ∈ A.ker := by
      rw [ker, LinearMap.mem_ker]
      have h1 : inner ℂ (A.toLin w) (A.toLin w) = 0 := by
        rw [← hadj]
        exact (Submodule.mem_orthogonal A.support w).mp hw (A.toLin (A.toLin w)) ⟨_, rfl⟩
      exact inner_self_eq_zero.mp h1
    have hwu : inner ℂ w u = 0 := by
      rw [← inner_conj_symm]
      simp [(Submodule.mem_orthogonal A.support w).mp hw u hu]
    have hxw : inner ℂ w (u + w) = 0 := (Submodule.mem_orthogonal A.ker (u + w)).mp hx w hwker
    rw [_root_.inner_add_right, hwu, zero_add] at hxw
    have hw0 : w = 0 := inner_self_eq_zero.mp hxw
    rw [hw0, add_zero] at hnot
    exact hnot hu
  · rintro _ ⟨x, rfl⟩ y hy
    rw [← hadj]
    have hy0 : A.toLin y = 0 := hy
    rw [hy0, _root_.inner_zero_left]

theorem support_orthogonal_eq_range (A : HermitianMat d ℂ) : A.supportᗮ = A.ker := by
  rw [← ker_orthogonal_eq_support, Submodule.orthogonal_orthogonal]

theorem inner_supportProj_of_ker_le {A B : HermitianMat d ℂ} (h : B.ker ≤ A.ker) :
    ⟪A, B.supportProj⟫ = A.trace := by
  have hmul : A.mat * B.supportProj.mat = A.mat := by
    have hmul_vec : ∀ v : EuclideanSpace ℂ d,
        B.supportProj.mat.mulVec (A.mat.mulVec v.ofLp) = A.mat.mulVec v.ofLp := fun v => by
      have hmem : A.toLin v ∈ B.support := by
        rw [← ker_orthogonal_eq_support]
        have hv : A.toLin v ∈ A.support := ⟨v, rfl⟩
        rw [← ker_orthogonal_eq_support] at hv
        exact Submodule.orthogonal_le h hv
      have hsub : A.toLin v - B.supportProj.toLin (A.toLin v) ∈ B.ker := by
        rw [← supportProjection_ker, mem_ker_iff_mulVec_zero]
        have hsq : B.supportProj.mat * B.supportProj.mat = B.supportProj.mat := by
          rw [supportProj_eq_cfc, ← mat_cfc_mul_apply]
          congr 1
          apply ext
          simp only [cfc_mat_eq]
          congr 2
          congr 1
          funext i
          split_ifs <;> simp
        change B.supportProj.mat.mulVec
            (A.mat.mulVec v.ofLp - B.supportProj.mat.mulVec (A.mat.mulVec v.ofLp)) = 0
        rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
          hsq, sub_self]
      have horth : A.toLin v - B.supportProj.toLin (A.toLin v) ∈ B.support := by
        apply Submodule.sub_mem _ hmem
        rw [← ker_orthogonal_eq_support, ← supportProjection_ker, ker_orthogonal_eq_support]
        exact ⟨A.toLin v, rfl⟩
      have hzero : A.toLin v - B.supportProj.toLin (A.toLin v) = 0 := by
        rw [← ker_orthogonal_eq_support] at horth
        exact inner_self_eq_zero.mp ((Submodule.mem_orthogonal B.ker _).mp horth _ hsub)
      exact (congrArg WithLp.ofLp (sub_eq_zero.mp hzero)).symm
    have hBA : B.supportProj.mat * A.mat = A.mat := by
      ext i j
      have hv := congrFun (hmul_vec (EuclideanSpace.single j 1)) i
      have hcol : (B.supportProj.mat * A.mat) i j =
          (B.supportProj.mat.mulVec (A.mat.mulVec (EuclideanSpace.single j 1).ofLp)) i := by
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      have hcol2 : A.mat i j = (A.mat.mulVec (EuclideanSpace.single j 1).ofLp) i := by
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      rw [hcol, hv, ← hcol2]
    have hT := congrArg Matrix.conjTranspose hBA
    simpa [Matrix.conjTranspose_mul, A.H.eq, B.supportProj.H.eq] using hT
  rw [inner_eq_re_trace, hmul, trace_eq_re_trace]

theorem inner_zero_iff {A B : HermitianMat d ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ⟪A, B⟫ = 0 ↔ A.support ≤ B.ker := by
  have hAsq : A.sqrt.mat * A.sqrt.mat = A.mat := by
    simpa [mat_pow, sq] using congrArg mat (sqrt_sq hA)
  have hBsq : B.sqrt.mat * B.sqrt.mat = B.mat := by
    simpa [mat_pow, sq] using congrArg mat (sqrt_sq hB)
  constructor
  · intro hz
    have hmul : A.mat * B.mat = 0 := by
      have hsq : A.sqrt.mat * B.sqrt.mat = 0 := by
        have htr : ((A.sqrt.mat * B.sqrt.mat)ᴴ * (A.sqrt.mat * B.sqrt.mat)).trace.re = 0 := by
          rw [Matrix.conjTranspose_mul, A.sqrt.H.eq, B.sqrt.H.eq]
          have hc : (B.sqrt.mat * A.sqrt.mat * (A.sqrt.mat * B.sqrt.mat)).trace =
              (A.mat * B.mat).trace := by
            calc (B.sqrt.mat * A.sqrt.mat * (A.sqrt.mat * B.sqrt.mat)).trace
              _ = (B.sqrt.mat * (A.sqrt.mat * A.sqrt.mat) * B.sqrt.mat).trace := by
                  simp only [Matrix.mul_assoc]
              _ = (B.sqrt.mat * A.mat * B.sqrt.mat).trace := by rw [hAsq]
              _ = (B.sqrt.mat * B.sqrt.mat * A.mat).trace := by
                  rw [Matrix.trace_mul_cycle]
              _ = (B.mat * A.mat).trace := by rw [hBsq]
              _ = (A.mat * B.mat).trace := Matrix.trace_mul_comm _ _
          rw [hc]
          exact hz
        ext i j
        have hsum : ∑ k, ∑ l, ‖(A.sqrt.mat * B.sqrt.mat) k l‖ ^ 2 = 0 := by
          have hm : ((A.sqrt.mat * B.sqrt.mat)ᴴ * (A.sqrt.mat * B.sqrt.mat)).trace =
              ∑ l, ∑ k, ((‖(A.sqrt.mat * B.sqrt.mat) k l‖ ^ 2 : ℝ) : ℂ) := by
            simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          have hre := congrArg Complex.re hm
          simp only [Complex.re_sum, Complex.ofReal_re] at hre
          rw [Finset.sum_comm]
          linarith
        have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hsum i (Finset.mem_univ i)
        have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
      rw [← hAsq, ← hBsq, Matrix.mul_assoc, ← Matrix.mul_assoc A.sqrt.mat B.sqrt.mat, hsq,
        Matrix.zero_mul, Matrix.mul_zero]
    rintro _ ⟨v, rfl⟩
    rw [mem_ker_iff_mulVec_zero]
    change B.mat.mulVec (A.mat.mulVec v.ofLp) = 0
    have hBA : B.mat * A.mat = 0 := by
      have ht := congrArg Matrix.conjTranspose hmul
      simpa [Matrix.conjTranspose_mul, A.H.eq, B.H.eq] using ht
    rw [Matrix.mulVec_mulVec, hBA, Matrix.zero_mulVec]
  · intro hle
    have hBA : B.mat * A.mat = 0 := by
      ext i j
      have hv := (mem_ker_iff_mulVec_zero B (A.toLin (EuclideanSpace.single j 1))).mp
        (hle ⟨EuclideanSpace.single j 1, rfl⟩)
      have hvi := congrFun hv i
      have hcol : (B.mat * A.mat) i j =
          (B.mat.mulVec (A.mat.mulVec (EuclideanSpace.single j 1).ofLp)) i := by
        rw [Matrix.mulVec_mulVec]
        simp [Matrix.mulVec, dotProduct, EuclideanSpace.single]
      rw [hcol]
      exact hvi
    rw [inner_comm, inner_eq_re_trace, hBA]
    simp

theorem ker_kron_le_of_le (A₁ A₂ : Matrix a a ℂ) (B₁ B₂ : Matrix b b ℂ)
    (hA : LinearMap.ker (Matrix.toLin' A₁) ≤ LinearMap.ker (Matrix.toLin' A₂))
    (hB : LinearMap.ker (Matrix.toLin' B₁) ≤ LinearMap.ker (Matrix.toLin' B₂)) :
    LinearMap.ker (Matrix.toLin' (A₁ ⊗ₖ B₁)) ≤ LinearMap.ker (Matrix.toLin' (A₂ ⊗ₖ B₂)) := by
  intro v hv
  rw [LinearMap.mem_ker, Matrix.toLin'_apply] at hv ⊢
  have h1 : ∀ j : b, (fun i : a => ∑ k : b, B₁ j k * v (i, k)) ∈
      LinearMap.ker (Matrix.toLin' A₁) := fun j => by
    rw [LinearMap.mem_ker]
    ext i
    have hij := congrFun hv (i, j)
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kronecker_apply, Pi.zero_apply] at hij ⊢
    simpa [Finset.mul_sum, mul_assoc] using hij
  have h2 : ∀ j : b, A₂.mulVec (fun i : a => ∑ k : b, B₁ j k * v (i, k)) = 0 :=
    fun j => hA (h1 j)
  have h3 : ∀ i : a, (fun k : b => ∑ l : a, A₂ i l * v (l, k)) ∈
      LinearMap.ker (Matrix.toLin' B₁) := fun i => by
    rw [LinearMap.mem_ker]
    ext j
    have hij := congrFun (h2 j) i
    simp only [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, Finset.mul_sum] at hij ⊢
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring).trans hij
  have h4 : ∀ i : a, B₂.mulVec (fun k : b => ∑ l : a, A₂ i l * v (l, k)) = 0 :=
    fun i => hB (h3 i)
  ext ⟨i, j⟩
  have hij := congrFun (h4 i) j
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
    Pi.zero_apply, Finset.mul_sum] at hij ⊢
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring).trans hij

theorem log_kron_with_proj (A : HermitianMat a ℂ) (B : HermitianMat b ℂ) :
    (A ⊗ₖ B).log = A.log ⊗ₖ B.supportProj + A.supportProj ⊗ₖ B.log := by
  let UA := A.H.eigenvectorUnitary.val
  let UB := B.H.eigenvectorUnitary.val
  let evA := A.H.eigenvalues
  let evB := B.H.eigenvalues
  let U : Matrix.unitaryGroup (a × b) ℂ :=
    ⟨UA ⊗ₖ UB, Matrix.kronecker_mem_unitary A.H.eigenvectorUnitary.property
      B.H.eigenvectorUnitary.property⟩
  let lam : a × b → ℝ := fun p => evA p.1 * evB p.2
  have hA : A.mat = UA * Matrix.diagonal (fun i => (evA i : ℂ)) * UAᴴ := by
    simpa [UA, evA, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using A.H.spectral_theorem
  have hB : B.mat = UB * Matrix.diagonal (fun j => (evB j : ℂ)) * UBᴴ := by
    simpa [UB, evB, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using B.H.spectral_theorem
  have hAB : (A ⊗ₖ B).mat = U.val * Matrix.diagonal (fun p => (lam p : ℂ)) * U.valᴴ := by
    simp only [kronecker_mat, U, Matrix.conjTranspose_kronecker]
    rw [hA, hB, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
    congr 2
    ext ⟨i, j⟩ ⟨k, l⟩
    simp [lam, Matrix.kronecker_apply, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  apply ext
  rw [log, cfc_eq_of_eigenvector_basis (A ⊗ₖ B) Real.log U lam hAB]
  rw [mat_add, kronecker_mat, kronecker_mat, log, log, supportProj, supportProj,
    cfc_mat_eq, cfc_mat_eq, cfc_mat_eq, cfc_mat_eq]
  change (UA ⊗ₖ UB) * Matrix.diagonal (fun p => (Real.log (lam p) : ℂ)) * (UA ⊗ₖ UB)ᴴ =
    (UA * Matrix.diagonal (fun i => (Real.log (evA i) : ℂ)) * UAᴴ) ⊗ₖ
      (UB * Matrix.diagonal (fun j => ((if evB j = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) * UBᴴ) +
    (UA * Matrix.diagonal (fun i => ((if evA i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) * UAᴴ) ⊗ₖ
      (UB * Matrix.diagonal (fun j => (Real.log (evB j) : ℂ)) * UBᴴ)
  rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul,
    ← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.add_apply, Matrix.kronecker_apply, Matrix.diagonal_apply, lam]
  by_cases hi : i = k
  · by_cases hj : j = l
    · subst hi; subst hj
      simp only [ite_true]
      by_cases ha : evA i = 0
      · simp [ha]
      · by_cases hb : evB j = 0
        · simp [hb]
        · simp [ha, hb, Real.log_mul ha hb]
    · simp [hi, hj]
  · simp [hi]

class NonSingular (A : HermitianMat d ℂ) : Prop where
  det_ne_zero : A.mat.det ≠ 0

theorem nonSingular_iff_det_ne_zero {A : HermitianMat d ℂ} :
    A.NonSingular ↔ A.mat.det ≠ 0 :=
  ⟨fun h => h.det_ne_zero, fun h => ⟨h⟩⟩

theorem nonSingular_iff_ker_bot {A : HermitianMat d ℂ} :
    A.NonSingular ↔ A.ker = ⊥ := by
  rw [nonSingular_iff_det_ne_zero]
  constructor
  · intro hdet
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [mem_ker_iff_mulVec_zero] at hv
    have hinj := Matrix.mulVec_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))
    exact WithLp.ofLp_injective 2 (hinj (hv.trans (Matrix.mulVec_zero _).symm))
  · intro hker hdet
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hmem : (WithLp.toLp 2 v : EuclideanSpace ℂ d) ∈ A.ker := by
      rw [mem_ker_iff_mulVec_zero]
      exact hv0
    rw [hker, Submodule.mem_bot] at hmem
    exact hv_ne (congrArg WithLp.ofLp hmem)

theorem nonSingular_ker_bot {A : HermitianMat d ℂ} [A.NonSingular] : A.ker = ⊥ :=
  nonSingular_iff_ker_bot.mp inferInstance

theorem nonSingular_eigenvalue_ne_zero {A : HermitianMat d ℂ} [A.NonSingular] (i : d) :
    A.H.eigenvalues i ≠ 0 := by
  intro hi
  have hv : A.H.eigenvectorBasis i ∈ A.ker := by
    rw [mem_ker_iff_mulVec_zero, A.H.mulVec_eigenvectorBasis, hi, zero_smul]
  rw [nonSingular_ker_bot, Submodule.mem_bot] at hv
  exact A.H.eigenvectorBasis.orthonormal.ne_zero i hv

theorem nonSingular_of_posDef {A : HermitianMat d ℂ} (hA : A.mat.PosDef) : A.NonSingular := by
  have hA' := (Matrix.posDef_iff_dotProduct_mulVec).mp hA
  rw [nonSingular_iff_ker_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [mem_ker_iff_mulVec_zero] at hv
  by_contra hne
  have hne' : v.ofLp ≠ 0 := fun h0 => hne (WithLp.ofLp_injective 2 h0)
  have hpos := hA'.2 hne'
  rw [hv, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

theorem nonSingular_iff_posDef_of_PSD {A : HermitianMat d ℂ} (hA : 0 ≤ A) :
    A.NonSingular ↔ A.mat.PosDef := by
  constructor
  · intro hns
    have hps := zero_le_iff.mp hA
    have hpos : ∀ i, 0 < A.H.eigenvalues i := fun i =>
      lt_of_le_of_ne (hps.eigenvalues_nonneg i) (@nonSingular_eigenvalue_ne_zero _ _ _ A hns i).symm
    let D : HermitianMat d ℂ := diagonal ℂ A.H.eigenvalues
    have hdiag : D.mat.PosDef := by
      rw [diagonal_mat, Matrix.posDef_diagonal_iff]
      intro i
      exact Complex.zero_lt_real.mpr (hpos i)
    rw [congrArg mat A.eq_conj_diagonal]
    exact conj_posDef hdiag (Unitary.isUnit_coe (U := A.H.eigenvectorUnitary))
  · exact nonSingular_of_posDef

instance nonSingular_exp (A : HermitianMat d ℂ) : A.exp.NonSingular :=
  nonSingular_of_posDef A.exp_pos

theorem nonSingular_smul {r : ℝ} (hr : IsUnit r) {A : HermitianMat d ℂ} [hA : A.NonSingular] :
    (r • A).NonSingular := by
  rw [nonSingular_iff_det_ne_zero, mat_smul, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hr.ne_zero)) hA.det_ne_zero

theorem nonSingular_conj {C : Matrix d d ℂ} (hC : IsUnit C) {A : HermitianMat d ℂ}
    [hA : A.NonSingular] : (A.conj C).NonSingular := by
  rw [nonSingular_iff_det_ne_zero, conj_apply_mat, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_conjTranspose]
  have hCd : C.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det C).mp hC).ne_zero
  exact mul_ne_zero (mul_ne_zero hCd hA.det_ne_zero) (star_ne_zero.mpr hCd)

instance nonSingular_kronecker {A : HermitianMat a ℂ} {B : HermitianMat b ℂ}
    [hA : A.NonSingular] [hB : B.NonSingular] : (A ⊗ₖ B).NonSingular := by
  rw [nonSingular_iff_ker_bot, Submodule.eq_bot_iff]
  intro v hv
  rw [mem_ker_iff_mulVec_zero, kronecker_mat] at hv
  have h1 : ∀ j : b, (fun i : a => ∑ k : b, B.mat j k * v.ofLp (i, k)) = 0 := fun j => by
    have hmem : (WithLp.toLp 2 (fun i : a => ∑ k : b, B.mat j k * v.ofLp (i, k)) :
        EuclideanSpace ℂ a) ∈ A.ker := by
      rw [mem_ker_iff_mulVec_zero]
      ext i
      have hij := congrFun hv (i, j)
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
        Pi.zero_apply] at hij ⊢
      simpa [Finset.mul_sum, mul_assoc] using hij
    rw [nonSingular_ker_bot, Submodule.mem_bot] at hmem
    exact congrArg WithLp.ofLp hmem
  apply WithLp.ofLp_injective 2
  funext ⟨i, k⟩
  have h2 : (WithLp.toLp 2 (fun j : b => v.ofLp (i, j)) : EuclideanSpace ℂ b) ∈ B.ker := by
    rw [mem_ker_iff_mulVec_zero]
    ext j
    exact congrFun (h1 j) i
  rw [nonSingular_ker_bot, Submodule.mem_bot] at h2
  exact congrFun (congrArg WithLp.ofLp h2) k

theorem supportProj_of_nonSingular (A : HermitianMat d ℂ) [A.NonSingular] :
    A.supportProj = 1 := by
  apply ext
  simp only [supportProj, cfc_mat_eq, mat_one]
  have h1 : Matrix.diagonal (fun i => ((if A.H.eigenvalues i = 0 then (0 : ℝ) else 1 : ℝ) : ℂ)) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply, nonSingular_eigenvalue_ne_zero (A := A) i]
  rw [h1, Matrix.mul_one, Matrix.unitary_mul_conjTranspose]

theorem log_smul {r : ℝ} (hr : r ≠ 0) (A : HermitianMat d ℂ) [A.NonSingular] :
    (r • A).log = (Real.log r) • 1 + A.log := by
  let UA := A.H.eigenvectorUnitary.val
  let ev := A.H.eigenvalues
  have hspec : A.mat = UA * Matrix.diagonal (fun i => (ev i : ℂ)) * UAᴴ := by
    simpa [UA, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using A.H.spectral_theorem
  have hsmul : (r • A).mat = UA *
      Matrix.diagonal (fun i => ((r * ev i : ℝ) : ℂ)) * UAᴴ := by
    rw [mat_smul, hspec, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext i j
    simp only [Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul, Complex.ofReal_mul]
    split_ifs <;> simp
  apply ext
  rw [log, cfc_eq_of_eigenvector_basis (r • A) Real.log A.H.eigenvectorUnitary
    (fun i => r * ev i) hsmul]
  have h1 : ((Real.log r) • (1 : HermitianMat d ℂ)).mat =
      UA * Matrix.diagonal (fun _ : d => (Real.log r : ℂ)) * UAᴴ := by
    have hd : Matrix.diagonal (fun _ : d => (Real.log r : ℂ)) = (Real.log r : ℂ) • 1 := by
      ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
    rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.unitary_mul_conjTranspose]
    rfl
  rw [mat_add, h1, log, cfc_mat_eq]
  change UA * Matrix.diagonal (fun i => (Real.log (r * ev i) : ℂ)) * UAᴴ =
    UA * Matrix.diagonal (fun _ : d => (Real.log r : ℂ)) * UAᴴ +
      UA * Matrix.diagonal (fun i => (Real.log (ev i) : ℂ)) * UAᴴ
  rw [← Matrix.add_mul, ← Matrix.mul_add]
  congr 2
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, ev]
  split_ifs with hij
  · subst hij
    have hne := nonSingular_eigenvalue_ne_zero (A := A) i
    rw [Real.log_mul hr hne]
    simp
  · simp

theorem ker_cfc_eq_ker (A : HermitianMat d ℂ) (f : ℝ → ℝ)
    (hf : ∀ x, f x = 0 ↔ x = 0) : (A.cfc f).ker = A.ker := by
  have hspec : (A.cfc f).supportProj = A.supportProj := by
    rw [supportProj_eq_cfc, cfc_comp, supportProj_eq_cfc]
    apply ext
    simp only [cfc_mat_eq]
    congr 2
    ext i j
    simp [Matrix.diagonal_apply, hf]
  rw [← supportProjection_ker, hspec, supportProjection_ker]

end CFCAndKernel

end HermitianMat

theorem PosDef_traceRight {a b : Type*} [Fintype a] [Fintype b]
    [DecidableEq a] [DecidableEq b] [Nonempty b]
    (A : HermitianMat (a × b) ℂ) (hA : A.mat.PosDef) :
    A.traceRight.mat.PosDef :=
  hA.traceRight
