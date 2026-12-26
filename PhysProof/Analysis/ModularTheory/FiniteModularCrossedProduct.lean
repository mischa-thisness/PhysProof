import PhysProof.Analysis.ModularTheory.FiniteGNSBridge
import PhysProof.Analysis.ModularTheory.StandardModularCrossedProduct
import PhysProof.Util.AssertPureKernel

/-! Crossed Product of a Finite Matrix State — The modular flow of a faithful diagonal state on n × n matrices is inner, so its crossed product is no factor; the flow is nontrivial when two weights differ. -/

namespace PhysProof.Analysis.ModularTheory.FiniteModularCrossedProduct

open PhysProof.Analysis.ModularTheory.FiniteGNSBridge
open PhysProof.Analysis.ModularTheory.ModularCrossedProduct
open PhysProof.ModularTheory.BoundedRecovery
open scoped BigOperators Matrix ComplexConjugate

noncomputable section

universe u

variable {n : Type u} [Fintype n] [DecidableEq n]

def diagPhase (w : n → ℝ) (t : ℝ) : Matrix n n ℂ :=
  Matrix.diagonal fun i => Complex.exp (((t * Real.log (w i) : ℝ) : ℂ) * Complex.I)

omit [Fintype n] in
theorem diagPhase_zero (w : n → ℝ) : diagPhase w 0 = 1 := by
  simp [diagPhase]

theorem diagPhase_add (w : n → ℝ) (s t : ℝ) :
    diagPhase w (s + t) = diagPhase w s * diagPhase w t := by
  unfold diagPhase
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext i
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [Fintype n] in
theorem diagPhase_conjTranspose (w : n → ℝ) (t : ℝ) : (diagPhase w t)ᴴ = diagPhase w (-t) := by
  unfold diagPhase
  rw [Matrix.diagonal_conjTranspose]
  congr 1
  funext i
  rw [Pi.star_apply, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  congr 1
  push_cast
  ring

theorem modularFlow_eq_conj_diagPhase (w : n → ℝ) (t : ℝ) (A : Matrix n n ℂ) :
    modularFlow w t A = diagPhase w t * A * diagPhase w (-t) := by
  ext i j
  rw [diagPhase, diagPhase, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_right_comm,
    ← Complex.exp_add]
  change Complex.exp _ * A i j = _
  congr 2
  push_cast
  ring

theorem leftMulOp_one : leftMulOp (1 : Matrix n n ℂ) = 1 := by
  ext v ⟨i, j⟩
  change ((1 : Matrix n n ℂ) * toMat v) i j = toMat v i j
  rw [Matrix.one_mul]

omit [DecidableEq n] in
theorem leftMulOp_mul (A B : Matrix n n ℂ) : leftMulOp (A * B) = leftMulOp A * leftMulOp B := by
  ext v ⟨i, j⟩
  change ((A * B) * toMat v) i j = (A * (B * toMat v)) i j
  rw [Matrix.mul_assoc]

def implementer (w : n → ℝ) (t : ℝ) : HS n →L[ℂ] HS n := leftMulOp (diagPhase w t)

theorem implementer_mem (w : n → ℝ) (t : ℝ) : implementer w t ∈ leftMulVN n :=
  (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩

theorem implementer_zero (w : n → ℝ) : implementer w 0 = 1 := by
  rw [implementer, diagPhase_zero, leftMulOp_one]

theorem implementer_add (w : n → ℝ) (s t : ℝ) :
    implementer w (s + t) = implementer w s * implementer w t := by
  simp only [implementer, diagPhase_add, leftMulOp_mul]

theorem implementer_star (w : n → ℝ) (t : ℝ) : star (implementer w t) = implementer w (-t) := by
  rw [implementer, leftMulOp_star, diagPhase_conjTranspose, implementer]

theorem implementer_continuous (w : n → ℝ) (v : HS n) : Continuous fun t => implementer w t v := by
  refine (PiLp.continuous_toLp 2 (fun _ : n × n => ℂ)).comp (continuous_pi fun p => ?_)
  change Continuous fun t : ℝ => (diagPhase w t * toMat v) p.1 p.2
  simp only [diagPhase, Matrix.diagonal_mul]
  fun_prop

variable (w : n → ℝ) (hw : ∀ i, 0 < w i) (hsum : ∑ i, w i = 1)

theorem finiteModularData_sigma_eq_implementer (t : ℝ) {a : HS n →L[ℂ] HS n}
    (ha : a ∈ leftMulVN n) : (finiteModularData w hw hsum).sigma t a =
      implementer w t * a * implementer w (-t) := by
  obtain ⟨A, rfl⟩ := (mem_leftMulVN_iff a).mp ha
  rw [finiteModularData_sigma, modularFlow_eq_conj_diagPhase, leftMulOp_mul, leftMulOp_mul,
    implementer, implementer]

theorem finiteModularData_isInnerGroup :
    (finiteModularData w hw hsum).toImplementedFlow.IsInnerGroup :=
  ⟨implementer w, implementer_mem w, implementer_zero w, implementer_add w, implementer_star w,
    fun t _ ha => finiteModularData_sigma_eq_implementer w hw hsum t ha⟩

theorem exists_unitary_conj_tomitaCrossedProduct_finiteModularData :
    ∃ V ∈ unitary (L2R (HS n) →L[ℂ] L2R (HS n)), ∀ T : L2R (HS n) →L[ℂ] L2R (HS n),
      T ∈ crossedProduct (trivialFlow (leftMulVN n)) ↔
        V * T * star V ∈ (finiteModularData w hw hsum).tomitaCrossedProduct :=
  exists_unitary_conj_crossedProduct_trivialFlow (finiteModularData w hw hsum).toImplementedFlow
    (implementer_mem w) (implementer_zero w) (implementer_add w) (implementer_star w)
    (implementer_continuous w)
    fun t _ ha => finiteModularData_sigma_eq_implementer w hw hsum t ha

omit [DecidableEq n] in
include hsum in
theorem nontrivial_hs_of_sum_eq_one : Nontrivial (HS n) := by
  have hne : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum
    exact zero_ne_one hsum
  infer_instance

theorem not_isFactor_tomitaCrossedProduct_finiteModularData :
    ¬ (finiteModularData w hw hsum).tomitaCrossedProduct.IsFactor := fun hfac =>
  have := nontrivial_hs_of_sum_eq_one w hsum
  (finiteModularData w hw hsum).tomitaCrossedProduct_factor_excludes_inner_group hfac
    (finiteModularData_isInnerGroup w hw hsum)

theorem exists_finiteModularData_sigma_ne {i j : n} (hij : w i ≠ w j) :
    ∃ t : ℝ, ∃ a ∈ (finiteModularData w hw hsum).M,
      (finiteModularData w hw hsum).sigma t a ≠ a := by
  have hlog : Real.log (w i) - Real.log (w j) ≠ 0 :=
    sub_ne_zero.mpr fun h => hij (Real.log_injOn_pos (hw i) (hw j) h)
  refine ⟨Real.pi / (Real.log (w i) - Real.log (w j)), leftMulOp (Matrix.single i j 1),
    (mem_leftMulVN_iff _).mpr ⟨_, rfl⟩, fun h => ?_⟩
  rw [finiteModularData_sigma] at h
  have h1 := congrArg (fun T : HS n →L[ℂ] HS n => toMat (T (ofMat 1)) i j) h
  simp only [leftMulOp_apply, toMat_ofMat, Matrix.mul_one] at h1
  change Complex.exp _ * Matrix.single i j (1 : ℂ) i j = Matrix.single i j (1 : ℂ) i j at h1
  rw [div_mul_cancel₀ _ hlog, Complex.exp_pi_mul_I, Matrix.single_apply_same] at h1
  norm_num at h1

assert_pure_kernel modularFlow_eq_conj_diagPhase
assert_pure_kernel finiteModularData_isInnerGroup
assert_pure_kernel not_isFactor_tomitaCrossedProduct_finiteModularData
assert_pure_kernel exists_unitary_conj_tomitaCrossedProduct_finiteModularData
assert_pure_kernel exists_finiteModularData_sigma_ne

end

end PhysProof.Analysis.ModularTheory.FiniteModularCrossedProduct
