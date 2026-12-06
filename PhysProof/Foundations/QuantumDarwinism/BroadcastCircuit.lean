import PhysProof.Foundations.QuantumDarwinism.ObjectivityBound
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! GHZ Broadcast Circuit — The GHZ branching state (|000⟩+|111⟩)/√2 built in the kernel — an actual vector in ℂ² ⊗ (ℂ² ⊗ ℂ²), not an oracle entry. -/

set_option linter.style.longLine false

namespace PhysProof

namespace QuantumDarwinism

open scoped TensorProduct

abbrev Q2 : Type := EuclideanSpace ℂ (Fin 2)

abbrev E2 : Type := Q2 ⊗[ℂ] Q2

noncomputable def qubitBasis : OrthonormalBasis (Fin 2) ℂ Q2 :=
  EuclideanSpace.basisFun (Fin 2) ℂ

theorem qubitBasis_inner (i j : Fin 2) :
    inner ℂ (qubitBasis i) (qubitBasis j) = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp qubitBasis.orthonormal i j

noncomputable def envPair (i : Fin 2) : E2 :=
  qubitBasis i ⊗ₜ[ℂ] qubitBasis i

noncomputable def ghzBranch (i : Fin 2) : Q2 ⊗[ℂ] E2 :=
  qubitBasis i ⊗ₜ[ℂ] envPair i

noncomputable def ghzVec : Q2 ⊗[ℂ] E2 :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ghzBranch 0 + ghzBranch 1)

theorem ghzVec_literal :
    ghzVec = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
      (qubitBasis 0 ⊗ₜ[ℂ] (qubitBasis 0 ⊗ₜ[ℂ] qubitBasis 0) +
       qubitBasis 1 ⊗ₜ[ℂ] (qubitBasis 1 ⊗ₜ[ℂ] qubitBasis 1)) := rfl

theorem ghzBranch_inner (i j : Fin 2) :
    inner ℂ (ghzBranch i) (ghzBranch j) = if i = j then 1 else 0 := by
  simp only [ghzBranch, envPair, TensorProduct.inner_tmul, qubitBasis_inner]
  by_cases h : i = j <;> simp [h]

theorem ghzBranch_norm (i : Fin 2) : ‖ghzBranch i‖ = 1 := by
  simp [ghzBranch, envPair, TensorProduct.norm_tmul, qubitBasis.orthonormal.1 i]

theorem envPair_norm (i : Fin 2) : ‖envPair i‖ = 1 := by
  simp [envPair, TensorProduct.norm_tmul, qubitBasis.orthonormal.1 i]

theorem ghzVec_norm : ‖ghzVec‖ = 1 := by
  have h01 : inner ℂ (ghzBranch 0) (ghzBranch 1) = 0 := by
    rw [ghzBranch_inner]; norm_num
  have hmul : ‖ghzBranch 0 + ghzBranch 1‖ * ‖ghzBranch 0 + ghzBranch 1‖ = 2 := by
    rw [norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h01,
      ghzBranch_norm, ghzBranch_norm]
    norm_num
  have hs : ‖ghzBranch 0 + ghzBranch 1‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_mul_self (norm_nonneg (ghzBranch 0 + ghzBranch 1)), hmul]
  rw [ghzVec, norm_smul, hs]
  have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ = (Real.sqrt 2)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  rw [hnorm]
  exact inv_mul_cancel₀ (by positivity)

example : inner ℂ ghzVec (ghzBranch 0) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
  rw [ghzVec, inner_smul_left, inner_add_left, ghzBranch_inner, ghzBranch_inner]
  simp

example : inner ℂ (qubitBasis 0 ⊗ₜ[ℂ] envPair 1) ghzVec = 0 := by
  rw [ghzVec, inner_smul_right, inner_add_right]
  simp only [ghzBranch, envPair, TensorProduct.inner_tmul, qubitBasis_inner]
  norm_num

noncomputable def ghzDensity : DensityOperator (Q2 ⊗[ℂ] E2) :=
  pureStateDensity ghzVec ghzVec_norm

theorem inner_ghz_partial (φ ψ : Q2) :
    (∑ j : Fin (Module.finrank ℂ E2),
      inner ℂ (φ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ E2 j)
        (ghzDensity.op (ψ ⊗ₜ[ℂ] stdOrthonormalBasis ℂ E2 j))) =
    ((2⁻¹ : ℝ) : ℂ) * inner ℂ φ ψ := by
  set fE := stdOrthonormalBasis ℂ E2 with hfE
  have hop : ∀ χ : Q2 ⊗[ℂ] E2, ghzDensity.op χ = inner ℂ ghzVec χ • ghzVec :=
    fun χ => rfl
  have hcc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hXY : ∀ k l : Fin 2,
      (∑ j : Fin (Module.finrank ℂ E2),
        inner ℂ (envPair k) (fE j) * inner ℂ (fE j) (envPair l)) =
      if k = l then 1 else 0 := by
    intro k l
    rw [fE.sum_inner_mul_inner]
    simp only [envPair, TensorProduct.inner_tmul, qubitBasis_inner]
    by_cases h : k = l <;> simp [h]
  calc (∑ j : Fin (Module.finrank ℂ E2),
        inner ℂ (φ ⊗ₜ[ℂ] fE j) (ghzDensity.op (ψ ⊗ₜ[ℂ] fE j)))
      = ∑ j : Fin (Module.finrank ℂ E2), ((2⁻¹ : ℝ) : ℂ) *
          (inner ℂ (qubitBasis 0) ψ * inner ℂ φ (qubitBasis 0) *
            (inner ℂ (envPair 0) (fE j) * inner ℂ (fE j) (envPair 0)) +
           inner ℂ (qubitBasis 0) ψ * inner ℂ φ (qubitBasis 1) *
            (inner ℂ (envPair 0) (fE j) * inner ℂ (fE j) (envPair 1)) +
           inner ℂ (qubitBasis 1) ψ * inner ℂ φ (qubitBasis 0) *
            (inner ℂ (envPair 1) (fE j) * inner ℂ (fE j) (envPair 0)) +
           inner ℂ (qubitBasis 1) ψ * inner ℂ φ (qubitBasis 1) *
            (inner ℂ (envPair 1) (fE j) * inner ℂ (fE j) (envPair 1))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hop, inner_smul_right]
        simp only [ghzVec, ghzBranch, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, TensorProduct.inner_tmul,
          Complex.conj_ofReal]
        rw [← hcc]
        ring
    _ = ((2⁻¹ : ℝ) : ℂ) *
          (inner ℂ (qubitBasis 0) ψ * inner ℂ φ (qubitBasis 0) +
           inner ℂ (qubitBasis 1) ψ * inner ℂ φ (qubitBasis 1)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hXY 0 0, hXY 0 1, hXY 1 0, hXY 1 1]
        norm_num
    _ = ((2⁻¹ : ℝ) : ℂ) * inner ℂ φ ψ := by
        congr 1
        have h := qubitBasis.sum_inner_mul_inner φ ψ
        rw [Fin.sum_univ_two] at h
        rw [← h]
        ring

theorem ghz_reduced_system : ghzDensity.traceRight = mixedQubit := by
  apply DensityOperator.op_injective
  refine LinearMap.ext fun ψ => ?_
  refine ext_inner_left ℂ fun φ => ?_
  change inner ℂ φ (partialTraceRight ghzDensity.op ψ) =
    inner ℂ φ ((((2⁻¹ : ℝ) : ℂ)) • ψ)
  rw [inner_partialTraceRight_general, inner_smul_right, inner_ghz_partial]

theorem ghz_system_entropy_from_circuit :
    vonNeumannEntropy ghzDensity.traceRight =
      broadcastQubitSetup.system_entropy := by
  rw [ghz_reduced_system]
  rfl

noncomputable def ghzEnvMixture : DensityOperator E2 where
  op := ((2⁻¹ : ℝ) : ℂ) •
    ((pureStateDensity (envPair 0) (envPair_norm 0)).op +
     (pureStateDensity (envPair 1) (envPair_norm 1)).op)
  hermitian := by
    intro φ ψ
    simp only [LinearMap.smul_apply, LinearMap.add_apply,
      inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
      Complex.conj_ofReal,
      (pureStateDensity (envPair 0) (envPair_norm 0)).hermitian φ ψ,
      (pureStateDensity (envPair 1) (envPair_norm 1)).hermitian φ ψ]
  pos := by
    intro ψ
    simp only [LinearMap.smul_apply, LinearMap.add_apply,
      inner_smul_right, inner_add_right, Complex.re_ofReal_mul, Complex.add_re]
    have h0 := (pureStateDensity (envPair 0) (envPair_norm 0)).pos ψ
    have h1 := (pureStateDensity (envPair 1) (envPair_norm 1)).pos ψ
    positivity
  trace_one := by
    rw [map_smul, map_add,
      (pureStateDensity (envPair 0) (envPair_norm 0)).trace_one,
      (pureStateDensity (envPair 1) (envPair_norm 1)).trace_one,
      smul_eq_mul]
    push_cast
    norm_num

theorem ghz_reduced_environment : ghzDensity.traceLeft = ghzEnvMixture := by
  apply DensityOperator.op_injective
  refine LinearMap.ext fun ψ => ?_
  refine ext_inner_left ℂ fun χ => ?_
  change inner ℂ χ (partialTraceLeft ghzDensity.op ψ) =
    inner ℂ χ ((((2⁻¹ : ℝ) : ℂ)) •
      ((inner ℂ (envPair 0) ψ • envPair 0) + (inner ℂ (envPair 1) ψ • envPair 1)))
  rw [inner_partialTraceLeft_general]
  set bA := stdOrthonormalBasis ℂ Q2 with hbA
  have hop : ∀ χ' : Q2 ⊗[ℂ] E2, ghzDensity.op χ' = inner ℂ ghzVec χ' • ghzVec :=
    fun χ' => rfl
  have hcc : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      ((2⁻¹ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hAB : ∀ k l : Fin 2,
      (∑ a : Fin (Module.finrank ℂ Q2),
        inner ℂ (qubitBasis k) (bA a) * inner ℂ (bA a) (qubitBasis l)) =
      if k = l then 1 else 0 := by
    intro k l
    rw [bA.sum_inner_mul_inner, qubitBasis_inner]
  calc (∑ a : Fin (Module.finrank ℂ Q2),
        inner ℂ (bA a ⊗ₜ[ℂ] χ) (ghzDensity.op (bA a ⊗ₜ[ℂ] ψ)))
      = ∑ a : Fin (Module.finrank ℂ Q2), ((2⁻¹ : ℝ) : ℂ) *
          (inner ℂ (envPair 0) ψ * inner ℂ χ (envPair 0) *
            (inner ℂ (qubitBasis 0) (bA a) * inner ℂ (bA a) (qubitBasis 0)) +
           inner ℂ (envPair 0) ψ * inner ℂ χ (envPair 1) *
            (inner ℂ (qubitBasis 0) (bA a) * inner ℂ (bA a) (qubitBasis 1)) +
           inner ℂ (envPair 1) ψ * inner ℂ χ (envPair 0) *
            (inner ℂ (qubitBasis 1) (bA a) * inner ℂ (bA a) (qubitBasis 0)) +
           inner ℂ (envPair 1) ψ * inner ℂ χ (envPair 1) *
            (inner ℂ (qubitBasis 1) (bA a) * inner ℂ (bA a) (qubitBasis 1))) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hop, inner_smul_right]
        simp only [ghzVec, ghzBranch, inner_smul_left, inner_smul_right,
          inner_add_left, inner_add_right, TensorProduct.inner_tmul,
          Complex.conj_ofReal]
        rw [← hcc]
        ring
    _ = ((2⁻¹ : ℝ) : ℂ) *
          (inner ℂ (envPair 0) ψ * inner ℂ χ (envPair 0) +
           inner ℂ (envPair 1) ψ * inner ℂ χ (envPair 1)) := by
        rw [← Finset.mul_sum]
        congr 1
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hAB 0 0, hAB 0 1, hAB 1 0, hAB 1 1]
        norm_num
    _ = inner ℂ χ ((((2⁻¹ : ℝ) : ℂ)) •
          ((inner ℂ (envPair 0) ψ • envPair 0) +
           (inner ℂ (envPair 1) ψ • envPair 1))) := by
        rw [inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right]

example : ¬ ghzDensity.traceRight.IsPure := by
  rw [ghz_reduced_system]; exact mixedQubit_not_pure

example : 0 < vonNeumannEntropy ghzDensity.traceRight := by
  rw [ghz_reduced_system]; exact mixedQubit_entropy_pos

example : 0 < vonNeumannEntropy ghzDensity.traceRight ∧
    vonNeumannEntropy ghzDensity.traceRight =
      broadcastQubitSetup.system_entropy :=
  ⟨by rw [ghz_reduced_system]; exact mixedQubit_entropy_pos,
   ghz_system_entropy_from_circuit⟩

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.ghzVec_norm
assert_no_sorry QuantumDarwinism.inner_ghz_partial
assert_no_sorry QuantumDarwinism.ghz_reduced_system
assert_no_sorry QuantumDarwinism.ghz_system_entropy_from_circuit
assert_no_sorry QuantumDarwinism.ghz_reduced_environment
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel ghz_reduced_system
assert_pure_kernel ghz_system_entropy_from_circuit
assert_pure_kernel ghz_reduced_environment
end PhysProof.QuantumDarwinism
