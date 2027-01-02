import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace
import PhysProof.QuantumInfo.Channel
import PhysProof.Util.AssertPureKernel

/-! Quantum Dynamics Contracts — Finite-dimensional Lindblad GKSL generators (Hermiticity preservation, universal trace zero) and complex-bilinear trace symmetry of every H=0 Hermitian-jump generator on MState. -/

set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOfSpec false

namespace PhysProof.Physics.Contracts.QuantumDynamics

open scoped BigOperators ComplexOrder Matrix

noncomputable section

private theorem list_sum_trace {n : ℕ} (ms : List (Matrix (Fin n) (Fin n) ℂ)) :
    Matrix.trace ms.sum = (ms.map Matrix.trace).sum := by
  induction ms with
  | nil => simp
  | cons m rest ih => simp [Matrix.trace_add, ih]

private theorem list_sum_conjTranspose {n : ℕ} (ms : List (Matrix (Fin n) (Fin n) ℂ)) :
    ms.sum.conjTranspose = (ms.map Matrix.conjTranspose).sum := by
  induction ms with
  | nil => simp
  | cons m rest ih => simp [Matrix.conjTranspose_add, ih]

private theorem list_sum_mul_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (ms : List (Matrix (Fin n) (Fin n) ℂ)) :
    A * ms.sum = (ms.map fun m => A * m).sum := by
  induction ms with
  | nil => simp
  | cons m rest ih => simp [Matrix.mul_add, ih]

private theorem list_sum_mul_right {n : ℕ} (ms : List (Matrix (Fin n) (Fin n) ℂ))
    (B : Matrix (Fin n) (Fin n) ℂ) :
    ms.sum * B = (ms.map fun m => m * B).sum := by
  induction ms with
  | nil => simp
  | cons m rest ih => simp [Matrix.add_mul, ih]

def matrixCommutator {n : ℕ} (H ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  H * ρ - ρ * H

theorem matrixCommutator_trace_zero {n : ℕ} (H ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (matrixCommutator H ρ) = 0 := by
  unfold matrixCommutator
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

theorem matrixCommutator_zero_left {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    matrixCommutator (0 : Matrix (Fin n) (Fin n) ℂ) ρ = 0 := by
  simp [matrixCommutator]

def lindbladTerm {n : ℕ} (L ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  L * ρ * L.conjTranspose - (1 / 2 : ℂ) • (L.conjTranspose * L * ρ + ρ * (L.conjTranspose * L))

theorem lindbladTerm_trace_zero {n : ℕ} (L ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (lindbladTerm L ρ) = 0 := by
  unfold lindbladTerm
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
  have h1 : Matrix.trace (L * ρ * L.conjTranspose) = Matrix.trace (L.conjTranspose * L * ρ) :=
    Matrix.trace_mul_cycle L ρ L.conjTranspose
  have h2 : Matrix.trace (ρ * (L.conjTranspose * L)) = Matrix.trace (L.conjTranspose * L * ρ) :=
    Matrix.trace_mul_comm ρ (L.conjTranspose * L)
  rw [h1, h2]
  simp only [smul_eq_mul]
  ring

theorem lindbladTerm_hermitian {n : ℕ} (L : Matrix (Fin n) (Fin n) ℂ)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) :
    (lindbladTerm L ρ).IsHermitian := by
  unfold Matrix.IsHermitian lindbladTerm
  have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by norm_num
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρ.eq, hhalf, Matrix.mul_assoc, Matrix.mul_assoc,
    add_comm (ρ * (L.conjTranspose * L))]

theorem lindbladTerm_hs_selfAdjoint {n : ℕ} {L : Matrix (Fin n) (Fin n) ℂ}
    (hL : L.IsHermitian) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * lindbladTerm L B) = Matrix.trace (lindbladTerm L A * B) := by
  unfold lindbladTerm
  rw [hL.eq]
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add]
  rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_add]
  have h1 : Matrix.trace (A * (L * B * L)) = Matrix.trace (L * A * L * B) := by
    calc Matrix.trace (A * (L * B * L))
      _ = Matrix.trace (L * (A * (L * B))) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace (L * A * L * B) := by
            simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (A * (L * L * B)) = Matrix.trace (A * (L * L) * B) := by
    simp only [Matrix.mul_assoc]
  have h3 : Matrix.trace (A * (B * (L * L))) = Matrix.trace (L * L * A * B) := by
    calc Matrix.trace (A * (B * (L * L)))
      _ = Matrix.trace (L * L * (A * B)) := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = Matrix.trace (L * L * A * B) := by
            simp only [Matrix.mul_assoc]
  rw [h1, h2, h3, add_comm (Matrix.trace (A * (L * L) * B))]

structure LindbladGKSLGenerator (n : ℕ) where
  H : Matrix (Fin n) (Fin n) ℂ
  H_hermitian : H.IsHermitian
  jumps : List (Matrix (Fin n) (Fin n) ℂ)

def LindbladGKSLGenerator.unitaryPart {n : ℕ} (G : LindbladGKSLGenerator n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (-Complex.I) • matrixCommutator G.H ρ

def LindbladGKSLGenerator.dissipator {n : ℕ} (G : LindbladGKSLGenerator n)
    (γ : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  (γ : ℂ) • (G.jumps.map fun L => lindbladTerm L ρ).sum

def LindbladGKSLGenerator.apply {n : ℕ} (G : LindbladGKSLGenerator n)
    (γ : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  G.unitaryPart ρ + G.dissipator γ ρ

theorem LindbladGKSLGenerator.apply_unitary_limit {n : ℕ} (G : LindbladGKSLGenerator n)
    (ρ : Matrix (Fin n) (Fin n) ℂ) :
    G.apply 0 ρ = G.unitaryPart ρ := by
  simp [LindbladGKSLGenerator.apply, LindbladGKSLGenerator.dissipator]

theorem LindbladGKSLGenerator.unitaryPart_hermitian {n : ℕ} (G : LindbladGKSLGenerator n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) :
    (G.unitaryPart ρ).IsHermitian := by
  unfold Matrix.IsHermitian LindbladGKSLGenerator.unitaryPart matrixCommutator
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, G.H_hermitian.eq, hρ.eq]
  have hI : star (-Complex.I) = Complex.I := by simp
  rw [hI]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

theorem LindbladGKSLGenerator.dissipator_hermitian {n : ℕ} (G : LindbladGKSLGenerator n)
    (γ : ℝ) {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) :
    (G.dissipator γ ρ).IsHermitian := by
  unfold Matrix.IsHermitian LindbladGKSLGenerator.dissipator
  rw [Matrix.conjTranspose_smul, list_sum_conjTranspose, Complex.star_def, Complex.conj_ofReal]
  congr 1
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro L _
  exact (lindbladTerm_hermitian L hρ).eq

theorem LindbladGKSLGenerator.apply_hermitian {n : ℕ} (G : LindbladGKSLGenerator n)
    (γ : ℝ) {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) :
    (G.apply γ ρ).IsHermitian := by
  unfold Matrix.IsHermitian LindbladGKSLGenerator.apply
  rw [Matrix.conjTranspose_add, (G.unitaryPart_hermitian hρ).eq, (G.dissipator_hermitian γ hρ).eq]

theorem LindbladGKSLGenerator.dissipator_trace_zero {n : ℕ} (G : LindbladGKSLGenerator n)
    (γ : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (G.dissipator γ ρ) = 0 := by
  unfold LindbladGKSLGenerator.dissipator
  rw [Matrix.trace_smul, list_sum_trace]
  have hzero : ((G.jumps.map fun L => lindbladTerm L ρ).map Matrix.trace).sum = 0 := by
    induction G.jumps with
    | nil => simp
    | cons L rest ih =>
      simp only [List.map_cons, List.sum_cons, lindbladTerm_trace_zero, zero_add]
      exact ih
  rw [hzero, smul_zero]

theorem LindbladGKSLGenerator.apply_trace_zero {n : ℕ} (G : LindbladGKSLGenerator n)
    (γ : ℝ) (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (G.apply γ ρ) = 0 := by
  unfold LindbladGKSLGenerator.apply LindbladGKSLGenerator.unitaryPart
  rw [Matrix.trace_add, Matrix.trace_smul, matrixCommutator_trace_zero,
    G.dissipator_trace_zero, smul_zero, add_zero]

theorem LindbladGKSLGenerator.unitaryPart_hs_skewAdjoint {n : ℕ} (G : LindbladGKSLGenerator n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * G.unitaryPart B) = -Matrix.trace (G.unitaryPart A * B) := by
  unfold LindbladGKSLGenerator.unitaryPart matrixCommutator
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  have h1 : Matrix.trace (A * (G.H * B)) = Matrix.trace (A * G.H * B) := by
    simp only [Matrix.mul_assoc]
  have h2 : Matrix.trace (A * (B * G.H)) = Matrix.trace (G.H * A * B) := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [h1, h2]
  simp only [smul_eq_mul]
  ring

theorem LindbladGKSLGenerator.dissipator_hs_selfAdjoint {n : ℕ} (G : LindbladGKSLGenerator n)
    (hh : ∀ L ∈ G.jumps, L.IsHermitian) (γ : ℝ) (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * G.dissipator γ B) = Matrix.trace (G.dissipator γ A * B) := by
  unfold LindbladGKSLGenerator.dissipator
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
    list_sum_mul_left, list_sum_mul_right, list_sum_trace, list_sum_trace]
  congr 1
  generalize hjs : G.jumps = js at hh ⊢
  clear hjs
  induction js with
  | nil => simp
  | cons L rest ih =>
    have hL : L.IsHermitian := hh L List.mem_cons_self
    have hrest : ∀ M ∈ rest, M.IsHermitian := fun M hM => hh M (List.mem_cons_of_mem L hM)
    simp only [List.map_cons, List.sum_cons, lindbladTerm_hs_selfAdjoint hL A B, ih hrest]

theorem hermitianJump_zeroHam_hs_selfAdjoint {n : ℕ} (G : LindbladGKSLGenerator n)
    (h0 : G.H = 0) (hh : ∀ L ∈ G.jumps, L.IsHermitian) (γ : ℝ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.trace (A * G.apply γ B) = Matrix.trace (G.apply γ A * B) := by
  unfold LindbladGKSLGenerator.apply LindbladGKSLGenerator.unitaryPart
  simp only [h0, matrixCommutator_zero_left, smul_zero, zero_add]
  exact G.dissipator_hs_selfAdjoint hh γ A B

theorem gksl_unitary_trace_diff_separates_hermitianJumps {n : ℕ}
    (G₁ G₂ : LindbladGKSLGenerator n)
    (hh₁ : ∀ L ∈ G₁.jumps, L.IsHermitian)
    (hh₂ : ∀ L ∈ G₂.jumps, L.IsHermitian)
    (ρ₁ ρ₂ : MState (Fin n))
    (hdiff : Matrix.trace (ρ₁.m * G₁.unitaryPart ρ₂.m) ≠ Matrix.trace (ρ₁.m * G₂.unitaryPart ρ₂.m))
    (γ₁ γ₂ : ℝ) :
    G₁.apply γ₁ ≠ G₂.apply γ₂ := by
  intro heq
  have h1 : Matrix.trace (ρ₁.m * G₁.apply γ₁ ρ₂.m) - Matrix.trace (G₁.apply γ₁ ρ₁.m * ρ₂.m) =
      2 * Matrix.trace (ρ₁.m * G₁.unitaryPart ρ₂.m) := by
    unfold LindbladGKSLGenerator.apply
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      G₁.dissipator_hs_selfAdjoint hh₁ γ₁ ρ₁.m ρ₂.m,
      G₁.unitaryPart_hs_skewAdjoint ρ₁.m ρ₂.m]
    ring
  have h2 : Matrix.trace (ρ₁.m * G₂.apply γ₂ ρ₂.m) - Matrix.trace (G₂.apply γ₂ ρ₁.m * ρ₂.m) =
      2 * Matrix.trace (ρ₁.m * G₂.unitaryPart ρ₂.m) := by
    unfold LindbladGKSLGenerator.apply
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add,
      G₂.dissipator_hs_selfAdjoint hh₂ γ₂ ρ₁.m ρ₂.m,
      G₂.unitaryPart_hs_skewAdjoint ρ₁.m ρ₂.m]
    ring
  rw [heq] at h1
  have hmul : (2 : ℂ) * Matrix.trace (ρ₁.m * G₁.unitaryPart ρ₂.m) =
      (2 : ℂ) * Matrix.trace (ρ₁.m * G₂.unitaryPart ρ₂.m) := h1.symm.trans h2
  have hne2 : (2 : ℂ) ≠ 0 := by norm_num
  exact hdiff (mul_left_cancel₀ hne2 hmul)

theorem gksl_hs_asymmetry_separates_zeroHam_hermitianJumps {n : ℕ}
    (G₁ G₂ : LindbladGKSLGenerator n)
    (hh₁ : ∀ L ∈ G₁.jumps, L.IsHermitian)
    (h0₂ : G₂.H = 0) (hh₂ : ∀ L ∈ G₂.jumps, L.IsHermitian)
    (ρ₁ ρ₂ : MState (Fin n))
    (hasym : Matrix.trace (ρ₁.m * G₁.unitaryPart ρ₂.m) ≠ 0)
    (γ₁ γ₂ : ℝ) :
    G₁.apply γ₁ ≠ G₂.apply γ₂ := by
  apply gksl_unitary_trace_diff_separates_hermitianJumps G₁ G₂ hh₁ hh₂ ρ₁ ρ₂ _ γ₁ γ₂
  have hz : Matrix.trace (ρ₁.m * G₂.unitaryPart ρ₂.m) = 0 := by
    unfold LindbladGKSLGenerator.unitaryPart
    simp [h0₂, matrixCommutator_zero_left]
  rw [hz]
  exact hasym

assert_pure_kernel LindbladGKSLGenerator.apply_hermitian
assert_pure_kernel LindbladGKSLGenerator.apply_trace_zero
assert_pure_kernel lindbladTerm_hs_selfAdjoint
assert_pure_kernel hermitianJump_zeroHam_hs_selfAdjoint
assert_pure_kernel gksl_unitary_trace_diff_separates_hermitianJumps
assert_pure_kernel gksl_hs_asymmetry_separates_zeroHam_hermitianJumps

end

end PhysProof.Physics.Contracts.QuantumDynamics
