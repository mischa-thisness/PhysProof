import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import PhysProof.Physics.Contracts.QuantumDynamics
import PhysProof.Physics.Contracts.ScaleCovariance
import PhysProof.Physics.Contracts.ThermoScaleContract
import PhysProof.QuantumInfo.Channel
import PhysProof.Targets.NeuralControl.DuffingCert.Spec
import PhysProof.Targets.NeuralControl.RealBridge
import PhysProof.Util.AssertPureKernel

/-! Flagship Physical-Law Bridges — Qubit-2 depolarizing CP threshold (0 <= p <= 4/3), 2-qubit Ising GKSL separation from all 1-local Hermitian-jump generators, and passive Duffing CertTree non-existence. -/

set_option linter.style.longLine false
set_option genInjectivity false
set_option genSizeOfSpec false

namespace PhysProof.Physics.Contracts.FlagshipBridges

open scoped BigOperators ComplexOrder Matrix MatrixOrder
open PhysProof.Physics.Contracts.QuantumDynamics
open MatrixMap
open PhysProof.NeuralControl.KernelReplay
open PhysProof.NeuralControl.DuffingCert
open PhysProof.NeuralControl

noncomputable section

abbrev Mat4 := Matrix (Fin 4) (Fin 4) ℂ

def sigmaZZ2Q : Mat4 :=
  Matrix.of fun i j =>
    if i = j then (if i = 0 ∨ i = 3 then 1 else -1) else 0

def sigmaX2_2Q : Mat4 :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then 1 else 0

def sigmaY2_2Q : Mat4 :=
  Matrix.of fun i j =>
    if (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) then -Complex.I
    else if (i = 1 ∧ j = 0) ∨ (i = 3 ∧ j = 2) then Complex.I
    else 0

def sigmaZ1_2Q : Mat4 :=
  Matrix.of fun i j =>
    if i = j then (if i = 0 ∨ i = 1 then 1 else -1) else 0

def sigmaZ2_2Q : Mat4 :=
  Matrix.of fun i j =>
    if i = j then (if i = 0 ∨ i = 2 then 1 else -1) else 0

theorem sigmaZZ2Q_hermitian : sigmaZZ2Q.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZZ2Q]

theorem sigmaZ1_2Q_hermitian : sigmaZ1_2Q.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ1_2Q]

theorem sigmaZ2_2Q_hermitian : sigmaZ2_2Q.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sigmaZ2_2Q]

def oneLocalHam (A B : Matrix (Fin 2) (Fin 2) ℂ) : Mat4 :=
  Matrix.of fun i j =>
    A ⟨i.val / 2, by omega⟩ ⟨j.val / 2, by omega⟩ * (if i.val % 2 = j.val % 2 then 1 else 0) +
    (if i.val / 2 = j.val / 2 then 1 else 0) * B ⟨i.val % 2, by omega⟩ ⟨j.val % 2, by omega⟩

def plusPlusMat : Mat4 :=
  Matrix.of fun _ _ => (1 / 4 : ℂ)

def isingPhaseMat : Mat4 :=
  Matrix.of fun i j =>
    if (i = 0 ∨ i = 3) ∧ (j = 0 ∨ j = 3) then (1 / 4 : ℂ)
    else if (i = 1 ∨ i = 2) ∧ (j = 1 ∨ j = 2) then (1 / 4 : ℂ)
    else if (i = 0 ∨ i = 3) ∧ (j = 1 ∨ j = 2) then (-Complex.I / 4)
    else (Complex.I / 4)

def plusPlusMState : MState (Fin 4) where
  M := ⟨plusPlusMat, by ext i j; fin_cases i <;> fin_cases j <;> simp [plusPlusMat]⟩
  nonneg := HermitianMat.zero_le_iff.mpr (by
    let A : Mat4 := Matrix.of fun i _ => if i = 0 then (1 / 2 : ℂ) else 0
    have hfac : plusPlusMat = A.conjTranspose * A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [plusPlusMat, A, Matrix.mul_apply, Matrix.conjTranspose_apply] <;>
        norm_num
    change plusPlusMat.PosSemidef
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self A)
  tr := by
    change plusPlusMat.trace.re = 1
    simp [plusPlusMat, Matrix.trace, Matrix.diag]

def isingPhaseMState : MState (Fin 4) where
  M := ⟨isingPhaseMat, by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [isingPhaseMat, Complex.conj_I]⟩
  nonneg := HermitianMat.zero_le_iff.mpr (by
    let A : Mat4 := Matrix.of fun i j =>
      if i = 0 then (if j = 0 ∨ j = 3 then (1 / 2 : ℂ) else (-Complex.I / 2)) else 0
    have hfac : isingPhaseMat = A.conjTranspose * A := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [isingPhaseMat, A, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Complex.conj_I] <;>
        ring_nf <;>
        simp only [Complex.I_sq] <;>
        norm_num
    change isingPhaseMat.PosSemidef
    rw [hfac]
    exact Matrix.posSemidef_conjTranspose_mul_self A)
  tr := by
    change isingPhaseMat.trace.re = 1
    simp [isingPhaseMat, Matrix.trace, Matrix.diag, Fin.sum_univ_four]
    norm_num

def ising2QGKSL : LindbladGKSLGenerator 4 where
  H := sigmaZZ2Q
  H_hermitian := sigmaZZ2Q_hermitian
  jumps := [sigmaZ1_2Q, sigmaZ2_2Q]

theorem ising2QGKSL_jumps_hermitian : ∀ L ∈ ising2QGKSL.jumps, L.IsHermitian := by
  intro L hL
  simp only [ising2QGKSL, List.mem_cons, List.not_mem_nil, or_false] at hL
  rcases hL with rfl | rfl
  · exact sigmaZ1_2Q_hermitian
  · exact sigmaZ2_2Q_hermitian

theorem ising2QGKSL_unitary_trace_value :
    Matrix.trace (plusPlusMState.m * ising2QGKSL.unitaryPart isingPhaseMState.m) = (-1 : ℂ) := by
  change Matrix.trace (plusPlusMat * ising2QGKSL.unitaryPart isingPhaseMat) = -1
  simp [ising2QGKSL, LindbladGKSLGenerator.unitaryPart, matrixCommutator, sigmaZZ2Q,
    plusPlusMat, isingPhaseMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  ring_nf
  rw [Complex.I_sq]

theorem oneLocalHam_unitary_trace_zero (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix.trace
      (plusPlusMState.m * ((-Complex.I) • matrixCommutator (oneLocalHam A B) isingPhaseMState.m)) =
      0 := by
  change Matrix.trace
    (plusPlusMat * ((-Complex.I) • matrixCommutator (oneLocalHam A B) isingPhaseMat)) = 0
  simp [matrixCommutator, oneLocalHam, plusPlusMat, isingPhaseMat,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_four]
  ring_nf

theorem ising2Q_gksl_separates_all_oneLocal_hermitianJumps
    (G_h : LindbladGKSLGenerator 4) (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (h1loc : G_h.H = oneLocalHam A B)
    (hh : ∀ L ∈ G_h.jumps, L.IsHermitian) (γ₁ γ₂ : ℝ) :
    ising2QGKSL.apply γ₁ ≠ G_h.apply γ₂ := by
  apply gksl_unitary_trace_diff_separates_hermitianJumps ising2QGKSL G_h
    ising2QGKSL_jumps_hermitian hh plusPlusMState isingPhaseMState _ γ₁ γ₂
  rw [ising2QGKSL_unitary_trace_value]
  have hz : Matrix.trace (plusPlusMState.m * G_h.unitaryPart isingPhaseMState.m) = 0 := by
    unfold LindbladGKSLGenerator.unitaryPart
    rw [h1loc]
    exact oneLocalHam_unitary_trace_zero A B
  rw [hz]
  norm_num

theorem ising2Q_gksl_separates_all_zeroHam_hermitianJumps
    (G_h : LindbladGKSLGenerator 4) (h0 : G_h.H = 0)
    (hh : ∀ L ∈ G_h.jumps, L.IsHermitian) (γ₁ γ₂ : ℝ) :
    ising2QGKSL.apply γ₁ ≠ G_h.apply γ₂ := by
  have h1loc : G_h.H = oneLocalHam 0 0 := by
    rw [h0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [oneLocalHam]
  exact ising2Q_gksl_separates_all_oneLocal_hermitianJumps G_h 0 0 h1loc hh γ₁ γ₂

theorem sigmaZZ2Q_not_one_local :
    ¬ ∃ (A B : Matrix (Fin 2) (Fin 2) ℂ), sigmaZZ2Q = oneLocalHam A B := by
  rintro ⟨A, B, h⟩
  exact ising2Q_gksl_separates_all_oneLocal_hermitianJumps ising2QGKSL A B h
    ising2QGKSL_jumps_hermitian 0 0 rfl

def qubit2DepolarizingLinear (p : ℝ) : MatrixMap (Fin 4) (Fin 4) ℂ :=
  ((1 - 3 * p / 4 : ℝ) : ℂ) • MatrixMap.id (Fin 4) ℂ +
  ((p / 4 : ℝ) : ℂ) •
    (MatrixMap.conj sigmaX2_2Q + MatrixMap.conj sigmaY2_2Q + MatrixMap.conj sigmaZ2_2Q)

private theorem sigmaX2_sq : sigmaX2_2Q.conjTranspose * sigmaX2_2Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaX2_2Q, Matrix.mul_apply, Matrix.conjTranspose_apply]

private theorem sigmaY2_sq : sigmaY2_2Q.conjTranspose * sigmaY2_2Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaY2_2Q, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.conj_I]

private theorem sigmaZ2_sq : sigmaZ2_2Q.conjTranspose * sigmaZ2_2Q = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sigmaZ2_2Q, Matrix.mul_apply, Matrix.conjTranspose_apply]

theorem qubit2DepolarizingLinear_isTracePreserving (p : ℝ) :
    (qubit2DepolarizingLinear p).IsTracePreserving := by
  intro X
  unfold qubit2DepolarizingLinear
  simp only [LinearMap.add_apply, LinearMap.smul_apply, MatrixMap.id_apply, MatrixMap.conj_apply,
    Matrix.trace_add, Matrix.trace_smul]
  have hX : Matrix.trace (sigmaX2_2Q * X * sigmaX2_2Qᴴ) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, sigmaX2_sq, Matrix.one_mul]
  have hY : Matrix.trace (sigmaY2_2Q * X * sigmaY2_2Qᴴ) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, sigmaY2_sq, Matrix.one_mul]
  have hZ : Matrix.trace (sigmaZ2_2Q * X * sigmaZ2_2Qᴴ) = Matrix.trace X := by
    rw [Matrix.trace_mul_cycle, sigmaZ2_sq, Matrix.one_mul]
  rw [hX, hY, hZ]
  simp only [smul_eq_mul]
  push_cast
  ring

theorem qubit2DepolarizingLinear_isCompletelyPositive_iff (p : ℝ) :
    (qubit2DepolarizingLinear p).IsCompletelyPositive ↔ 0 ≤ p ∧ p ≤ 4 / 3 := by
  constructor
  · intro hcp
    have hJ : (qubit2DepolarizingLinear p).choi_matrix.PosSemidef :=
      choi_posSemidef_of_isCompletelyPositive hcp
    let v1 : Fin 4 × Fin 4 → ℂ := fun q => if q = (0, 1) then 1 else 0
    have hv1 : 0 ≤ star v1 ⬝ᵥ (qubit2DepolarizingLinear p).choi_matrix.mulVec v1 :=
      hJ.dotProduct_mulVec_nonneg v1
    have hval1 : star v1 ⬝ᵥ (qubit2DepolarizingLinear p).choi_matrix.mulVec v1 = ((p / 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v1, ite_mul, one_mul, zero_mul,
        mul_ite, mul_one, mul_zero, star_ite, star_one, star_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      change qubit2DepolarizingLinear p (Matrix.single 1 1 1) 0 0 = ((p / 2 : ℝ) : ℂ)
      simp [qubit2DepolarizingLinear, sigmaX2_2Q, sigmaY2_2Q, sigmaZ2_2Q,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four]
      ring
    rw [hval1] at hv1
    have hp0 : 0 ≤ p := by
      have hr : (0 : ℝ) ≤ p / 2 := by exact_mod_cast hv1
      linarith
    let v2 : Fin 4 × Fin 4 → ℂ := fun q => if q = (0, 0) ∨ q = (1, 1) then 1 else 0
    have hv2 : 0 ≤ star v2 ⬝ᵥ (qubit2DepolarizingLinear p).choi_matrix.mulVec v2 :=
      hJ.dotProduct_mulVec_nonneg v2
    have hval2 : star v2 ⬝ᵥ (qubit2DepolarizingLinear p).choi_matrix.mulVec v2 =
        ((4 - 3 * p : ℝ) : ℂ) := by
      have h00 : qubit2DepolarizingLinear p (Matrix.single 0 0 1) 0 0 = ((1 - p / 2 : ℝ) : ℂ) := by
        simp [qubit2DepolarizingLinear, sigmaX2_2Q, sigmaY2_2Q, sigmaZ2_2Q,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four]
        ring
      have h11 : qubit2DepolarizingLinear p (Matrix.single 1 1 1) 1 1 = ((1 - p / 2 : ℝ) : ℂ) := by
        simp [qubit2DepolarizingLinear, sigmaX2_2Q, sigmaY2_2Q, sigmaZ2_2Q,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four]
        ring
      have h01 : qubit2DepolarizingLinear p (Matrix.single 0 1 1) 0 1 = ((1 - p : ℝ) : ℂ) := by
        simp [qubit2DepolarizingLinear, sigmaX2_2Q, sigmaY2_2Q, sigmaZ2_2Q,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four]
        ring
      have h10 : qubit2DepolarizingLinear p (Matrix.single 1 0 1) 1 0 = ((1 - p : ℝ) : ℂ) := by
        simp [qubit2DepolarizingLinear, sigmaX2_2Q, sigmaY2_2Q, sigmaZ2_2Q,
          Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_four]
        ring
      have hsum : star v2 ⬝ᵥ (qubit2DepolarizingLinear p).choi_matrix.mulVec v2 =
          (qubit2DepolarizingLinear p).choi_matrix (0, 0) (0, 0) +
          (qubit2DepolarizingLinear p).choi_matrix (0, 0) (1, 1) +
          (qubit2DepolarizingLinear p).choi_matrix (1, 1) (0, 0) +
          (qubit2DepolarizingLinear p).choi_matrix (1, 1) (1, 1) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, v2, Fintype.sum_prod_type,
          Fin.sum_univ_four]
        norm_num
        ring
      rw [hsum]
      change qubit2DepolarizingLinear p (Matrix.single 0 0 1) 0 0 +
        qubit2DepolarizingLinear p (Matrix.single 0 1 1) 0 1 +
        qubit2DepolarizingLinear p (Matrix.single 1 0 1) 1 0 +
        qubit2DepolarizingLinear p (Matrix.single 1 1 1) 1 1 = ((4 - 3 * p : ℝ) : ℂ)
      rw [h00, h01, h10, h11]
      push_cast
      ring
    rw [hval2] at hv2
    have hp43 : p ≤ 4 / 3 := by
      have hr : (0 : ℝ) ≤ 4 - 3 * p := by exact_mod_cast hv2
      linarith
    exact ⟨hp0, hp43⟩
  · rintro ⟨hp0, hp43⟩
    have h1 : 0 ≤ 1 - 3 * p / 4 := by linarith
    have h2 : 0 ≤ p / 4 := by linarith
    let K : Fin 4 → Mat4
      | 0 => ((Real.sqrt (1 - 3 * p / 4) : ℝ) : ℂ) • (1 : Mat4)
      | 1 => ((Real.sqrt (p / 4) : ℝ) : ℂ) • sigmaX2_2Q
      | 2 => ((Real.sqrt (p / 4) : ℝ) : ℂ) • sigmaY2_2Q
      | 3 => ((Real.sqrt (p / 4) : ℝ) : ℂ) • sigmaZ2_2Q
    have hsq1 : ((Real.sqrt (1 - 3 * p / 4) : ℝ) : ℂ) * ((Real.sqrt (1 - 3 * p / 4) : ℝ) : ℂ) =
        ((1 - 3 * p / 4 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h1
    have hsq2 : ((Real.sqrt (p / 4) : ℝ) : ℂ) * ((Real.sqrt (p / 4) : ℝ) : ℂ) =
        ((p / 4 : ℝ) : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt h2
    have heq : qubit2DepolarizingLinear p = of_kraus K K := by
      ext X i j
      simp only [qubit2DepolarizingLinear, of_kraus_apply, Fin.sum_univ_four, K,
        LinearMap.add_apply, LinearMap.smul_apply, MatrixMap.id_apply, MatrixMap.conj_apply,
        Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
        Complex.star_def, Complex.conj_ofReal, hsq1, hsq2,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [heq]
    exact of_kraus_isCompletelyPositive K

theorem qubit2DepolarizingLinear_cp_threshold_and_tp (p : ℝ) :
    (qubit2DepolarizingLinear p).IsTracePreserving ∧
    ((qubit2DepolarizingLinear p).IsCompletelyPositive ↔ 0 ≤ p ∧ p ≤ 4 / 3) :=
  ⟨qubit2DepolarizingLinear_isTracePreserving p,
    qubit2DepolarizingLinear_isCompletelyPositive_iff p⟩

def duffingPassivePassingPath : List SplitStep :=
  [
    .xRight 589824,
    .xLeft 655360,
    .vRight 720896,
    .vLeft 786432
  ]

theorem duffingPassive_ballInDomain : checkBallInDomain duffingPassiveSpec = true := by
  decide

theorem duffingPassive_passingLeaf :
    checkLeafPath duffingPassiveSpec duffingPassivePassingPath = true := by
  decide

theorem duffingPassive_no_certTree (t : CertTree) :
    checkCertTree duffingPassiveSpec duffingPassiveSpec.domain t = false := by
  by_contra h
  have htrue : checkCertTree duffingPassiveSpec duffingPassiveSpec.domain t = true := by
    cases hc : checkCertTree duffingPassiveSpec duffingPassiveSpec.domain t with
    | false => exact False.elim (h hc)
    | true => rfl
  have hdom : MemBox2 duffingPassiveSpec.domain (1 / 4 : ℝ) (-7 / 8 : ℝ) := by
    simp [MemBox2, MemBox1, toReal, duffingPassiveSpec, duffingSpec, qScale]
    norm_num
  have hsound := checkCertTree_sound duffingPassiveSpec duffingPassiveSpec.domain t htrue hdom
  rcases hsound with hball | hout | ⟨hdec, _, _⟩
  · have hx := hball.1.2
    simp [toReal, duffingPassiveSpec, duffingSpec, qScale] at hx
    norm_num at hx
  · simp [lyapFn, evalHybridLyapReal, evalQuadLyapReal, toReal,
      duffingPassiveSpec, duffingSpec, qScale] at hout
    norm_num at hout
  · have hctrl : closedLoopControl duffingPassiveSpec (1 / 4 : ℝ) (-7 / 8 : ℝ) = 0 := by
      simp [closedLoopControl, duffingPassiveSpec, evalMLPReal, evalHiddenReal, evalDotReal,
        zeroMLP, clampReal, toReal, duffingSpec, qScale]
      norm_num
    unfold closedLoopStep at hdec
    rw [hctrl] at hdec
    simp only [lyapFn, evalHybridLyapReal, evalQuadLyapReal,
      duffingZOHStepReal, duffingGradVReal, toReal, duffingPassiveSpec, duffingSpec, qScale] at hdec
    norm_num at hdec

theorem duffing_sampled_leaf_insufficient_for_certTree :
    checkBallInDomain duffingPassiveSpec = true ∧
    checkLeafPath duffingPassiveSpec duffingPassivePassingPath = true ∧
    ∀ t : CertTree, checkCertTree duffingPassiveSpec duffingPassiveSpec.domain t = false :=
  ⟨duffingPassive_ballInDomain, duffingPassive_passingLeaf, duffingPassive_no_certTree⟩

assert_pure_kernel ising2Q_gksl_separates_all_oneLocal_hermitianJumps
assert_pure_kernel ising2Q_gksl_separates_all_zeroHam_hermitianJumps
assert_pure_kernel sigmaZZ2Q_not_one_local
assert_pure_kernel qubit2DepolarizingLinear_isTracePreserving
assert_pure_kernel qubit2DepolarizingLinear_isCompletelyPositive_iff
assert_pure_kernel qubit2DepolarizingLinear_cp_threshold_and_tp
assert_pure_kernel duffingPassive_ballInDomain
assert_pure_kernel duffingPassive_passingLeaf
assert_pure_kernel duffingPassive_no_certTree
assert_pure_kernel duffing_sampled_leaf_insufficient_for_certTree

end

end PhysProof.Physics.Contracts.FlagshipBridges
