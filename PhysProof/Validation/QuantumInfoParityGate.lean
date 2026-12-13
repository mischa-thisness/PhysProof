import PhysProof.QuantumInfo.Entanglement
import PhysProof.QuantumInfo.POVM
import PhysProof.QuantumInfo.Qubit
import PhysProof.QuantumInfo.TraceDistance
import PhysProof.Util.AssertPureKernel

/-! QuantumInfo Parity Gate — Pure-kernel axiom and non-vacuity gate for QuantumInfo. -/

assert_pure_kernel Sᵥₙ_strong_subadditivity
assert_pure_kernel Sᵥₙ_subadditivity
assert_pure_kernel Sᵥₙ_triangle_ineq_one_way
assert_pure_kernel qMutualInfo_strong_subadditivity
assert_pure_kernel qcmi_nonneg
assert_pure_kernel Sᵥₙ_continuous
assert_pure_kernel CPTPMap.CPTP_of_choi_PSD_Tr
assert_pure_kernel MatrixMap.exists_kraus
assert_pure_kernel qRelativeEnt_joint_convexity
assert_pure_kernel qRelativeEnt_joint_convexity_finset
assert_pure_kernel qRelativeEnt_DPI
assert_pure_kernel sandwichedRenyiEntropy_DPI
assert_pure_kernel sandwichedRenyiEntropy_DPI_ax
assert_pure_kernel Ket.MES_isEntangled
assert_pure_kernel MState.pure_separable_iff_IsProd
assert_pure_kernel MState.pure_separable_iff_traceLeft_pure
assert_pure_kernel traceDistance_eq_zero_iff

namespace PhysProof.Validation.QuantumInfoParityGate

open scoped Matrix

theorem qubit_sandwichedRenyi_DPI_two_nonvacuous :
    sandwichedRenyiEntropy (2 : ℝ) ((CPTPMap.id (dIn := Fin 2)) (MState.uniform : MState (Fin 2)))
      ((CPTPMap.id (dIn := Fin 2)) (MState.uniform : MState (Fin 2))) ≤
    sandwichedRenyiEntropy (2 : ℝ) (MState.uniform : MState (Fin 2))
      (MState.uniform : MState (Fin 2)) :=
  sandwichedRenyiEntropy_DPI (by norm_num) (CPTPMap.id (dIn := Fin 2)) MState.uniform MState.uniform

theorem qubit_sandwichedRenyi_DPI_half_nonvacuous :
    sandwichedRenyiEntropy (1 / 2 : ℝ)
      ((CPTPMap.id (dIn := Fin 2)) (MState.uniform : MState (Fin 2)))
      ((CPTPMap.id (dIn := Fin 2)) (MState.pure (Ket.basis 0))) ≤
    sandwichedRenyiEntropy (1 / 2 : ℝ) (MState.uniform : MState (Fin 2))
      (MState.pure (Ket.basis 0)) :=
  sandwichedRenyiEntropy_DPI (by norm_num) (CPTPMap.id (dIn := Fin 2))
    MState.uniform (MState.pure (Ket.basis 0))

theorem qubit_sandwichedRenyi_half_nondominated_eq_log_two :
    sandwichedRenyiEntropy (1 / 2 : ℝ) (MState.uniform : MState (Fin 2))
      (MState.pure (Ket.basis 0)) = ENNReal.ofReal (Real.log 2) := by
  have hQ : sandwichedRenyiQ (1 / 2 : ℝ) (MState.uniform : MState (Fin 2)).M
      (MState.pure (Ket.basis 0)).M = (1 / 2 : ℝ) ^ (1 / 2 : ℝ) := by
    have hσ : (MState.pure (Ket.basis (0 : Fin 2))).M =
        HermitianMat.diagonal ℂ (fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0) := by
      apply HermitianMat.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [MState.pure_apply, Ket.basis, Ket.apply, HermitianMat.diagonal_mat]
    have hρ : (MState.uniform : MState (Fin 2)).M =
        HermitianMat.diagonal ℂ (fun _ : Fin 2 => (1 / 2 : ℝ)) := by
      apply HermitianMat.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
          ProbDistribution.uniform_def]
    have hr : (1 - (1 / 2 : ℝ)) / (2 * (1 / 2 : ℝ)) = 1 / 2 := by norm_num
    unfold sandwichedRenyiQ
    rw [hr, hσ, hρ, HermitianMat.rpow_def, HermitianMat.rpow_def, HermitianMat.cfc_diagonal]
    have hconj : (HermitianMat.diagonal ℂ (fun _ : Fin 2 => (1 / 2 : ℝ))).conj
        (HermitianMat.diagonal ℂ
          ((fun x : ℝ => x ^ (1 / 2 : ℝ)) ∘ fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0)).mat =
        HermitianMat.diagonal ℂ (fun i : Fin 2 => if i = 0 then (1 / 2 : ℝ) else 0) := by
      apply HermitianMat.ext
      rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat,
        HermitianMat.diagonal_mat]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Matrix.diagonal_apply]
    rw [hconj, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
    simp [Fin.sum_univ_two]
  have hQ_pos : 0 < sandwichedRenyiQ (1 / 2 : ℝ) (MState.uniform : MState (Fin 2)).M
      (MState.pure (Ket.basis 0)).M := by
    rw [hQ]
    exact Real.rpow_pos_of_pos (by norm_num) _
  unfold sandwichedRenyiEntropy
  have hne : (1 / 2 : ℝ) ≠ 1 := by norm_num
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  simp only [hne, hlt, hQ_pos, ↓reduceIte]
  rw [hQ]
  congr 1
  rw [Real.log_rpow (by norm_num), show Real.log (1 / 2 : ℝ) = -Real.log 2 by rw [one_div, Real.log_inv]]
  ring

theorem qubit_bell_entangled_nonvacuous :
    ¬ (MState.pure (Ket.MES (Fin 2))).IsSeparable := by
  rw [MState.pure_separable_iff_IsProd]
  exact Ket.MES_isEntangled

theorem qubit_id_kraus_nonvacuous :
    ∃ K : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
      (CPTPMap.id (dIn := Fin 2)).map = MatrixMap.of_kraus K K :=
  MatrixMap.exists_kraus (CPTPMap.id (dIn := Fin 2)).map (CPTPMap.id (dIn := Fin 2)).cp

theorem qubit_ssa_nonvacuous :
    let ρ : MState (Fin 2 × Fin 2 × Fin 2) := MState.uniform
    Sᵥₙ ρ + Sᵥₙ ρ.traceLeft.traceRight ≤ Sᵥₙ ρ.assoc'.traceRight + Sᵥₙ ρ.traceLeft :=
  Sᵥₙ_strong_subadditivity MState.uniform

assert_pure_kernel qubit_sandwichedRenyi_DPI_two_nonvacuous
assert_pure_kernel qubit_sandwichedRenyi_DPI_half_nonvacuous
assert_pure_kernel qubit_sandwichedRenyi_half_nondominated_eq_log_two
assert_pure_kernel qubit_bell_entangled_nonvacuous
assert_pure_kernel qubit_id_kraus_nonvacuous
assert_pure_kernel qubit_ssa_nonvacuous

end PhysProof.Validation.QuantumInfoParityGate
