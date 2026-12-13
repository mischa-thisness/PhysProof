import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastInformationLoss
import PhysProof.QuantumInfo.Channel
import PhysProof.Util.AssertPureKernel

/-! Quantum Landauer bound from unitary system-bath dynamics — Finite-dimensional quantum Reeb-Wolf identity. A system state rho starts uncorrelated with a bath state gamma. -/

set_option linter.style.longLine false

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder

namespace PhysProof.QuantumLandauerErasure

open PhysProof.QuantumDarwinism

theorem Sᵥₙ_U_conj {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (U : 𝐔[d]) :
    Sᵥₙ (ρ.U_conj U) = Sᵥₙ ρ := by
  rw [Sᵥₙ, Sᵥₙ, MState.U_conj_spectrum_eq]

variable {dS dB : Type*} [Fintype dS] [DecidableEq dS] [Fintype dB] [DecidableEq dB]

def finalState (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB) : MState (dS × dB) :=
  (ρ ⊗ᴹ γ).U_conj U

theorem Sᵥₙ_finalState (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB) :
    Sᵥₙ (finalState U ρ γ) = Sᵥₙ ρ + Sᵥₙ γ := by
  rw [finalState, Sᵥₙ_U_conj, SpectrumBroadcastInformationLoss.entropy_product]

theorem quantum_reeb_wolf_identity (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB) :
    ⟪(finalState U ρ γ).traceLeft.M - γ.M, -γ.M.log⟫ =
      (Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight) + qMutualInfo (finalState U ρ γ) +
        ⟪(finalState U ρ γ).traceLeft.M,
          (finalState U ρ γ).traceLeft.M.log - γ.M.log⟫ := by
  have hS := Sᵥₙ_finalState U ρ γ
  set σ := (finalState U ρ γ).traceLeft with hσ
  have h1 : Sᵥₙ σ = -⟪σ.M, σ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  have h2 : Sᵥₙ γ = -⟪γ.M, γ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  simp only [qMutualInfo]
  rw [← hσ, hS, HermitianMat.inner_sub_right, HermitianMat.inner_sub_left,
    HermitianMat.inner_neg_right, HermitianMat.inner_neg_right]
  linarith

theorem quantum_landauer_bound_of_support (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB)
    (h : γ.M.ker ≤ (finalState U ρ γ).traceLeft.M.ker) :
    Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight ≤
      ⟪(finalState U ρ γ).traceLeft.M - γ.M, -γ.M.log⟫ := by
  rw [quantum_reeb_wolf_identity]
  have hI := SpectrumBroadcastQuantumCriterion.mutualInfo_nonneg (finalState U ρ γ)
  have hD := SpectrumBroadcastQuantumCriterion.relative_inner_nonneg _ γ h
  linarith

theorem quantum_landauer_bound (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB)
    (hγ : γ.M.ker = ⊥) :
    Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight ≤
      ⟪(finalState U ρ γ).traceLeft.M - γ.M, -γ.M.log⟫ :=
  quantum_landauer_bound_of_support U ρ γ (by rw [hγ]; exact bot_le)

theorem quantum_reeb_wolf_identity_umegaki (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB)
    (hγ : γ.M.ker = ⊥) :
    ⟪(finalState U ρ γ).traceLeft.M - γ.M, -γ.M.log⟫ =
      (Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight) + qMutualInfo (finalState U ρ γ) +
        (SpectrumBroadcastQuantumCriterion.umegakiEntropy (finalState U ρ γ).traceLeft γ).toReal := by
  rw [SpectrumBroadcastQuantumCriterion.umegakiEntropy_toReal _ _ (by rw [hγ]; exact bot_le),
    quantum_reeb_wolf_identity]

def partitionFunction (β : ℝ) (H : HermitianMat dB ℂ) : ℝ :=
  ((-β) • H).exp.trace

theorem partitionFunction_pos [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) :
    0 < partitionFunction β H :=
  HermitianMat.trace_pos (HermitianMat.exp_pos _)

def gibbsState [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) : MState dB where
  M := (partitionFunction β H)⁻¹ • ((-β) • H).exp
  nonneg := smul_nonneg (inv_nonneg.mpr (partitionFunction_pos β H).le)
    (HermitianMat.exp_nonneg _)
  tr := by
    rw [HermitianMat.trace_smul]
    exact inv_mul_cancel₀ (partitionFunction_pos β H).ne'

theorem log_exp_eq_self (A : HermitianMat dB ℂ) : A.exp.log = A := by
  rw [HermitianMat.exp, HermitianMat.log, HermitianMat.cfc_comp]
  have : (Real.log ∘ Real.exp) = id := by funext x; simp
  rw [this, HermitianMat.cfc_id]

theorem log_gibbsState [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) :
    (gibbsState β H).M.log = (-Real.log (partitionFunction β H)) • 1 + (-β) • H := by
  change ((partitionFunction β H)⁻¹ • ((-β) • H).exp).log = _
  rw [HermitianMat.log_smul (inv_ne_zero (partitionFunction_pos β H).ne'),
    log_exp_eq_self, Real.log_inv]

theorem gibbsState_ker [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) :
    (gibbsState β H).M.ker = ⊥ := by
  have : (gibbsState β H).M.NonSingular := by
    change ((partitionFunction β H)⁻¹ • ((-β) • H).exp).NonSingular
    exact HermitianMat.nonSingular_smul
      (isUnit_iff_ne_zero.mpr (inv_ne_zero (partitionFunction_pos β H).ne'))
  exact HermitianMat.nonSingular_iff_ker_bot.mp this

theorem gibbs_log_flux [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) (σ : MState dB) :
    ⟪σ.M - (gibbsState β H).M, -(gibbsState β H).M.log⟫ =
      β * (σ.exp_val H - (gibbsState β H).exp_val H) := by
  rw [log_gibbsState]
  simp only [MState.exp_val, neg_add, neg_smul, neg_neg, HermitianMat.inner_add_right,
    HermitianMat.inner_smul_right, HermitianMat.inner_one, HermitianMat.inner_sub_right,
    HermitianMat.trace_sub, MState.tr]
  ring

def bathHeat (H : HermitianMat dB ℂ) (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB) : ℝ :=
  (finalState U ρ γ).traceLeft.exp_val H - γ.exp_val H

theorem quantum_reeb_wolf_heat_identity [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[dS × dB]) (ρ : MState dS) :
    β * bathHeat H U ρ (gibbsState β H) =
      (Sᵥₙ ρ - Sᵥₙ (finalState U ρ (gibbsState β H)).traceRight) +
        qMutualInfo (finalState U ρ (gibbsState β H)) +
        ⟪(finalState U ρ (gibbsState β H)).traceLeft.M,
          (finalState U ρ (gibbsState β H)).traceLeft.M.log - (gibbsState β H).M.log⟫ := by
  rw [bathHeat, ← gibbs_log_flux, quantum_reeb_wolf_identity]

theorem quantum_landauer_heat_bound [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[dS × dB]) (ρ : MState dS) :
    Sᵥₙ ρ - Sᵥₙ (finalState U ρ (gibbsState β H)).traceRight ≤
      β * bathHeat H U ρ (gibbsState β H) := by
  rw [bathHeat, ← gibbs_log_flux]
  exact quantum_landauer_bound U ρ _ (gibbsState_ker β H)

theorem quantum_landauer_heat_bound_of_pos [Nonempty dB] {β : ℝ} (hβ : 0 < β)
    (H : HermitianMat dB ℂ) (U : 𝐔[dS × dB]) (ρ : MState dS) :
    (Sᵥₙ ρ - Sᵥₙ (finalState U ρ (gibbsState β H)).traceRight) / β ≤
      bathHeat H U ρ (gibbsState β H) := by
  rw [div_le_iff₀ hβ, mul_comm]
  exact quantum_landauer_heat_bound β H U ρ

section uniformGap

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem uniform_M_eq [Nonempty d] :
    (MState.uniform : MState d).M =
      ((Finset.univ.card (α := d) : ℝ)⁻¹) • (1 : HermitianMat d ℂ) := by
  apply HermitianMat.ext
  rw [MState.uniform, MState.coe_ofClassical, HermitianMat.mat_smul, HermitianMat.mat_one,
    HermitianMat.diagonal_mat]
  ext i j
  by_cases h : i = j
  · subst h
    simp [ProbDistribution.uniform_def]
  · simp [h]

omit [DecidableEq d] in
theorem card_univ_pos [Nonempty d] : (0 : ℝ) < (Finset.univ.card (α := d) : ℝ) := by
  exact_mod_cast Finset.Nonempty.card_pos Finset.univ_nonempty

theorem uniform_ker [Nonempty d] : (MState.uniform : MState d).M.ker = ⊥ := by
  have _ : (1 : HermitianMat d ℂ).NonSingular := by
    rw [HermitianMat.nonSingular_iff_det_ne_zero]
    simp
  have : (MState.uniform : MState d).M.NonSingular := by
    rw [uniform_M_eq]
    exact HermitianMat.nonSingular_smul (isUnit_iff_ne_zero.mpr (inv_ne_zero card_univ_pos.ne'))
  exact HermitianMat.nonSingular_iff_ker_bot.mp this

theorem log_uniform [Nonempty d] :
    (MState.uniform : MState d).M.log = (-Real.log (Finset.univ.card (α := d) : ℝ)) • 1 := by
  have _ : (1 : HermitianMat d ℂ).NonSingular := by
    rw [HermitianMat.nonSingular_iff_det_ne_zero]
    simp
  rw [uniform_M_eq, HermitianMat.log_smul (inv_ne_zero card_univ_pos.ne'), HermitianMat.log_one,
    add_zero, Real.log_inv]

theorem relative_trace_uniform [Nonempty d] (γ : MState d) :
    ⟪γ.M, γ.M.log - (MState.uniform : MState d).M.log⟫ =
      Real.log (Finset.univ.card (α := d) : ℝ) - Sᵥₙ γ := by
  rw [log_uniform, HermitianMat.inner_sub_left, HermitianMat.inner_smul_right,
    HermitianMat.inner_one, MState.tr, Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  ring

theorem Sᵥₙ_lt_log_card_of_ne_uniform [Nonempty d] (γ : MState d) (h : γ ≠ MState.uniform) :
    Sᵥₙ γ < Real.log (Finset.univ.card (α := d) : ℝ) := by
  have hk : (MState.uniform : MState d).M.ker ≤ γ.M.ker := by rw [uniform_ker]; exact bot_le
  have h0 := SpectrumBroadcastQuantumCriterion.relative_inner_nonneg γ _ hk
  have hne : ⟪γ.M, γ.M.log - (MState.uniform : MState d).M.log⟫ ≠ 0 := fun hz =>
    h ((SpectrumBroadcastQuantumCriterion.relative_inner_eq_zero_iff γ _ hk).mp hz)
  rw [relative_trace_uniform] at h0 hne
  have := lt_of_le_of_ne h0 (Ne.symm hne)
  linarith

end uniformGap

theorem Sᵥₙ_uniform_qubit : Sᵥₙ (MState.uniform : MState (Fin 2)) = Real.log 2 := by
  rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ, Fintype.card_fin]
  norm_num

theorem quantum_landauer_qubit [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) :
    Real.log 2 - Sᵥₙ (finalState U MState.uniform (gibbsState β H)).traceRight ≤
      β * bathHeat H U MState.uniform (gibbsState β H) := by
  rw [← Sᵥₙ_uniform_qubit]
  exact quantum_landauer_heat_bound β H U _

def permUnitary {d : Type*} [Fintype d] [DecidableEq d] (σ : Equiv.Perm d) : 𝐔[d] :=
  ⟨σ.permMatrix ℂ, σ.permMatrix_mem_unitaryGroup⟩

theorem U_conj_permUnitary {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d)
    (σ : Equiv.Perm d) : ρ.U_conj (permUnitary σ) = ρ.relabel σ := by
  apply MState.ext_m
  change σ.permMatrix ℂ * ρ.m * (σ.permMatrix ℂ)ᴴ = ρ.m.submatrix σ σ
  rw [Matrix.conjTranspose_permMatrix]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, Matrix.submatrix_submatrix]
  rfl

def swapUnitary (d : Type*) [Fintype d] [DecidableEq d] : 𝐔[d × d] :=
  permUnitary (Equiv.prodComm d d)

theorem finalState_swap {d : Type*} [Fintype d] [DecidableEq d] (ρ γ : MState d) :
    finalState (swapUnitary d) ρ γ = (ρ ⊗ᴹ γ).SWAP := by
  rw [finalState, swapUnitary, U_conj_permUnitary]
  rfl

theorem swap_traceRight {d : Type*} [Fintype d] [DecidableEq d] (ρ γ : MState d) :
    (finalState (swapUnitary d) ρ γ).traceRight = γ := by
  rw [finalState_swap, MState.traceRight_SWAP, MState.traceLeft_prod_eq]

theorem swap_traceLeft {d : Type*} [Fintype d] [DecidableEq d] (ρ γ : MState d) :
    (finalState (swapUnitary d) ρ γ).traceLeft = ρ := by
  rw [finalState_swap, MState.traceLeft_SWAP, MState.traceRight_prod_eq]

def qubitHamiltonian : HermitianMat (Fin 2) ℂ := HermitianMat.diagonal ℂ ![0, 1]

theorem gibbs_qubit_M (β : ℝ) :
    (gibbsState β qubitHamiltonian).M = HermitianMat.diagonal ℂ
      (fun i => (partitionFunction β qubitHamiltonian)⁻¹ * Real.exp (-β * ![(0 : ℝ), 1] i)) := by
  change ((partitionFunction β qubitHamiltonian)⁻¹ • ((-β) • qubitHamiltonian).exp) = _
  have hsmul : (-β) • qubitHamiltonian =
      HermitianMat.diagonal ℂ (fun i => -β * ![(0 : ℝ), 1] i) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_smul, qubitHamiltonian, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [hsmul, HermitianMat.exp, HermitianMat.cfc_diagonal]
  apply HermitianMat.ext
  rw [HermitianMat.mat_smul, HermitianMat.diagonal_mat, HermitianMat.diagonal_mat]
  ext i j
  by_cases h : i = j
  · subst h; simp
  · simp [h]

theorem gibbs_qubit_ne_uniform {β : ℝ} (hβ : β ≠ 0) :
    gibbsState β qubitHamiltonian ≠ MState.uniform := by
  intro h
  have hM := congrArg MState.M h
  rw [gibbs_qubit_M, MState.uniform, MState.coe_ofClassical] at hM
  have h0 := congrArg (fun A : HermitianMat (Fin 2) ℂ => A.mat 0 0) hM
  have h1 := congrArg (fun A : HermitianMat (Fin 2) ℂ => A.mat 1 1) hM
  simp only [HermitianMat.diagonal_mat, Matrix.diagonal_apply_eq,
    ProbDistribution.uniform_def] at h0 h1
  have hZ := inv_ne_zero (partitionFunction_pos β qubitHamiltonian).ne'
  have he : Real.exp (-β * ![(0 : ℝ), 1] 1) = Real.exp (-β * ![(0 : ℝ), 1] 0) :=
    mul_left_cancel₀ hZ (by exact_mod_cast h1.trans h0.symm)
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, mul_one, Real.exp_zero,
    Real.exp_eq_one_iff, neg_eq_zero] at he
  exact hβ he

theorem swap_gibbs_qubit_strict_drop {β : ℝ} (hβ : β ≠ 0) :
    0 < Sᵥₙ (MState.uniform : MState (Fin 2)) -
      Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
        (gibbsState β qubitHamiltonian)).traceRight := by
  rw [swap_traceRight, Sᵥₙ_uniform_qubit]
  have := Sᵥₙ_lt_log_card_of_ne_uniform _ (gibbs_qubit_ne_uniform hβ)
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat] at this
  linarith

theorem swap_gibbs_qubit_heat_pos {β : ℝ} (hβ : 0 < β) :
    0 < bathHeat qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
      (gibbsState β qubitHamiltonian) := by
  have h1 := swap_gibbs_qubit_strict_drop hβ.ne'
  have h2 := quantum_landauer_heat_bound β qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
  generalize bathHeat qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
      (gibbsState β qubitHamiltonian) = Q at h2 ⊢
  generalize Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
      (gibbsState β qubitHamiltonian)).traceRight = S at h1 h2
  exact pos_of_mul_pos_right (lt_of_lt_of_le h1 h2) hβ.le

theorem swap_gibbs_qubit_bound_strict {β : ℝ} (hβ : β ≠ 0) :
    Sᵥₙ (MState.uniform : MState (Fin 2)) -
        Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
          (gibbsState β qubitHamiltonian)).traceRight <
      β * bathHeat qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
        (gibbsState β qubitHamiltonian) := by
  rw [quantum_reeb_wolf_heat_identity]
  set γ := gibbsState β qubitHamiltonian with hγ
  have hL := swap_traceLeft (MState.uniform : MState (Fin 2)) γ
  have hR := swap_traceRight (MState.uniform : MState (Fin 2)) γ
  have hI : qMutualInfo (finalState (swapUnitary (Fin 2)) MState.uniform γ) = 0 := by
    rw [qMutualInfo, hL, hR, Sᵥₙ_finalState]
    ring
  have hk : γ.M.ker ≤ (MState.uniform : MState (Fin 2)).M.ker := by
    rw [hγ, gibbsState_ker]
    exact bot_le
  have hD0 := SpectrumBroadcastQuantumCriterion.relative_inner_nonneg MState.uniform γ hk
  have hDne : ⟪(MState.uniform : MState (Fin 2)).M,
      (MState.uniform : MState (Fin 2)).M.log - γ.M.log⟫ ≠ 0 := fun hz =>
    gibbs_qubit_ne_uniform hβ
      ((SpectrumBroadcastQuantumCriterion.relative_inner_eq_zero_iff _ _ hk).mp hz).symm
  rw [hI, hL]
  have := lt_of_le_of_ne hD0 (Ne.symm hDne)
  linarith

def pureBath : MState (Fin 2) := MState.ofClassical (ProbDistribution.constant 0)

theorem log_pureBath : pureBath.M.log = 0 := by
  rw [pureBath, MState.coe_ofClassical, HermitianMat.log, HermitianMat.cfc_diagonal]
  convert HermitianMat.diagonal_zero (n := Fin 2)
  funext i
  fin_cases i <;> simp

theorem Sᵥₙ_pureBath : Sᵥₙ pureBath = 0 := by
  rw [pureBath, Sᵥₙ_ofClassical, Hₛ_constant_eq_zero]

theorem pureBath_not_full_rank : pureBath.M.ker ≠ ⊥ := by
  intro h
  have hdet := (HermitianMat.nonSingular_iff_det_ne_zero).mp
    ((HermitianMat.nonSingular_iff_ker_bot).mpr h)
  apply hdet
  rw [pureBath, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.det_diagonal,
    Fin.prod_univ_two]
  simp

theorem pureBath_ne_gibbsState (β : ℝ) (H : HermitianMat (Fin 2) ℂ) :
    pureBath ≠ gibbsState β H := by
  intro h
  exact pureBath_not_full_rank (h ▸ gibbsState_ker β H)

theorem pure_bath_violates_bound :
    ⟪(finalState (swapUnitary (Fin 2)) MState.uniform pureBath).traceLeft.M - pureBath.M,
        -pureBath.M.log⟫ <
      Sᵥₙ (MState.uniform : MState (Fin 2)) -
        Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform pureBath).traceRight := by
  rw [log_pureBath, neg_zero, HermitianMat.inner_zero_right, swap_traceRight, Sᵥₙ_pureBath,
    Sᵥₙ_uniform_qubit, sub_zero]
  exact Real.log_pos one_lt_two

theorem bound_needs_support_hypothesis :
    ¬ ∀ (U : 𝐔[Fin 2 × Fin 2]) (ρ γ : MState (Fin 2)),
      Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight ≤
        ⟪(finalState U ρ γ).traceLeft.M - γ.M, -γ.M.log⟫ := by
  intro h
  exact absurd (h (swapUnitary (Fin 2)) MState.uniform pureBath)
    (not_le.mpr pure_bath_violates_bound)

theorem pure_bath_violates_heat_bound (β : ℝ) :
    β * bathHeat 0 (swapUnitary (Fin 2)) MState.uniform pureBath <
      Sᵥₙ (MState.uniform : MState (Fin 2)) -
        Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform pureBath).traceRight := by
  rw [bathHeat, MState.exp_val_zero, MState.exp_val_zero, sub_zero, mul_zero, swap_traceRight,
    Sᵥₙ_pureBath, Sᵥₙ_uniform_qubit, sub_zero]
  exact Real.log_pos one_lt_two

theorem heat_bound_needs_gibbs_bath :
    ¬ ∀ (β : ℝ) (H : HermitianMat (Fin 2) ℂ) (U : 𝐔[Fin 2 × Fin 2]) (ρ γ : MState (Fin 2)),
      Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight ≤ β * bathHeat H U ρ γ := by
  intro h
  exact absurd (h 1 0 (swapUnitary (Fin 2)) MState.uniform pureBath)
    (not_le.mpr (pure_bath_violates_heat_bound 1))

theorem pure_bath_swap_terms :
    let ρ' := finalState (swapUnitary (Fin 2)) MState.uniform pureBath
    ⟪ρ'.traceLeft.M - pureBath.M, -pureBath.M.log⟫ = 0 ∧
    Sᵥₙ (MState.uniform : MState (Fin 2)) - Sᵥₙ ρ'.traceRight = Real.log 2 ∧
    qMutualInfo ρ' = 0 ∧
    ⟪ρ'.traceLeft.M, ρ'.traceLeft.M.log - pureBath.M.log⟫ = -Real.log 2 := by
  intro ρ'
  have hL : ρ'.traceLeft = MState.uniform := swap_traceLeft _ _
  have hR : ρ'.traceRight = pureBath := swap_traceRight _ _
  have hS : Sᵥₙ ρ' = Sᵥₙ (MState.uniform : MState (Fin 2)) + Sᵥₙ pureBath :=
    Sᵥₙ_finalState _ _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [log_pureBath, neg_zero, HermitianMat.inner_zero_right]
  · rw [hR, Sᵥₙ_pureBath, Sᵥₙ_uniform_qubit, sub_zero]
  · rw [qMutualInfo, hL, hR, hS]
    ring
  · rw [hL, log_pureBath, sub_zero, HermitianMat.inner_comm, ← neg_neg ⟪_, _⟫,
      ← Sᵥₙ_eq_neg_trace_log, Sᵥₙ_uniform_qubit]

theorem uniform_qubit_m :
    (MState.uniform : MState (Fin 2)).m = Matrix.diagonal (fun _ => (1 / 2 : ℂ)) := by
  change Matrix.diagonal (fun x => ((ProbDistribution.uniform x : ℝ) : ℂ)) = _
  congr 1
  funext x
  simp [ProbDistribution.uniform_def]

theorem pureBath_m : pureBath.m = Matrix.diagonal (fun x => if x = 0 then (1 : ℂ) else 0) := by
  change Matrix.diagonal (fun x => ((ProbDistribution.constant (0 : Fin 2) x : ℝ) : ℂ)) = _
  congr 1
  funext x
  fin_cases x <;> simp

def cnotPerm : Equiv.Perm (Fin 2 × Fin 2) := Equiv.swap (1, 0) (1, 1)

def cnotUnitary : 𝐔[Fin 2 × Fin 2] := permUnitary cnotPerm

theorem cnot_traceLeft :
    (finalState cnotUnitary MState.uniform pureBath).traceLeft = MState.uniform := by
  rw [finalState, cnotUnitary, U_conj_permUnitary]
  apply MState.ext_m
  ext i j
  change (∑ a, ((MState.uniform ⊗ᴹ pureBath).relabel cnotPerm).m (a, i) (a, j)) =
    (MState.uniform : MState (Fin 2)).m i j
  simp only [MState.relabel_m, Matrix.submatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [cnotPerm, Equiv.swap_apply_def, uniform_qubit_m, pureBath_m]

theorem cnot_traceRight :
    (finalState cnotUnitary MState.uniform pureBath).traceRight = MState.uniform := by
  rw [finalState, cnotUnitary, U_conj_permUnitary]
  apply MState.ext_m
  ext i j
  change (∑ a, ((MState.uniform ⊗ᴹ pureBath).relabel cnotPerm).m (i, a) (j, a)) =
    (MState.uniform : MState (Fin 2)).m i j
  simp only [MState.relabel_m, Matrix.submatrix_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    simp [cnotPerm, Equiv.swap_apply_def, uniform_qubit_m, pureBath_m]

theorem cnot_mutualInfo :
    qMutualInfo (finalState cnotUnitary MState.uniform pureBath) = Real.log 2 := by
  rw [qMutualInfo, cnot_traceLeft, cnot_traceRight, Sᵥₙ_finalState, Sᵥₙ_pureBath,
    Sᵥₙ_uniform_qubit]
  ring

theorem identity_needs_mutualInfo_term :
    ¬ ∀ (U : 𝐔[Fin 2 × Fin 2]) (ρ γ : MState (Fin 2)),
      ⟪(finalState U ρ γ).traceLeft.M - γ.M, -γ.M.log⟫ =
        (Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight) +
          ⟪(finalState U ρ γ).traceLeft.M, (finalState U ρ γ).traceLeft.M.log - γ.M.log⟫ := by
  intro h
  have h1 := h cnotUnitary MState.uniform pureBath
  rw [cnot_traceLeft, cnot_traceRight, log_pureBath, neg_zero, HermitianMat.inner_zero_right,
    sub_zero, sub_self, zero_add, HermitianMat.inner_comm, ← neg_neg ⟪_, _⟫,
    ← Sᵥₙ_eq_neg_trace_log, Sᵥₙ_uniform_qubit] at h1
  have := Real.log_pos one_lt_two
  linarith

theorem heat_bound_flip_fails {β : ℝ} (hβ : β ≠ 0) :
    ¬ (β * bathHeat qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
          (gibbsState β qubitHamiltonian) ≤
        Sᵥₙ (MState.uniform : MState (Fin 2)) -
          Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
            (gibbsState β qubitHamiltonian)).traceRight) := by
  rw [not_le, quantum_reeb_wolf_heat_identity]
  set γ := gibbsState β qubitHamiltonian with hγ
  have hL := swap_traceLeft (MState.uniform : MState (Fin 2)) γ
  have hR := swap_traceRight (MState.uniform : MState (Fin 2)) γ
  have hI : qMutualInfo (finalState (swapUnitary (Fin 2)) MState.uniform γ) = 0 := by
    rw [qMutualInfo, hL, hR, Sᵥₙ_finalState]
    ring
  have hk : γ.M.ker ≤ (MState.uniform : MState (Fin 2)).M.ker := by
    rw [hγ, gibbsState_ker]
    exact bot_le
  have hD0 := SpectrumBroadcastQuantumCriterion.relative_inner_nonneg MState.uniform γ hk
  have hDne : ⟪(MState.uniform : MState (Fin 2)).M,
      (MState.uniform : MState (Fin 2)).M.log - γ.M.log⟫ ≠ 0 := fun hz =>
    gibbs_qubit_ne_uniform hβ
      ((SpectrumBroadcastQuantumCriterion.relative_inner_eq_zero_iff _ _ hk).mp hz).symm
  rw [hI, hL]
  have := lt_of_le_of_ne hD0 (Ne.symm hDne)
  linarith

example : Sᵥₙ ((MState.uniform : MState (Fin 2)).U_conj (permUnitary (Equiv.swap 0 1))) =
    Real.log 2 := by
  rw [Sᵥₙ_U_conj, Sᵥₙ_uniform_qubit]

example (β : ℝ) :
    Sᵥₙ (MState.uniform : MState (Fin 2)) -
        Sᵥₙ (finalState cnotUnitary MState.uniform (gibbsState β qubitHamiltonian)).traceRight ≤
      ⟪(finalState cnotUnitary MState.uniform (gibbsState β qubitHamiltonian)).traceLeft.M -
          (gibbsState β qubitHamiltonian).M,
        -(gibbsState β qubitHamiltonian).M.log⟫ :=
  quantum_landauer_bound _ _ _ (gibbsState_ker β qubitHamiltonian)

example : Real.log 2 -
      Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
        (gibbsState (-1) qubitHamiltonian)).traceRight ≤
    (-1) * bathHeat qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
      (gibbsState (-1) qubitHamiltonian) :=
  quantum_landauer_qubit (-1) qubitHamiltonian (swapUnitary (Fin 2))

example : 0 < bathHeat qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
    (gibbsState 1 qubitHamiltonian) :=
  swap_gibbs_qubit_heat_pos (β := 1) one_pos

example : (Real.log 2 -
      Sᵥₙ (finalState cnotUnitary MState.uniform (gibbsState 2 qubitHamiltonian)).traceRight) / 2 ≤
    bathHeat qubitHamiltonian cnotUnitary MState.uniform (gibbsState 2 qubitHamiltonian) := by
  rw [← Sᵥₙ_uniform_qubit]
  exact quantum_landauer_heat_bound_of_pos two_pos qubitHamiltonian cnotUnitary _

assert_pure_kernel Sᵥₙ_U_conj
assert_pure_kernel finalState
assert_pure_kernel Sᵥₙ_finalState
assert_pure_kernel quantum_reeb_wolf_identity
assert_pure_kernel quantum_landauer_bound_of_support
assert_pure_kernel quantum_landauer_bound
assert_pure_kernel quantum_reeb_wolf_identity_umegaki
assert_pure_kernel partitionFunction
assert_pure_kernel partitionFunction_pos
assert_pure_kernel gibbsState
assert_pure_kernel log_exp_eq_self
assert_pure_kernel log_gibbsState
assert_pure_kernel gibbsState_ker
assert_pure_kernel gibbs_log_flux
assert_pure_kernel bathHeat
assert_pure_kernel quantum_reeb_wolf_heat_identity
assert_pure_kernel quantum_landauer_heat_bound
assert_pure_kernel quantum_landauer_heat_bound_of_pos
assert_pure_kernel uniform_M_eq
assert_pure_kernel card_univ_pos
assert_pure_kernel uniform_ker
assert_pure_kernel log_uniform
assert_pure_kernel relative_trace_uniform
assert_pure_kernel Sᵥₙ_lt_log_card_of_ne_uniform
assert_pure_kernel Sᵥₙ_uniform_qubit
assert_pure_kernel quantum_landauer_qubit
assert_pure_kernel permUnitary
assert_pure_kernel U_conj_permUnitary
assert_pure_kernel swapUnitary
assert_pure_kernel finalState_swap
assert_pure_kernel swap_traceRight
assert_pure_kernel swap_traceLeft
assert_pure_kernel qubitHamiltonian
assert_pure_kernel gibbs_qubit_M
assert_pure_kernel gibbs_qubit_ne_uniform
assert_pure_kernel swap_gibbs_qubit_strict_drop
assert_pure_kernel swap_gibbs_qubit_heat_pos
assert_pure_kernel swap_gibbs_qubit_bound_strict
assert_pure_kernel pureBath
assert_pure_kernel log_pureBath
assert_pure_kernel Sᵥₙ_pureBath
assert_pure_kernel pureBath_not_full_rank
assert_pure_kernel pureBath_ne_gibbsState
assert_pure_kernel pure_bath_violates_bound
assert_pure_kernel bound_needs_support_hypothesis
assert_pure_kernel pure_bath_violates_heat_bound
assert_pure_kernel heat_bound_needs_gibbs_bath
assert_pure_kernel pure_bath_swap_terms
assert_pure_kernel uniform_qubit_m
assert_pure_kernel pureBath_m
assert_pure_kernel cnotPerm
assert_pure_kernel cnotUnitary
assert_pure_kernel cnot_traceLeft
assert_pure_kernel cnot_traceRight
assert_pure_kernel cnot_mutualInfo
assert_pure_kernel identity_needs_mutualInfo_term
assert_pure_kernel heat_bound_flip_fails

end PhysProof.QuantumLandauerErasure
