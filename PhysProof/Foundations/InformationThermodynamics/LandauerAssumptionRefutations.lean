import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerFullRank
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Landauer Assumption Necessity — Shows each of the three L04 assumptions is needed: the Landauer bound fails whenever any one assumption is dropped. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker

namespace PhysProof.InformationThermodynamics.LandauerAssumptionRefutations

open PhysProof.QuantumDarwinism
open PhysProof.QuantumLandauerErasure
open PhysProof.QuantumLandauerFullRank

section GeneralFramework

variable {dS dB : Type*} [Fintype dS] [DecidableEq dS] [Fintype dB] [DecidableEq dB]

def entropyDrop (Φ : CPTPMap (dS × dB) (dS × dB)) (ρ_SR : MState (dS × dB)) : ℝ :=
  Sᵥₙ ρ_SR.traceRight - Sᵥₙ (Φ ρ_SR).traceRight

def channelBathHeat (H : HermitianMat dB ℂ) (Φ : CPTPMap (dS × dB) (dS × dB))
    (ρ_SR : MState (dS × dB)) : ℝ :=
  (Φ ρ_SR).traceLeft.exp_val H - ρ_SR.traceLeft.exp_val H

def IsUncorrelated (ρ_SR : MState (dS × dB)) : Prop :=
  ρ_SR = ρ_SR.traceRight ⊗ᴹ ρ_SR.traceLeft

def HasGibbsBath [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (ρ_SR : MState (dS × dB)) : Prop :=
  ρ_SR.traceLeft = gibbsState β H

def HasFullRankBath (ρ_SR : MState (dS × dB)) : Prop :=
  ρ_SR.traceLeft.M.ker = ⊥

def IsUnitaryChannel (Φ : CPTPMap (dS × dB) (dS × dB)) : Prop :=
  ∃ U : 𝐔[dS × dB], Φ = CPTPMap.ofUnitary U

theorem isUncorrelated_prod (ρ : MState dS) (γ : MState dB) :
    IsUncorrelated (ρ ⊗ᴹ γ) := by
  unfold IsUncorrelated
  rw [MState.traceRight_prod_eq, MState.traceLeft_prod_eq]

theorem isUncorrelated_iff_exists_prod (ρ_SR : MState (dS × dB)) :
    IsUncorrelated ρ_SR ↔ ∃ (ρ : MState dS) (γ : MState dB), ρ_SR = ρ ⊗ᴹ γ := by
  constructor
  · intro h
    exact ⟨ρ_SR.traceRight, ρ_SR.traceLeft, h⟩
  · rintro ⟨ρ, γ, rfl⟩
    exact isUncorrelated_prod ρ γ

theorem hasGibbsBath_prod [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) (ρ : MState dS) :
    HasGibbsBath β H (ρ ⊗ᴹ gibbsState β H) := by
  unfold HasGibbsBath
  exact MState.traceLeft_prod_eq ρ (gibbsState β H)

theorem isUnitaryChannel_ofUnitary (U : 𝐔[dS × dB]) :
    IsUnitaryChannel (CPTPMap.ofUnitary U) :=
  ⟨U, rfl⟩

theorem ofUnitary_apply {d : Type*} [Fintype d] [DecidableEq d]
    (U : 𝐔[d]) (ρ : MState d) :
    (CPTPMap.ofUnitary U) ρ = ρ.U_conj U := by
  apply MState.ext_m
  rfl

theorem entropyDrop_ofUnitary_prod (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB) :
    entropyDrop (CPTPMap.ofUnitary U) (ρ ⊗ᴹ γ) =
      Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight := by
  unfold entropyDrop
  rw [MState.traceRight_prod_eq, ofUnitary_apply, finalState]

theorem channelBathHeat_ofUnitary_prod (H : HermitianMat dB ℂ) (U : 𝐔[dS × dB])
    (ρ : MState dS) (γ : MState dB) :
    channelBathHeat H (CPTPMap.ofUnitary U) (ρ ⊗ᴹ γ) = bathHeat H U ρ γ := by
  unfold channelBathHeat bathHeat
  rw [MState.traceLeft_prod_eq, ofUnitary_apply, finalState]

theorem landauer_bound_of_three_assumptions [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (Φ : CPTPMap (dS × dB) (dS × dB)) (ρ_SR : MState (dS × dB))
    (hUncorr : IsUncorrelated ρ_SR) (hGibbs : HasGibbsBath β H ρ_SR)
    (hUnit : IsUnitaryChannel Φ) :
    entropyDrop Φ ρ_SR ≤ β * channelBathHeat H Φ ρ_SR := by
  rcases hUnit with ⟨U, rfl⟩
  have hprod : ρ_SR = ρ_SR.traceRight ⊗ᴹ gibbsState β H := by
    calc ρ_SR = ρ_SR.traceRight ⊗ᴹ ρ_SR.traceLeft := hUncorr
      _ = ρ_SR.traceRight ⊗ᴹ gibbsState β H := by rw [hGibbs]
  rw [hprod, entropyDrop_ofUnitary_prod, channelBathHeat_ofUnitary_prod]
  exact quantum_landauer_heat_bound β H U ρ_SR.traceRight

theorem correlated_reeb_wolf_heat_identity [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[dS × dB]) (ρ_SR : MState (dS × dB)) (hGibbs : HasGibbsBath β H ρ_SR) :
    β * channelBathHeat H (CPTPMap.ofUnitary U) ρ_SR =
      entropyDrop (CPTPMap.ofUnitary U) ρ_SR - qMutualInfo ρ_SR +
        qMutualInfo (ρ_SR.U_conj U) +
        ⟪(ρ_SR.U_conj U).traceLeft.M,
          (ρ_SR.U_conj U).traceLeft.M.log - (gibbsState β H).M.log⟫ := by
  unfold channelBathHeat entropyDrop
  rw [ofUnitary_apply, hGibbs, ← gibbs_log_flux β H (ρ_SR.U_conj U).traceLeft]
  set σ := (ρ_SR.U_conj U).traceLeft with hσ
  set γ := gibbsState β H with hγ
  have hS : Sᵥₙ (ρ_SR.U_conj U) = Sᵥₙ ρ_SR := QuantumLandauerErasure.Sᵥₙ_U_conj ρ_SR U
  have h1 : Sᵥₙ σ = -⟪σ.M, σ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  have h2 : Sᵥₙ γ = -⟪γ.M, γ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  simp only [qMutualInfo]
  rw [hGibbs, ← hγ, ← hσ, hS, HermitianMat.inner_sub_right, HermitianMat.inner_sub_left,
    HermitianMat.inner_neg_right, HermitianMat.inner_neg_right]
  linarith

theorem correlated_landauer_lower_bound [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[dS × dB]) (ρ_SR : MState (dS × dB)) (hGibbs : HasGibbsBath β H ρ_SR) :
    entropyDrop (CPTPMap.ofUnitary U) ρ_SR - qMutualInfo ρ_SR ≤
      β * channelBathHeat H (CPTPMap.ofUnitary U) ρ_SR := by
  rw [correlated_reeb_wolf_heat_identity β H U ρ_SR hGibbs]
  have hI := SpectrumBroadcastQuantumCriterion.mutualInfo_nonneg (ρ_SR.U_conj U)
  have hD := SpectrumBroadcastQuantumCriterion.relative_inner_nonneg
    (ρ_SR.U_conj U).traceLeft (gibbsState β H) (by rw [gibbsState_ker]; exact bot_le)
  linarith

end GeneralFramework

section QubitGibbsAlgebra

theorem exp_val_qubitHamiltonian (ρ : MState (Fin 2)) :
    ρ.exp_val qubitHamiltonian = (ρ.m 1 1).re := by
  rw [MState.exp_val, HermitianMat.inner_eq_re_trace, qubitHamiltonian,
    HermitianMat.diagonal_mat]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero,
    Complex.ofReal_one, Fin.isValue]
  simp

theorem partitionFunction_qubitHamiltonian (β : ℝ) :
    partitionFunction β qubitHamiltonian = 1 + Real.exp (-β) := by
  have hsmul : (-β) • qubitHamiltonian =
      HermitianMat.diagonal ℂ (fun i => -β * ![(0 : ℝ), 1] i) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_smul, qubitHamiltonian, HermitianMat.diagonal_mat,
      HermitianMat.diagonal_mat]
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  unfold partitionFunction
  rw [hsmul, HermitianMat.exp, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal,
    Fin.sum_univ_two]
  simp

def gibbsP0 (β : ℝ) : ℝ :=
  (1 + Real.exp (-β))⁻¹

def gibbsP1 (β : ℝ) : ℝ :=
  (1 + Real.exp (-β))⁻¹ * Real.exp (-β)

theorem gibbsP0_pos (β : ℝ) : 0 < gibbsP0 β := by
  unfold gibbsP0
  positivity

theorem gibbsP1_pos (β : ℝ) : 0 < gibbsP1 β :=
  mul_pos (gibbsP0_pos β) (Real.exp_pos (-β))

theorem gibbsP0_add_gibbsP1 (β : ℝ) : gibbsP0 β + gibbsP1 β = 1 := by
  unfold gibbsP0 gibbsP1
  have hpos : (0 : ℝ) < 1 + Real.exp (-β) := by positivity
  calc (1 + Real.exp (-β))⁻¹ + (1 + Real.exp (-β))⁻¹ * Real.exp (-β)
      = (1 + Real.exp (-β))⁻¹ * (1 + Real.exp (-β)) := by ring
    _ = 1 := inv_mul_cancel₀ hpos.ne'

theorem gibbsP0_gt_half_of_pos {β : ℝ} (hβ : 0 < β) : 1 / 2 < gibbsP0 β := by
  unfold gibbsP0
  have hexp : Real.exp (-β) < 1 := by
    rw [Real.exp_lt_one_iff]
    linarith
  have hpos : (0 : ℝ) < 1 + Real.exp (-β) := by positivity
  rw [one_div, inv_lt_inv₀ (by norm_num) hpos]
  linarith

theorem gibbsP1_lt_half_of_pos {β : ℝ} (hβ : 0 < β) : gibbsP1 β < 1 / 2 := by
  have hsum := gibbsP0_add_gibbsP1 β
  have h0 := gibbsP0_gt_half_of_pos hβ
  linarith

theorem gibbsP1_neg_eq_gibbsP0 (β : ℝ) : gibbsP1 (-β) = gibbsP0 β := by
  unfold gibbsP1 gibbsP0
  rw [neg_neg]
  have h1 : (0 : ℝ) < 1 + Real.exp β := by positivity
  have h2 : (0 : ℝ) < 1 + Real.exp (-β) := by positivity
  rw [inv_mul_eq_div, ← one_div, div_eq_div_iff h1.ne' h2.ne']
  have he : Real.exp β * Real.exp (-β) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  nlinarith

theorem gibbsP0_neg_eq_gibbsP1 (β : ℝ) : gibbsP0 (-β) = gibbsP1 β := by
  have h1 := gibbsP0_add_gibbsP1 (-β)
  have h2 := gibbsP0_add_gibbsP1 β
  have h3 := gibbsP1_neg_eq_gibbsP0 β
  linarith

theorem gibbs_qubit_entry (β : ℝ) (i j : Fin 2) :
    (gibbsState β qubitHamiltonian).m i j =
      if i = j then (if i = 0 then (gibbsP0 β : ℂ) else (gibbsP1 β : ℂ)) else 0 := by
  change (gibbsState β qubitHamiltonian).M.mat i j = _
  rw [gibbs_qubit_M, partitionFunction_qubitHamiltonian, HermitianMat.diagonal_mat,
    Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij
    fin_cases i
    · simp [gibbsP0]
    · simp [gibbsP1]
  · simp [hij]

theorem exp_val_gibbs_qubit (β : ℝ) :
    (gibbsState β qubitHamiltonian).exp_val qubitHamiltonian = gibbsP1 β := by
  rw [exp_val_qubitHamiltonian, gibbs_qubit_entry]
  simp

theorem exp_val_uniform_qubit :
    (MState.uniform : MState (Fin 2)).exp_val qubitHamiltonian = 1 / 2 := by
  rw [exp_val_qubitHamiltonian, uniform_qubit_m]
  simp

theorem exp_val_pureBath_qubit :
    pureBath.exp_val qubitHamiltonian = 0 := by
  rw [exp_val_qubitHamiltonian, pureBath_m]
  simp

theorem Sᵥₙ_gibbs_qubit_pos (β : ℝ) :
    0 < Sᵥₙ (gibbsState β qubitHamiltonian) :=
  Sᵥₙ_pos_of_ker_eq_bot (gibbsState β qubitHamiltonian) (gibbsState_ker β qubitHamiltonian)

theorem U_conj_pure_of_mulVec {d : Type*} [Fintype d] [DecidableEq d]
    (U : 𝐔[d]) (ψ φ : Ket d) (h : U.val.mulVec ψ.vec = φ.vec) :
    (MState.pure ψ).U_conj U = MState.pure φ := by
  apply MState.ext_m
  ext i j
  change (U.val * Matrix.vecMulVec ψ.vec (star ψ.vec) * U.valᴴ) i j = φ i * star (φ j)
  have hlhs : (U.val * Matrix.vecMulVec ψ.vec (star ψ.vec) * U.valᴴ) i j =
      (U.val.mulVec ψ.vec i) * star (U.val.mulVec ψ.vec j) := by
    calc (U.val * Matrix.vecMulVec ψ.vec (star ψ.vec) * U.valᴴ) i j
        = ∑ k, ∑ l, U.val i l * (ψ.vec l * star (ψ.vec k)) * star (U.val j k) := by
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
            Pi.star_apply, Finset.sum_mul]
      _ = ∑ l, ∑ k, (U.val i l * ψ.vec l) * (star (U.val j k) * star (ψ.vec k)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
      _ = (U.val.mulVec ψ.vec i) * star (U.val.mulVec ψ.vec j) := by
          simp only [Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul,
            Finset.mul_sum]
          exact Finset.sum_comm
  rw [hlhs, h]
  rfl

theorem pure_basis_zero_zero :
    MState.pure (Ket.basis ((0 : Fin 2), (0 : Fin 2))) = pureBath ⊗ᴹ pureBath := by
  have hket : Ket.basis ((0 : Fin 2), (0 : Fin 2)) =
      (Ket.basis (0 : Fin 2)).prod (Ket.basis (0 : Fin 2)) := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [Ket.basis, Ket.prod, Ket.apply]
  rw [hket, MState.pure_prod_pure, pureBath_eq_pure]

end QubitGibbsAlgebra

section RefutationDropUncorrelated

def thermalPurificationKet (β : ℝ) : Ket (Fin 2 × Fin 2) where
  vec p :=
    match p with
    | (0, 0) => (Real.sqrt (gibbsP0 β) : ℂ)
    | (1, 1) => (Real.sqrt (gibbsP1 β) : ℂ)
    | _ => 0
  normalized' := by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zero,
      zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
    rw [Real.sq_sqrt (gibbsP0_pos β).le, Real.sq_sqrt (gibbsP1_pos β).le]
    exact gibbsP0_add_gibbsP1 β

def entangledGibbsState (β : ℝ) : MState (Fin 2 × Fin 2) :=
  MState.pure (thermalPurificationKet β)

theorem thermalPurificationKet_isEntangled (β : ℝ) :
    (thermalPurificationKet β).IsEntangled := by
  rintro ⟨ξ, η, h⟩
  have h00 := congrFun (congrArg Ket.vec h) (0, 0)
  have h11 := congrFun (congrArg Ket.vec h) (1, 1)
  have h01 := congrFun (congrArg Ket.vec h) (0, 1)
  simp only [thermalPurificationKet, Ket.prod, Ket.apply] at h00 h11 h01
  have hp0 : ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gibbsP0_pos β)).ne'
  have hp1 : ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (gibbsP1_pos β)).ne'
  rcases mul_eq_zero.mp h01.symm with hξ0 | hη1
  · rw [hξ0, zero_mul] at h00
    exact hp0 h00
  · rw [hη1, mul_zero] at h11
    exact hp1 h11

theorem entangledGibbsState_traceLeft (β : ℝ) :
    (entangledGibbsState β).traceLeft = gibbsState β qubitHamiltonian := by
  apply MState.ext_m
  ext i j
  change (∑ a : Fin 2, (thermalPurificationKet β) (a, i) *
      star ((thermalPurificationKet β) (a, j))) = (gibbsState β qubitHamiltonian).m i j
  rw [Fin.sum_univ_two, gibbs_qubit_entry]
  have hsq0 : ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) =
      (gibbsP0 β : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (gibbsP0_pos β).le
  have hsq1 : ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) =
      (gibbsP1 β : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (gibbsP1_pos β).le
  fin_cases i <;> fin_cases j <;>
    simp [thermalPurificationKet, Ket.apply, hsq0, hsq1]

theorem entangledGibbsState_hasGibbsBath (β : ℝ) :
    HasGibbsBath β qubitHamiltonian (entangledGibbsState β) :=
  entangledGibbsState_traceLeft β

theorem entangledGibbsState_traceRight (β : ℝ) :
    (entangledGibbsState β).traceRight = gibbsState β qubitHamiltonian := by
  apply MState.ext_m
  ext i j
  change (∑ b : Fin 2, (thermalPurificationKet β) (i, b) *
      star ((thermalPurificationKet β) (j, b))) = (gibbsState β qubitHamiltonian).m i j
  rw [Fin.sum_univ_two, gibbs_qubit_entry]
  have hsq0 : ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) =
      (gibbsP0 β : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (gibbsP0_pos β).le
  have hsq1 : ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) =
      (gibbsP1 β : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (gibbsP1_pos β).le
  fin_cases i <;> fin_cases j <;>
    simp [thermalPurificationKet, Ket.apply, hsq0, hsq1]

theorem entangledGibbsState_mutualInfo (β : ℝ) :
    qMutualInfo (entangledGibbsState β) = 2 * Sᵥₙ (gibbsState β qubitHamiltonian) := by
  rw [qMutualInfo, entangledGibbsState_traceRight, entangledGibbsState_traceLeft,
    entangledGibbsState, Sᵥₙ_of_pure_zero]
  ring

theorem entangledGibbsState_mutualInfo_pos (β : ℝ) :
    0 < qMutualInfo (entangledGibbsState β) := by
  rw [entangledGibbsState_mutualInfo]
  linarith [Sᵥₙ_gibbs_qubit_pos β]

theorem entangledGibbsState_not_uncorrelated (β : ℝ) :
    ¬ IsUncorrelated (entangledGibbsState β) := by
  intro h
  have hS := congrArg Sᵥₙ h
  rw [entangledGibbsState_traceRight, entangledGibbsState_traceLeft,
    SpectrumBroadcastInformationLoss.entropy_product, entangledGibbsState, Sᵥₙ_of_pure_zero] at hS
  linarith [Sᵥₙ_gibbs_qubit_pos β]

def entangledCoolingMat (β : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    match p, q with
    | (0, 0), (0, 0) => (Real.sqrt (gibbsP0 β) : ℂ)
    | (0, 0), (1, 1) => (Real.sqrt (gibbsP1 β) : ℂ)
    | (0, 1), (0, 0) => -((Real.sqrt (gibbsP1 β) : ℝ) : ℂ)
    | (0, 1), (1, 1) => (Real.sqrt (gibbsP0 β) : ℂ)
    | (1, 0), (0, 1) => 1
    | (1, 1), (1, 0) => 1
    | _, _ => 0

def entangledCoolingUnitary (β : ℝ) : 𝐔[Fin 2 × Fin 2] :=
  ⟨entangledCoolingMat β, by
    rw [Matrix.mem_unitaryGroup_iff']
    ext p q
    have hsq0 : ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) =
        (gibbsP0 β : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (gibbsP0_pos β).le
    have hsq1 : ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) =
        (gibbsP1 β : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (gibbsP1_pos β).le
    have hsum : (gibbsP0 β : ℂ) + (gibbsP1 β : ℂ) = 1 := by
      exact_mod_cast gibbsP0_add_gibbsP1 β
    rcases p with ⟨p1, p2⟩
    rcases q with ⟨q1, q2⟩
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, entangledCoolingMat, Matrix.of_apply, RCLike.star_def, Fin.isValue]
    fin_cases p1 <;> fin_cases p2 <;> fin_cases q1 <;> fin_cases q2 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Prod.mk.injEq, zero_ne_one, one_ne_zero,
        and_self, and_false, false_and, ↓reduceIte, Complex.conj_ofReal, map_neg, map_zero,
        map_one, zero_mul, mul_zero, mul_one, add_zero, zero_add, neg_mul, mul_neg,
        neg_neg] <;>
      first | rfl | (rw [hsq0, hsq1]; linear_combination hsum) | ring⟩

theorem entangledCooling_finalState (β : ℝ) :
    (entangledGibbsState β).U_conj (entangledCoolingUnitary β) = pureBath ⊗ᴹ pureBath := by
  rw [← pure_basis_zero_zero, entangledGibbsState]
  refine U_conj_pure_of_mulVec (entangledCoolingUnitary β)
    (thermalPurificationKet β) (Ket.basis (0, 0)) ?_
  have hsq0 : ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP0 β) : ℝ) : ℂ) =
      (gibbsP0 β : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (gibbsP0_pos β).le
  have hsq1 : ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) * ((Real.sqrt (gibbsP1 β) : ℝ) : ℂ) =
      (gibbsP1 β : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (gibbsP1_pos β).le
  have hsum : (gibbsP0 β : ℂ) + (gibbsP1 β : ℂ) = 1 := by
    exact_mod_cast gibbsP0_add_gibbsP1 β
  ext ⟨i, j⟩
  simp only [entangledCoolingUnitary, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_two, Ket.basis, entangledCoolingMat, Matrix.of_apply, thermalPurificationKet,
    Fin.isValue]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Prod.mk.injEq, zero_ne_one,
      and_self, and_false, false_and, ↓reduceIte, zero_mul, mul_zero,
      add_zero, zero_add, neg_mul] <;>
    first | (rw [hsq0, hsq1]; linear_combination hsum) | ring

theorem entangledCooling_erases_system (β : ℝ) :
    ((CPTPMap.ofUnitary (entangledCoolingUnitary β)) (entangledGibbsState β)).traceRight =
      MState.pure (Ket.basis 0) := by
  rw [ofUnitary_apply, entangledCooling_finalState, MState.traceRight_prod_eq, pureBath_eq_pure]

theorem entangledCooling_entropyDrop (β : ℝ) :
    entropyDrop (CPTPMap.ofUnitary (entangledCoolingUnitary β)) (entangledGibbsState β) =
      Sᵥₙ (gibbsState β qubitHamiltonian) := by
  unfold entropyDrop
  rw [entangledGibbsState_traceRight, ofUnitary_apply, entangledCooling_finalState,
    MState.traceRight_prod_eq, Sᵥₙ_pureBath, sub_zero]

theorem entangledCooling_bathHeat (β : ℝ) :
    channelBathHeat qubitHamiltonian (CPTPMap.ofUnitary (entangledCoolingUnitary β))
      (entangledGibbsState β) = -gibbsP1 β := by
  unfold channelBathHeat
  rw [ofUnitary_apply, entangledCooling_finalState, MState.traceLeft_prod_eq,
    entangledGibbsState_traceLeft, exp_val_pureBath_qubit, exp_val_gibbs_qubit, zero_sub]

theorem entangledCooling_bathHeat_neg (β : ℝ) :
    channelBathHeat qubitHamiltonian (CPTPMap.ofUnitary (entangledCoolingUnitary β))
      (entangledGibbsState β) < 0 := by
  rw [entangledCooling_bathHeat]
  linarith [gibbsP1_pos β]

theorem refutation_drop_uncorrelated {β : ℝ} (hβ : 0 < β) :
    let Φ := CPTPMap.ofUnitary (entangledCoolingUnitary β)
    let ρ_SR := entangledGibbsState β
    ¬ IsUncorrelated ρ_SR ∧
    HasGibbsBath β qubitHamiltonian ρ_SR ∧
    IsUnitaryChannel Φ ∧
    0 < qMutualInfo ρ_SR ∧
    0 < entropyDrop Φ ρ_SR ∧
    channelBathHeat qubitHamiltonian Φ ρ_SR < 0 ∧
    β * channelBathHeat qubitHamiltonian Φ ρ_SR < entropyDrop Φ ρ_SR := by
  intro Φ ρ_SR
  have hQneg : channelBathHeat qubitHamiltonian Φ ρ_SR < 0 := entangledCooling_bathHeat_neg β
  have hSpos : 0 < entropyDrop Φ ρ_SR := by
    rw [entangledCooling_entropyDrop]
    exact Sᵥₙ_gibbs_qubit_pos β
  have hβQneg : β * channelBathHeat qubitHamiltonian Φ ρ_SR < 0 :=
    mul_neg_of_pos_of_neg hβ hQneg
  exact ⟨entangledGibbsState_not_uncorrelated β, entangledGibbsState_hasGibbsBath β,
    isUnitaryChannel_ofUnitary _, entangledGibbsState_mutualInfo_pos β,
    hSpos, hQneg, lt_trans hβQneg hSpos⟩

theorem not_landauer_without_uncorrelated {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ (Φ : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (ρ_SR : MState (Fin 2 × Fin 2)),
      HasGibbsBath β qubitHamiltonian ρ_SR → IsUnitaryChannel Φ →
      entropyDrop Φ ρ_SR ≤ β * channelBathHeat qubitHamiltonian Φ ρ_SR := by
  intro h
  obtain ⟨_, hGibbs, hUnit, _, _, _, hviol⟩ := refutation_drop_uncorrelated hβ
  exact absurd (h _ _ hGibbs hUnit) (not_le.mpr hviol)

end RefutationDropUncorrelated

section RefutationDropGibbs

def invertedBathDist (β : ℝ) : ProbDistribution (Fin 2) :=
  ProbDistribution.mk' ![gibbsP1 β, gibbsP0 β]
    (fun i => by
      fin_cases i
      · exact (gibbsP1_pos β).le
      · exact (gibbsP0_pos β).le)
    (by
      rw [Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [add_comm]
      exact gibbsP0_add_gibbsP1 β)

def invertedBath (β : ℝ) : MState (Fin 2) :=
  MState.ofClassical (invertedBathDist β)

theorem invertedBath_eq_gibbs_neg (β : ℝ) :
    invertedBath β = gibbsState (-β) qubitHamiltonian := by
  apply MState.ext_m
  ext i j
  rw [gibbs_qubit_entry]
  change (HermitianMat.diagonal ℂ (fun x => (invertedBathDist β x : ℝ))).mat i j = _
  rw [HermitianMat.diagonal_mat, Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;>
    simp [invertedBathDist, ProbDistribution.mk', gibbsP1_neg_eq_gibbsP0, gibbsP0_neg_eq_gibbsP1]

theorem invertedBath_ker (β : ℝ) : (invertedBath β).M.ker = ⊥ := by
  rw [invertedBath_eq_gibbs_neg]
  exact gibbsState_ker (-β) qubitHamiltonian

theorem invertedBath_exp_val (β : ℝ) :
    (invertedBath β).exp_val qubitHamiltonian = gibbsP0 β := by
  rw [invertedBath_eq_gibbs_neg, exp_val_gibbs_qubit, gibbsP1_neg_eq_gibbsP0]

theorem invertedBath_population_inverted {β : ℝ} (hβ : 0 < β) :
    1 / 2 < (invertedBath β).exp_val qubitHamiltonian := by
  rw [invertedBath_exp_val]
  exact gibbsP0_gt_half_of_pos hβ

theorem invertedBath_ne_gibbs {β : ℝ} (hβ : 0 < β) :
    invertedBath β ≠ gibbsState β qubitHamiltonian := by
  intro h
  have he := congrArg (fun σ : MState (Fin 2) => σ.exp_val qubitHamiltonian) h
  rw [invertedBath_exp_val, exp_val_gibbs_qubit] at he
  have h0 := gibbsP0_gt_half_of_pos hβ
  have h1 := gibbsP1_lt_half_of_pos hβ
  linarith

def swapChannel : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2) :=
  CPTPMap.ofUnitary (swapUnitary (Fin 2))

def invertedBathJointState (β : ℝ) : MState (Fin 2 × Fin 2) :=
  (MState.uniform : MState (Fin 2)) ⊗ᴹ invertedBath β

theorem invertedBath_not_gibbs {β : ℝ} (hβ : 0 < β) :
    ¬ HasGibbsBath β qubitHamiltonian (invertedBathJointState β) := by
  unfold HasGibbsBath invertedBathJointState
  rw [MState.traceLeft_prod_eq]
  exact invertedBath_ne_gibbs hβ

theorem invertedBathJointState_fullRank (β : ℝ) :
    HasFullRankBath (invertedBathJointState β) := by
  unfold HasFullRankBath invertedBathJointState
  rw [MState.traceLeft_prod_eq]
  exact invertedBath_ker β

theorem invertedBath_swap_entropyDrop_pos {β : ℝ} (hβ : 0 < β) :
    0 < entropyDrop swapChannel (invertedBathJointState β) := by
  unfold swapChannel invertedBathJointState
  rw [entropyDrop_ofUnitary_prod, invertedBath_eq_gibbs_neg]
  exact swap_gibbs_qubit_strict_drop (neg_ne_zero.mpr hβ.ne')

theorem invertedBath_swap_bathHeat (β : ℝ) :
    channelBathHeat qubitHamiltonian swapChannel (invertedBathJointState β) =
      1 / 2 - gibbsP0 β := by
  unfold swapChannel invertedBathJointState
  rw [channelBathHeat_ofUnitary_prod, bathHeat, swap_traceLeft,
    exp_val_uniform_qubit, invertedBath_exp_val]

theorem invertedBath_swap_bathHeat_neg {β : ℝ} (hβ : 0 < β) :
    channelBathHeat qubitHamiltonian swapChannel (invertedBathJointState β) < 0 := by
  rw [invertedBath_swap_bathHeat]
  linarith [gibbsP0_gt_half_of_pos hβ]

theorem invertedBath_swap_beta_heat_le_neg_drop (β : ℝ) :
    β * channelBathHeat qubitHamiltonian swapChannel (invertedBathJointState β) ≤
      -entropyDrop swapChannel (invertedBathJointState β) := by
  unfold swapChannel invertedBathJointState
  rw [channelBathHeat_ofUnitary_prod, entropyDrop_ofUnitary_prod, invertedBath_eq_gibbs_neg]
  have h := quantum_landauer_heat_bound (-β) qubitHamiltonian (swapUnitary (Fin 2)) MState.uniform
  linarith

theorem refutation_drop_gibbs_fullRank {β : ℝ} (hβ : 0 < β) :
    IsUncorrelated (invertedBathJointState β) ∧
    ¬ HasGibbsBath β qubitHamiltonian (invertedBathJointState β) ∧
    HasFullRankBath (invertedBathJointState β) ∧
    IsUnitaryChannel swapChannel ∧
    0 < entropyDrop swapChannel (invertedBathJointState β) ∧
    channelBathHeat qubitHamiltonian swapChannel (invertedBathJointState β) < 0 ∧
    β * channelBathHeat qubitHamiltonian swapChannel (invertedBathJointState β) <
      entropyDrop swapChannel (invertedBathJointState β) := by
  have hUncorr : IsUncorrelated (invertedBathJointState β) := isUncorrelated_prod _ _
  have hUnit : IsUnitaryChannel swapChannel := isUnitaryChannel_ofUnitary _
  have hSpos := invertedBath_swap_entropyDrop_pos hβ
  have hQneg := invertedBath_swap_bathHeat_neg hβ
  have hβQle := invertedBath_swap_beta_heat_le_neg_drop β
  have hviol : β * channelBathHeat qubitHamiltonian swapChannel (invertedBathJointState β) <
      entropyDrop swapChannel (invertedBathJointState β) :=
    lt_of_le_of_lt hβQle (neg_lt_self hSpos)
  exact ⟨hUncorr, invertedBath_not_gibbs hβ, invertedBathJointState_fullRank β, hUnit,
    hSpos, hQneg, hviol⟩

theorem not_landauer_without_gibbs_bath {β : ℝ} (hβ : 0 < β) :
    ¬ ∀ (Φ : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (ρ_SR : MState (Fin 2 × Fin 2)),
      IsUncorrelated ρ_SR → HasFullRankBath ρ_SR → IsUnitaryChannel Φ →
      entropyDrop Φ ρ_SR ≤ β * channelBathHeat qubitHamiltonian Φ ρ_SR := by
  intro h
  obtain ⟨hUncorr, _, hker, hUnit, _, _, hviol⟩ := refutation_drop_gibbs_fullRank hβ
  exact absurd (h swapChannel (invertedBathJointState β) hUncorr hker hUnit) (not_le.mpr hviol)

def excitedBath : MState (Fin 2) :=
  MState.ofClassical (ProbDistribution.constant 1)

theorem excitedBath_m :
    excitedBath.m = Matrix.diagonal (fun x : Fin 2 => if x = 1 then (1 : ℂ) else 0) := by
  change Matrix.diagonal (fun x => ((ProbDistribution.constant (1 : Fin 2) x : ℝ) : ℂ)) = _
  congr 1
  funext x
  fin_cases x <;> simp

theorem Sᵥₙ_excitedBath : Sᵥₙ excitedBath = 0 := by
  rw [excitedBath, Sᵥₙ_ofClassical, Hₛ_constant_eq_zero]

theorem exp_val_excitedBath_qubit :
    excitedBath.exp_val qubitHamiltonian = 1 := by
  rw [exp_val_qubitHamiltonian, excitedBath_m]
  simp

theorem excitedBath_ne_gibbs (β : ℝ) :
    excitedBath ≠ gibbsState β qubitHamiltonian := by
  intro h
  have hS := congrArg Sᵥₙ h
  rw [Sᵥₙ_excitedBath] at hS
  exact (Sᵥₙ_gibbs_qubit_pos β).ne hS

theorem excitedBath_swap_entropyDrop :
    entropyDrop (CPTPMap.ofUnitary (swapUnitary (Fin 2)))
      (MState.uniform ⊗ᴹ excitedBath) = Real.log 2 := by
  rw [entropyDrop_ofUnitary_prod, swap_traceRight, Sᵥₙ_uniform_qubit, Sᵥₙ_excitedBath, sub_zero]

theorem excitedBath_swap_bathHeat :
    channelBathHeat qubitHamiltonian (CPTPMap.ofUnitary (swapUnitary (Fin 2)))
      (MState.uniform ⊗ᴹ excitedBath) = -(1 / 2) := by
  rw [channelBathHeat_ofUnitary_prod, bathHeat, swap_traceLeft,
    exp_val_uniform_qubit, exp_val_excitedBath_qubit]
  ring

theorem refutation_drop_gibbs_excited {β : ℝ} (hβ : 0 < β) :
    let Φ := CPTPMap.ofUnitary (swapUnitary (Fin 2))
    let ρ_SR := MState.uniform ⊗ᴹ excitedBath
    IsUncorrelated ρ_SR ∧
    ¬ HasGibbsBath β qubitHamiltonian ρ_SR ∧
    IsUnitaryChannel Φ ∧
    entropyDrop Φ ρ_SR = Real.log 2 ∧
    channelBathHeat qubitHamiltonian Φ ρ_SR = -(1 / 2) ∧
    β * channelBathHeat qubitHamiltonian Φ ρ_SR < entropyDrop Φ ρ_SR := by
  intro Φ ρ_SR
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨isUncorrelated_prod _ _, ?_, isUnitaryChannel_ofUnitary _,
    excitedBath_swap_entropyDrop, excitedBath_swap_bathHeat, ?_⟩
  · unfold HasGibbsBath
    rw [MState.traceLeft_prod_eq]
    exact excitedBath_ne_gibbs β
  · rw [excitedBath_swap_entropyDrop, excitedBath_swap_bathHeat]
    nlinarith

end RefutationDropGibbs

section RefutationDropUnitary

variable {dB : Type*} [Fintype dB] [DecidableEq dB]

def resetKraus (dB : Type*) [Fintype dB] [DecidableEq dB] (k : Fin 2) :
    Matrix (Fin 2 × dB) (Fin 2 × dB) ℂ :=
  Matrix.of fun p q => if p.1 = 0 ∧ q.1 = k ∧ p.2 = q.2 then 1 else 0

theorem resetKraus_complete (dB : Type*) [Fintype dB] [DecidableEq dB] :
    ∑ k : Fin 2, (resetKraus dB k)ᴴ * resetKraus dB k = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, resetKraus,
    Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type]
  have h1 : ∀ k : Fin 2,
      (∑ s : Fin 2, ∑ r : dB,
        star (if s = 0 ∧ a₁ = k ∧ r = b₁ then (1 : ℂ) else 0) *
          (if s = 0 ∧ a₂ = k ∧ r = b₂ then 1 else 0)) =
      if a₁ = k ∧ a₂ = k ∧ b₁ = b₂ then 1 else 0 := fun k => by
    rw [Fin.sum_univ_two]
    have hbot : (∑ r : dB,
        star (if (1 : Fin 2) = 0 ∧ a₁ = k ∧ r = b₁ then (1 : ℂ) else 0) *
          (if (1 : Fin 2) = 0 ∧ a₂ = k ∧ r = b₂ then 1 else 0)) = 0 := by
      simp
    rw [hbot, add_zero]
    have htop : ∀ r : dB,
        star (if (0 : Fin 2) = 0 ∧ a₁ = k ∧ r = b₁ then (1 : ℂ) else 0) *
          (if (0 : Fin 2) = 0 ∧ a₂ = k ∧ r = b₂ then 1 else 0) =
        if r = b₁ then (if a₁ = k ∧ a₂ = k ∧ b₁ = b₂ then 1 else 0) else 0 := fun r => by
      rcases eq_or_ne r b₁ with rfl | hr
      · by_cases h1 : a₁ = k <;> by_cases h2 : a₂ = k <;> by_cases hb : r = b₂ <;>
          simp [h1, h2, hb]
      · simp [hr]
    rw [Finset.sum_congr rfl fun r _ => htop r, Finset.sum_ite_eq']
    simp
  simp_rw [h1]
  rw [Fin.sum_univ_two]
  fin_cases a₁ <;> fin_cases a₂ <;> by_cases hb : b₁ = b₂ <;> simp [hb]

def systemResetChannel (dB : Type*) [Fintype dB] [DecidableEq dB] :
    CPTPMap (Fin 2 × dB) (Fin 2 × dB) :=
  CPTPMap.of_kraus_CPTPMap (resetKraus dB) (resetKraus_complete dB)

theorem systemResetChannel_apply (σ : MState (Fin 2 × dB)) :
    systemResetChannel dB σ = pureBath ⊗ᴹ σ.traceLeft := by
  apply MState.ext_m
  ext ⟨s₁, b₁⟩ ⟨s₂, b₂⟩
  change (∑ k : Fin 2, (resetKraus dB k * σ.m * (resetKraus dB k)ᴴ) (s₁, b₁) (s₂, b₂)) =
    pureBath.m s₁ s₂ * (∑ k : Fin 2, σ.m (k, b₁) (k, b₂))
  have hk : ∀ k : Fin 2,
      (resetKraus dB k * σ.m * (resetKraus dB k)ᴴ) (s₁, b₁) (s₂, b₂) =
      if s₁ = 0 ∧ s₂ = 0 then σ.m (k, b₁) (k, b₂) else 0 := fun k => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, resetKraus, Matrix.of_apply,
      Fintype.sum_prod_type]
    have hinner : ∀ (u : Fin 2) (v : dB),
        (∑ x : Fin 2, ∑ y : dB,
          (if s₁ = 0 ∧ x = k ∧ b₁ = y then (1 : ℂ) else 0) * σ.m (x, y) (u, v)) =
        if s₁ = 0 then σ.m (k, b₁) (u, v) else 0 := fun u v => by
      by_cases hs1 : s₁ = 0
      · rw [ite_eq_left hs1]
        have hx : ∀ x : Fin 2,
            (∑ y : dB, (if s₁ = 0 ∧ x = k ∧ b₁ = y then (1 : ℂ) else 0) *
              σ.m (x, y) (u, v)) =
            if x = k then σ.m (k, b₁) (u, v) else 0 := fun x => by
          rcases eq_or_ne x k with rfl | hxk
          · rw [ite_eq_left rfl]
            have hy : ∀ y : dB,
                (if s₁ = 0 ∧ x = x ∧ b₁ = y then (1 : ℂ) else 0) * σ.m (x, y) (u, v) =
                if b₁ = y then σ.m (x, b₁) (u, v) else 0 := fun y => by
              rcases eq_or_ne b₁ y with rfl | hyb
              · simp [hs1]
              · simp [hs1, hyb]
            rw [Finset.sum_congr rfl fun y _ => hy y, Finset.sum_ite_eq]
            simp
          · simp [hxk]
        rw [Finset.sum_congr rfl fun x _ => hx x, Finset.sum_ite_eq']
        simp
      · simp [hs1]
    simp_rw [hinner]
    have hu : ∀ u : Fin 2,
        (∑ v : dB, (if s₁ = 0 then σ.m (k, b₁) (u, v) else 0) *
          star (if s₂ = 0 ∧ u = k ∧ b₂ = v then (1 : ℂ) else 0)) =
        if u = k then (if s₁ = 0 ∧ s₂ = 0 then σ.m (k, b₁) (k, b₂) else 0) else 0 := fun u => by
      rcases eq_or_ne u k with rfl | huk
      · rw [ite_eq_left rfl]
        have hv : ∀ v : dB,
            (if s₁ = 0 then σ.m (u, b₁) (u, v) else 0) *
              star (if s₂ = 0 ∧ u = u ∧ b₂ = v then (1 : ℂ) else 0) =
            if b₂ = v then (if s₁ = 0 ∧ s₂ = 0 then σ.m (u, b₁) (u, b₂) else 0) else 0 :=
          fun v => by
            rcases eq_or_ne b₂ v with rfl | hvb
            · by_cases h1 : s₁ = 0 <;> by_cases h2 : s₂ = 0 <;> simp [h1, h2]
            · simp [hvb]
        rw [Finset.sum_congr rfl fun v _ => hv v, Finset.sum_ite_eq]
        simp
      · simp [huk]
    rw [Finset.sum_congr rfl fun u _ => hu u, Finset.sum_ite_eq']
    simp
  simp_rw [hk]
  rw [pureBath_m, Matrix.diagonal_apply]
  fin_cases s₁ <;> fin_cases s₂ <;> simp

theorem systemResetChannel_apply_prod (ρ : MState (Fin 2)) (γ : MState dB) :
    systemResetChannel dB (ρ ⊗ᴹ γ) = pureBath ⊗ᴹ γ := by
  rw [systemResetChannel_apply, MState.traceLeft_prod_eq]

theorem systemResetChannel_not_unitary [Nonempty dB] :
    ¬ IsUnitaryChannel (systemResetChannel dB) := by
  rintro ⟨U, hU⟩
  let γ : MState dB := MState.uniform
  have h1 := congrArg (fun Φ : CPTPMap (Fin 2 × dB) (Fin 2 × dB) =>
    Sᵥₙ (Φ (MState.uniform ⊗ᴹ γ))) hU
  rw [systemResetChannel_apply_prod, ofUnitary_apply, QuantumLandauerErasure.Sᵥₙ_U_conj,
    SpectrumBroadcastInformationLoss.entropy_product,
    SpectrumBroadcastInformationLoss.entropy_product,
    Sᵥₙ_pureBath, Sᵥₙ_uniform_qubit] at h1
  linarith [Real.log_pos one_lt_two]

theorem systemResetChannel_entropyDrop (γ : MState dB) :
    entropyDrop (systemResetChannel dB) (MState.uniform ⊗ᴹ γ) = Real.log 2 := by
  unfold entropyDrop
  rw [systemResetChannel_apply_prod, MState.traceRight_prod_eq, MState.traceRight_prod_eq,
    Sᵥₙ_uniform_qubit, Sᵥₙ_pureBath, sub_zero]

theorem systemResetChannel_bathHeat (H : HermitianMat dB ℂ) (ρ : MState (Fin 2)) (γ : MState dB) :
    channelBathHeat H (systemResetChannel dB) (ρ ⊗ᴹ γ) = 0 := by
  unfold channelBathHeat
  rw [systemResetChannel_apply_prod, MState.traceLeft_prod_eq, MState.traceLeft_prod_eq, sub_self]

theorem refutation_drop_unitary [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) :
    let Φ := systemResetChannel dB
    let ρ_SR := MState.uniform ⊗ᴹ gibbsState β H
    IsUncorrelated ρ_SR ∧
    HasGibbsBath β H ρ_SR ∧
    ¬ IsUnitaryChannel Φ ∧
    entropyDrop Φ ρ_SR = Real.log 2 ∧
    channelBathHeat H Φ ρ_SR = 0 ∧
    β * channelBathHeat H Φ ρ_SR < entropyDrop Φ ρ_SR := by
  intro Φ ρ_SR
  refine ⟨isUncorrelated_prod _ _, hasGibbsBath_prod β H _, systemResetChannel_not_unitary,
    systemResetChannel_entropyDrop _, systemResetChannel_bathHeat H _ _, ?_⟩
  rw [systemResetChannel_entropyDrop, systemResetChannel_bathHeat, mul_zero]
  exact Real.log_pos one_lt_two

theorem not_landauer_without_unitary [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ) :
    ¬ ∀ (Φ : CPTPMap (Fin 2 × dB) (Fin 2 × dB)) (ρ_SR : MState (Fin 2 × dB)),
      IsUncorrelated ρ_SR → HasGibbsBath β H ρ_SR →
      entropyDrop Φ ρ_SR ≤ β * channelBathHeat H Φ ρ_SR := by
  intro h
  obtain ⟨hUncorr, hGibbs, _, _, _, hviol⟩ := refutation_drop_unitary β H
  exact absurd (h _ _ hUncorr hGibbs) (not_le.mpr hviol)

end RefutationDropUnitary

section SharpnessSummary

theorem landauer_three_assumptions_pairwise_sharp {β : ℝ} (hβ : 0 < β) :
    (∀ (Φ : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (ρ_SR : MState (Fin 2 × Fin 2)),
      IsUncorrelated ρ_SR → HasGibbsBath β qubitHamiltonian ρ_SR → IsUnitaryChannel Φ →
      entropyDrop Φ ρ_SR ≤ β * channelBathHeat qubitHamiltonian Φ ρ_SR) ∧
    (∃ (Φ : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (ρ_SR : MState (Fin 2 × Fin 2)),
      ¬ IsUncorrelated ρ_SR ∧ HasGibbsBath β qubitHamiltonian ρ_SR ∧ IsUnitaryChannel Φ ∧
      0 < entropyDrop Φ ρ_SR ∧ channelBathHeat qubitHamiltonian Φ ρ_SR < 0 ∧
      β * channelBathHeat qubitHamiltonian Φ ρ_SR < entropyDrop Φ ρ_SR) ∧
    (∃ (Φ : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (ρ_SR : MState (Fin 2 × Fin 2)),
      IsUncorrelated ρ_SR ∧ ¬ HasGibbsBath β qubitHamiltonian ρ_SR ∧
      HasFullRankBath ρ_SR ∧ IsUnitaryChannel Φ ∧
      0 < entropyDrop Φ ρ_SR ∧ channelBathHeat qubitHamiltonian Φ ρ_SR < 0 ∧
      β * channelBathHeat qubitHamiltonian Φ ρ_SR < entropyDrop Φ ρ_SR) ∧
    (∃ (Φ : CPTPMap (Fin 2 × Fin 2) (Fin 2 × Fin 2)) (ρ_SR : MState (Fin 2 × Fin 2)),
      IsUncorrelated ρ_SR ∧ HasGibbsBath β qubitHamiltonian ρ_SR ∧ ¬ IsUnitaryChannel Φ ∧
      entropyDrop Φ ρ_SR = Real.log 2 ∧ channelBathHeat qubitHamiltonian Φ ρ_SR = 0 ∧
      β * channelBathHeat qubitHamiltonian Φ ρ_SR < entropyDrop Φ ρ_SR) := by
  refine ⟨fun Φ ρ_SR h1 h2 h3 =>
      landauer_bound_of_three_assumptions β qubitHamiltonian Φ ρ_SR h1 h2 h3,
    ?_, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, _, h5, h6, h7⟩ := refutation_drop_uncorrelated hβ
    exact ⟨_, _, h1, h2, h3, h5, h6, h7⟩
  · exact ⟨_, _, refutation_drop_gibbs_fullRank hβ⟩
  · exact ⟨_, _, refutation_drop_unitary β qubitHamiltonian⟩

end SharpnessSummary

assert_no_sorry landauer_bound_of_three_assumptions
assert_pure_kernel landauer_bound_of_three_assumptions
assert_no_sorry correlated_reeb_wolf_heat_identity
assert_pure_kernel correlated_reeb_wolf_heat_identity
assert_no_sorry correlated_landauer_lower_bound
assert_pure_kernel correlated_landauer_lower_bound
assert_no_sorry thermalPurificationKet_isEntangled
assert_pure_kernel thermalPurificationKet_isEntangled
assert_no_sorry entangledGibbsState_hasGibbsBath
assert_pure_kernel entangledGibbsState_hasGibbsBath
assert_no_sorry entangledGibbsState_mutualInfo
assert_pure_kernel entangledGibbsState_mutualInfo
assert_no_sorry entangledGibbsState_not_uncorrelated
assert_pure_kernel entangledGibbsState_not_uncorrelated
assert_no_sorry entangledCooling_finalState
assert_pure_kernel entangledCooling_finalState
assert_no_sorry entangledCooling_erases_system
assert_pure_kernel entangledCooling_erases_system
assert_no_sorry entangledCooling_entropyDrop
assert_pure_kernel entangledCooling_entropyDrop
assert_no_sorry entangledCooling_bathHeat
assert_pure_kernel entangledCooling_bathHeat
assert_no_sorry refutation_drop_uncorrelated
assert_pure_kernel refutation_drop_uncorrelated
assert_no_sorry not_landauer_without_uncorrelated
assert_pure_kernel not_landauer_without_uncorrelated
assert_no_sorry invertedBath_population_inverted
assert_pure_kernel invertedBath_population_inverted
assert_no_sorry invertedBath_not_gibbs
assert_pure_kernel invertedBath_not_gibbs
assert_no_sorry invertedBath_swap_bathHeat
assert_pure_kernel invertedBath_swap_bathHeat
assert_no_sorry invertedBath_swap_beta_heat_le_neg_drop
assert_pure_kernel invertedBath_swap_beta_heat_le_neg_drop
assert_no_sorry refutation_drop_gibbs_fullRank
assert_pure_kernel refutation_drop_gibbs_fullRank
assert_no_sorry not_landauer_without_gibbs_bath
assert_pure_kernel not_landauer_without_gibbs_bath
assert_no_sorry refutation_drop_gibbs_excited
assert_pure_kernel refutation_drop_gibbs_excited
assert_no_sorry resetKraus_complete
assert_pure_kernel resetKraus_complete
assert_no_sorry systemResetChannel_apply
assert_pure_kernel systemResetChannel_apply
assert_no_sorry systemResetChannel_not_unitary
assert_pure_kernel systemResetChannel_not_unitary
assert_no_sorry refutation_drop_unitary
assert_pure_kernel refutation_drop_unitary
assert_no_sorry not_landauer_without_unitary
assert_pure_kernel not_landauer_without_unitary
assert_no_sorry landauer_three_assumptions_pairwise_sharp
assert_pure_kernel landauer_three_assumptions_pairwise_sharp

end PhysProof.InformationThermodynamics.LandauerAssumptionRefutations
