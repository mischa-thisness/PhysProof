import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
import PhysProof.Foundations.Awareness.Thermo
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import PhysProof.Util.AssertPureKernel

/-! Thermo Quantum Landauer — Establishes that for a fair qubit, a finite Gibbs bath at temperature T > 0 (inverse temperature 1/(k_B T) with the CODATA k_B of Thermo.lean). -/

set_option linter.style.longLine false

noncomputable section
open scoped RealInnerProductSpace Matrix ComplexOrder MatrixOrder
open Filter Topology

namespace PhysProof.Awareness

open PhysProof.QuantumLandauerErasure

theorem gibbsState_smul {dB : Type*} [Fintype dB] [DecidableEq dB] [Nonempty dB]
    (β ε : ℝ) (H : HermitianMat dB ℂ) :
    gibbsState β (ε • H) = gibbsState (β * ε) H := by
  have h : (-β) • (ε • H) = (-(β * ε)) • H := by
    rw [smul_smul]; ring_nf
  apply MState.ext
  change (partitionFunction β (ε • H))⁻¹ • ((-β) • (ε • H)).exp =
    (partitionFunction (β * ε) H)⁻¹ • ((-(β * ε)) • H).exp
  rw [partitionFunction, partitionFunction, h]

def qubitWeight (b : ℝ) (i : Fin 2) : ℝ :=
  (partitionFunction b qubitHamiltonian)⁻¹ * Real.exp (-b * ![(0 : ℝ), 1] i)

theorem qubitWeight_nonneg (b : ℝ) (i : Fin 2) : 0 ≤ qubitWeight b i :=
  mul_nonneg (inv_nonneg.mpr (partitionFunction_pos b qubitHamiltonian).le) (Real.exp_pos _).le

theorem qubitWeight_sum (b : ℝ) : qubitWeight b 0 + qubitWeight b 1 = 1 := by
  have h := (gibbsState b qubitHamiltonian).tr
  rw [gibbs_qubit_M, HermitianMat.trace_diagonal, Fin.sum_univ_two] at h
  exact h

theorem qubitWeight_one_eq (b : ℝ) : qubitWeight b 1 = Real.exp (-b) * qubitWeight b 0 := by
  simp only [qubitWeight, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, mul_one,
    Real.exp_zero]
  ring

theorem Sᵥₙ_gibbs_qubit (b : ℝ) :
    Sᵥₙ (gibbsState b qubitHamiltonian) =
      Real.negMulLog (qubitWeight b 0) + Real.negMulLog (qubitWeight b 1) := by
  rw [Sᵥₙ_eq_trace_cfc, gibbs_qubit_M, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal,
    Fin.sum_univ_two]
  rfl

theorem qubitWeight_one_le (b : ℝ) : qubitWeight b 1 ≤ Real.exp (-b) := by
  rw [qubitWeight_one_eq]
  have h0 := qubitWeight_nonneg b 1
  have h1 := qubitWeight_sum b
  have hle : qubitWeight b 0 ≤ 1 := by linarith
  calc Real.exp (-b) * qubitWeight b 0 ≤ Real.exp (-b) * 1 :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
    _ = Real.exp (-b) := mul_one _

theorem qubitWeight_one_tendsto :
    Tendsto (fun b => qubitWeight b 1) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    Real.tendsto_exp_neg_atTop_nhds_zero (fun b => qubitWeight_nonneg b 1) qubitWeight_one_le

theorem qubitWeight_zero_tendsto :
    Tendsto (fun b => qubitWeight b 0) atTop (𝓝 1) := by
  have h : (fun b => qubitWeight b 0) = fun b => 1 - qubitWeight b 1 := by
    funext b; have := qubitWeight_sum b; linarith
  rw [h]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub qubitWeight_one_tendsto

theorem Sᵥₙ_gibbs_qubit_tendsto :
    Tendsto (fun b => Sᵥₙ (gibbsState b qubitHamiltonian)) atTop (𝓝 0) := by
  simp_rw [Sᵥₙ_gibbs_qubit]
  have h0 := (Real.continuous_negMulLog.tendsto 1).comp qubitWeight_zero_tendsto
  have h1 := (Real.continuous_negMulLog.tendsto 0).comp qubitWeight_one_tendsto
  simpa using h0.add h1

theorem swap_residual_entropy_tendsto_zero {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun ε : ℝ => Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
      (gibbsState β (ε • qubitHamiltonian))).traceRight) atTop (𝓝 0) := by
  simp_rw [swap_traceRight, gibbsState_smul]
  exact Sᵥₙ_gibbs_qubit_tendsto.comp (tendsto_id.const_mul_atTop hβ)

theorem kB_real_pos : (0 : ℝ) < (kB_J_per_K : ℝ) := by norm_num [kB_J_per_K]

def invTemp (T : ℝ) : ℝ := 1 / ((kB_J_per_K : ℝ) * T)

theorem invTemp_pos {T : ℝ} (hT : 0 < T) : 0 < invTemp T :=
  one_div_pos.mpr (mul_pos kB_real_pos hT)

section protocols

variable {dB : Type*} [Fintype dB] [DecidableEq dB] [Nonempty dB]

def residualEntropy (T : ℝ) (H : HermitianMat dB ℂ) (U : 𝐔[Fin 2 × dB]) : ℝ :=
  Sᵥₙ (finalState U MState.uniform (gibbsState (invTemp T) H)).traceRight

def erasureHeat (T : ℝ) (H : HermitianMat dB ℂ) (U : 𝐔[Fin 2 × dB]) : ℝ :=
  bathHeat H U MState.uniform (gibbsState (invTemp T) H)

def quantumErasureFloor (T : ℝ) (H : HermitianMat dB ℂ) (U : 𝐔[Fin 2 × dB]) : ℝ :=
  (kB_J_per_K : ℝ) * T * (Real.log 2 - residualEntropy T H U)

theorem quantumErasureFloor_le_heat {T : ℝ} (hT : 0 < T) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) : quantumErasureFloor T H U ≤ erasureHeat T H U := by
  have h := quantum_landauer_heat_bound_of_pos (invTemp_pos hT) H U MState.uniform
  rw [Sᵥₙ_uniform_qubit, invTemp, one_div, div_inv_eq_mul] at h
  unfold quantumErasureFloor residualEntropy erasureHeat invTemp
  rw [one_div]
  linarith

theorem quantumErasureFloor_le_kTln2 {T : ℝ} (hT : 0 ≤ T) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) : quantumErasureFloor T H U ≤ (kB_J_per_K : ℝ) * T * Real.log 2 :=
  mul_le_mul_of_nonneg_left (sub_le_self _ (Sᵥₙ_nonneg _)) (mul_nonneg kB_real_pos.le hT)

theorem quantumErasureFloor_le_landauer {T : ℝ} (hT : 0 < T) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) :
    quantumErasureFloor T H U ≤ erasureHeat T H U ∧
      quantumErasureFloor T H U ≤ (kB_J_per_K : ℝ) * T * Real.log 2 :=
  ⟨quantumErasureFloor_le_heat hT H U, quantumErasureFloor_le_kTln2 hT.le H U⟩

theorem erasure_quality_needed {T E : ℝ} (hT : 0 < T)
    (hE : E < (kB_J_per_K : ℝ) * T * Real.log 2) (H : HermitianMat dB ℂ) (U : 𝐔[Fin 2 × dB])
    (hQ : erasureHeat T H U ≤ E) :
    0 < Real.log 2 - E / ((kB_J_per_K : ℝ) * T) ∧
      Real.log 2 - E / ((kB_J_per_K : ℝ) * T) ≤ residualEntropy T H U := by
  have hkT : 0 < (kB_J_per_K : ℝ) * T := mul_pos kB_real_pos hT
  have hF := (quantumErasureFloor_le_heat hT H U).trans hQ
  unfold quantumErasureFloor at hF
  constructor
  · rw [sub_pos, div_lt_iff₀ hkT]
    linarith
  · have : Real.log 2 - residualEntropy T H U ≤ E / ((kB_J_per_K : ℝ) * T) := by
      rw [le_div_iff₀ hkT]; linarith
    linarith

end protocols

theorem posDef_of_ker_bot {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d)
    (h : ρ.M.ker = ⊥) : ρ.M.mat.PosDef := by
  have : ρ.M.NonSingular := HermitianMat.nonSingular_iff_ker_bot.mpr h
  exact (HermitianMat.nonSingular_iff_posDef_of_PSD ρ.nonneg).mp this

theorem Sᵥₙ_pos_of_posDef_qubit (σ : MState (Fin 2)) (h : σ.M.mat.PosDef) : 0 < Sᵥₙ σ := by
  have hS : Sᵥₙ σ = ∑ i, Real.negMulLog (σ.M.H.eigenvalues i) := rfl
  have hsum : ∑ i, σ.M.H.eigenvalues i = 1 := by
    rw [HermitianMat.sum_eigenvalues_eq_trace, σ.tr]
  rw [Fin.sum_univ_two] at hsum
  have h0 : 0 < σ.M.H.eigenvalues 0 := h.eigenvalues_pos 0
  have h1 : 0 < σ.M.H.eigenvalues 1 := h.eigenvalues_pos 1
  have key : ∀ x : ℝ, 0 < x → x < 1 → 0 < Real.negMulLog x := fun x hx0 hx1 => by
    have := Real.mul_log_neg hx0 hx1
    change 0 < -x * Real.log x
    linarith [neg_mul x (Real.log x)]
  rw [hS, Fin.sum_univ_two]
  exact add_pos (key _ h0 (by linarith)) (key _ h1 (by linarith))

section rank

variable {dB : Type*} [Fintype dB] [DecidableEq dB] [Nonempty dB]

theorem finalState_traceRight_posDef (β : ℝ) (H : HermitianMat dB ℂ) (U : 𝐔[Fin 2 × dB]) :
    (finalState U MState.uniform (gibbsState β H)).traceRight.M.mat.PosDef := by
  have hu := posDef_of_ker_bot _ (uniform_ker (d := Fin 2))
  have hg := posDef_of_ker_bot _ (gibbsState_ker β H)
  have hprod : ((MState.uniform : MState (Fin 2)) ⊗ᴹ gibbsState β H).M.mat.PosDef :=
    HermitianMat.PosDef_kronecker _ _ hu hg
  have hU : (finalState U MState.uniform (gibbsState β H)).M.mat.PosDef :=
    HermitianMat.conj_posDef hprod (Unitary.toUnits U).isUnit
  exact PosDef_traceRight _ hU

theorem residualEntropy_pos (T : ℝ) (H : HermitianMat dB ℂ) (U : 𝐔[Fin 2 × dB]) :
    0 < residualEntropy T H U :=
  Sᵥₙ_pos_of_posDef_qubit _ (finalState_traceRight_posDef _ H U)

theorem quantumErasureFloor_lt_kTln2 {T : ℝ} (hT : 0 < T) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) : quantumErasureFloor T H U < (kB_J_per_K : ℝ) * T * Real.log 2 :=
  mul_lt_mul_of_pos_left (sub_lt_self _ (residualEntropy_pos T H U)) (mul_pos kB_real_pos hT)

end rank

def erasureFloors (T : ℝ) : Set ℝ :=
  {x | ∃ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
    quantumErasureFloor T H U = x}

theorem swap_floor_eq (T ε : ℝ) :
    quantumErasureFloor T (ε • qubitHamiltonian) (swapUnitary (Fin 2)) =
      (kB_J_per_K : ℝ) * T * (Real.log 2 - Sᵥₙ (gibbsState (invTemp T * ε) qubitHamiltonian)) := by
  rw [quantumErasureFloor, residualEntropy, swap_traceRight, gibbsState_smul]

theorem swap_floor_mem (T ε : ℝ) :
    quantumErasureFloor T (ε • qubitHamiltonian) (swapUnitary (Fin 2)) ∈ erasureFloors T :=
  ⟨1, ε • qubitHamiltonian, swapUnitary (Fin 2), rfl⟩

theorem swap_floor_tendsto {T : ℝ} (hT : 0 < T) :
    Tendsto (fun ε : ℝ => quantumErasureFloor T (ε • qubitHamiltonian) (swapUnitary (Fin 2)))
      atTop (𝓝 ((kB_J_per_K : ℝ) * T * Real.log 2)) := by
  have h := swap_residual_entropy_tendsto_zero (invTemp_pos hT)
  have h2 := (tendsto_const_nhds (x := Real.log 2)).sub h
  have h3 := h2.const_mul ((kB_J_per_K : ℝ) * T)
  simpa [quantumErasureFloor, residualEntropy] using h3

theorem landauer_floor_isLUB {T : ℝ} (hT : 0 < T) :
    IsLUB (erasureFloors T) ((kB_J_per_K : ℝ) * T * Real.log 2) := by
  refine ⟨?_, ?_⟩
  · rintro x ⟨n, H, U, rfl⟩
    exact quantumErasureFloor_le_kTln2 hT.le H U
  · intro b hb
    exact le_of_tendsto' (swap_floor_tendsto hT) (fun ε => hb (swap_floor_mem T ε))

theorem landauer_floor_not_attained {T : ℝ} (hT : 0 < T) :
    (kB_J_per_K : ℝ) * T * Real.log 2 ∉ erasureFloors T := by
  rintro ⟨n, H, U, h⟩
  exact (quantumErasureFloor_lt_kTln2 hT H U).ne h

theorem exists_floor_gt {T b : ℝ} (hT : 0 < T) (hb : b < (kB_J_per_K : ℝ) * T * Real.log 2) :
    ∃ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
      b < quantumErasureFloor T H U := by
  obtain ⟨c, ⟨n, H, U, rfl⟩, hbc, -⟩ := (landauer_floor_isLUB hT).exists_between hb
  exact ⟨n, H, U, hbc⟩

theorem exists_protocol_heat_gt {T b : ℝ} (hT : 0 < T)
    (hb : b < (kB_J_per_K : ℝ) * T * Real.log 2) :
    ∃ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
      b < erasureHeat T H U := by
  obtain ⟨n, H, U, h⟩ := exists_floor_gt hT hb
  exact ⟨n, H, U, h.trans_le (quantumErasureFloor_le_heat hT H U)⟩

theorem landauer_real_iff_dominates_all_floors {T : ℝ} (hT : 0 < T) (E : ℝ) :
    (kB_J_per_K : ℝ) * T * Real.log 2 ≤ E ↔
      ∀ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
        quantumErasureFloor T H U ≤ E := by
  rw [isLUB_le_iff (landauer_floor_isLUB hT)]
  constructor
  · intro h n H U
    exact h ⟨n, H, U, rfl⟩
  · rintro h x ⟨n, H, U, rfl⟩
    exact h n H U

theorem LandauerAccounted.dominates_all_floors {P : PhysicalSystem} {A : ThermoAccounting P}
    (h : LandauerAccounted A) (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ)
    (U : 𝐔[Fin 2 × Fin (n + 1)]) :
    quantumErasureFloor (A.temperature_K : ℝ) H U ≤ (A.energyPerErasure_J : ℝ) :=
  (landauer_real_iff_dominates_all_floors (by exact_mod_cast h.1) _).mp h.real_bound n H U

theorem inner_diagonal_diagonal {d : Type*} [Fintype d] [DecidableEq d] (f g : d → ℝ) :
    ⟪(HermitianMat.diagonal ℂ f : HermitianMat d ℂ), HermitianMat.diagonal ℂ g⟫ =
      ∑ i, f i * g i := by
  rw [← HermitianMat.conj_one (HermitianMat.diagonal ℂ g),
    PhysProof.QuantumDarwinism.SpectrumBroadcastQuantumCriterion.inner_diagonal_conj]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem swap_heat_eq (T ε : ℝ) :
    erasureHeat T (ε • qubitHamiltonian) (swapUnitary (Fin 2)) =
      ε * (1 / 2 - qubitWeight (invTemp T * ε) 1) := by
  rw [erasureHeat, bathHeat, swap_traceLeft, gibbsState_smul, MState.exp_val, MState.exp_val,
    HermitianMat.inner_smul_right, HermitianMat.inner_smul_right, gibbs_qubit_M,
    MState.uniform, MState.coe_ofClassical, qubitHamiltonian, inner_diagonal_diagonal,
    inner_diagonal_diagonal, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [qubitWeight, Fin.isValue, ProbDistribution.uniform_def, Finset.card_univ,
    Fintype.card_fin, Nat.cast_ofNat, one_div, Matrix.cons_val_zero, mul_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, zero_add, Nat.succ_eq_add_one,
    Nat.reduceAdd, Real.exp_zero]
  unfold qubitHamiltonian
  ring

theorem swap_heat_tendsto_atTop {T : ℝ} (hT : 0 < T) :
    Tendsto (fun ε : ℝ => erasureHeat T (ε • qubitHamiltonian) (swapUnitary (Fin 2)))
      atTop atTop := by
  have hβ := invTemp_pos hT
  have hexp : Tendsto (fun ε : ℝ => Real.exp (-(invTemp T * ε))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hβ)
  have hev : ∀ᶠ ε : ℝ in atTop, Real.exp (-(invTemp T * ε)) < 1 / 4 :=
    hexp.eventually (eventually_lt_nhds (by norm_num))
  have hlin : Tendsto (fun ε : ℝ => ε / 4) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [hev, eventually_ge_atTop 0] with ε h1 h2
  rw [swap_heat_eq]
  have hw := qubitWeight_one_le (invTemp T * ε)
  nlinarith

def idUnitary (dB : Type*) [Fintype dB] [DecidableEq dB] : 𝐔[Fin 2 × dB] :=
  permUnitary (Equiv.refl _)

section identity

variable {dB : Type*} [Fintype dB] [DecidableEq dB] [Nonempty dB]

omit [Nonempty dB] in
theorem finalState_idUnitary (ρ : MState (Fin 2)) (γ : MState dB) :
    finalState (idUnitary dB) ρ γ = ρ ⊗ᴹ γ := by
  rw [finalState, idUnitary, U_conj_permUnitary, MState.relabel_refl]

theorem identity_residualEntropy (T : ℝ) (H : HermitianMat dB ℂ) :
    residualEntropy T H (idUnitary dB) = Real.log 2 := by
  rw [residualEntropy, finalState_idUnitary, MState.traceRight_prod_eq, Sᵥₙ_uniform_qubit]

theorem identity_heat (T : ℝ) (H : HermitianMat dB ℂ) :
    erasureHeat T H (idUnitary dB) = 0 := by
  rw [erasureHeat, bathHeat, finalState_idUnitary, MState.traceLeft_prod_eq, sub_self]

theorem identity_floor (T : ℝ) (H : HermitianMat dB ℂ) :
    quantumErasureFloor T H (idUnitary dB) = 0 := by
  rw [quantumErasureFloor, identity_residualEntropy, sub_self, mul_zero]

end identity

theorem bare_landauer_fails {T : ℝ} (hT : 0 < T) :
    ¬ ∀ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
      (kB_J_per_K : ℝ) * T * Real.log 2 ≤ erasureHeat T H U := by
  intro h
  have h0 := h 0 0 (idUnitary _)
  rw [identity_heat] at h0
  have : 0 < (kB_J_per_K : ℝ) * T * Real.log 2 :=
    mul_pos (mul_pos kB_real_pos hT) (Real.log_pos one_lt_two)
  linarith

theorem upper_bound_fails_negative_temperature :
    (kB_J_per_K : ℝ) * (-1) * Real.log 2 ∉ upperBounds (erasureFloors (-1)) := by
  intro h
  have h0 : (0 : ℝ) ≤ (kB_J_per_K : ℝ) * (-1) * Real.log 2 :=
    h ⟨0, 0, idUnitary _, identity_floor (-1) 0⟩
  have : 0 < (kB_J_per_K : ℝ) * Real.log 2 := mul_pos kB_real_pos (Real.log_pos one_lt_two)
  linarith

theorem exact_erasure_impossible (T : ℝ) :
    ¬ ∃ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
      residualEntropy T H U = 0 := by
  rintro ⟨n, H, U, h⟩
  exact (residualEntropy_pos T H U).ne' h

theorem entropy_pos_needs_posDef : ¬ ∀ σ : MState (Fin 2), 0 < Sᵥₙ σ := by
  intro h
  have := h pureBath
  rw [Sᵥₙ_pureBath] at this
  exact lt_irrefl _ this

theorem swap_pureBath_residual_zero :
    Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform pureBath).traceRight = 0 := by
  rw [swap_traceRight, Sᵥₙ_pureBath]

example (β : ℝ) (H : HermitianMat (Fin 2) ℂ) : pureBath ≠ gibbsState β H :=
  pureBath_ne_gibbsState β H

theorem swap_residual_needs_pos_beta :
    ¬ Tendsto (fun ε : ℝ => Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform
      (gibbsState 0 (ε • qubitHamiltonian))).traceRight) atTop (𝓝 0) := by
  simp_rw [swap_traceRight, gibbsState_smul, zero_mul]
  intro h
  have hpos : 0 < Sᵥₙ (gibbsState 0 qubitHamiltonian) :=
    Sᵥₙ_pos_of_posDef_qubit _ (posDef_of_ker_bot _ (gibbsState_ker 0 _))
  have h0 := tendsto_nhds_unique tendsto_const_nhds h
  linarith

theorem log_two_lt_6931471807 : Real.log 2 < 6931471807 / 10 ^ 10 := by
  have h := (abs_le.mp Real.log_two_near_10).2
  calc Real.log 2 ≤ 287209 / 414355 + 1 / 10 ^ 10 := by linarith
    _ < 6931471807 / 10 ^ 10 := by norm_num

def bracketGapAccounting : ThermoAccounting bfSubstrate where
  temperature_K := 295
  energyPerErasure_J := kB_J_per_K * 295 * (6931471807 / 10 ^ 10)
  erasuresPerStep := 1
  storedBits := 10 ^ 12
  radius_m := 1 / 10
  mass_kg := 1
  temp_matches := by norm_num [bfSubstrate]

theorem bracketGap_dominates_all_floors (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ)
    (U : 𝐔[Fin 2 × Fin (n + 1)]) :
    quantumErasureFloor (bracketGapAccounting.temperature_K : ℝ) H U ≤
      (bracketGapAccounting.energyPerErasure_J : ℝ) := by
  refine (landauer_real_iff_dominates_all_floors
    (show (0 : ℝ) < ((295 : ℚ) : ℝ) by norm_num) _).mp ?_ n H U
  change (kB_J_per_K : ℝ) * ((295 : ℚ) : ℝ) * Real.log 2 ≤
    ((kB_J_per_K * 295 * (6931471807 / 10 ^ 10) : ℚ) : ℝ)
  push_cast
  exact mul_le_mul_of_nonneg_left log_two_lt_6931471807.le
    (mul_nonneg kB_real_pos.le (by norm_num))

theorem bracketGap_not_accounted : ¬ LandauerAccounted bracketGapAccounting := by
  rintro ⟨-, -, h⟩
  have h' : kB_J_per_K * 295 * ln2_ub ≤ kB_J_per_K * 295 * (6931471807 / 10 ^ 10) := h
  norm_num [kB_J_per_K, ln2_ub] at h'

theorem dominates_all_floors_not_landauerAccounted :
    ∃ A : ThermoAccounting bfSubstrate,
      (∀ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
        quantumErasureFloor (A.temperature_K : ℝ) H U ≤ (A.energyPerErasure_J : ℝ)) ∧
      ¬ LandauerAccounted A :=
  ⟨bracketGapAccounting, bracketGap_dominates_all_floors, bracketGap_not_accounted⟩

example : IsLUB (erasureFloors 295) ((kB_J_per_K : ℝ) * 295 * Real.log 2) :=
  landauer_floor_isLUB (by norm_num)

example : quantumErasureFloor ((bfThermo.temperature_K : ℚ) : ℝ) qubitHamiltonian
      (swapUnitary (Fin 2)) ≤ ((bfThermo.energyPerErasure_J : ℚ) : ℝ) :=
  bfThermo_landauer.dominates_all_floors 1 qubitHamiltonian (swapUnitary (Fin 2))

example : 0 < Real.log 2 - 0 / ((kB_J_per_K : ℝ) * 295) ∧
    Real.log 2 - 0 / ((kB_J_per_K : ℝ) * 295) ≤
      residualEntropy 295 (0 : HermitianMat (Fin 1) ℂ) (idUnitary (Fin 1)) :=
  erasure_quality_needed (by norm_num)
    (mul_pos (mul_pos kB_real_pos (by norm_num)) (Real.log_pos one_lt_two)) _ _
    (by rw [identity_heat])

example : ∃ (n : ℕ) (H : HermitianMat (Fin (n + 1)) ℂ) (U : 𝐔[Fin 2 × Fin (n + 1)]),
    (kB_J_per_K : ℝ) * 295 * Real.log 2 / 2 < erasureHeat 295 H U :=
  exists_protocol_heat_gt (by norm_num)
    (half_lt_self (mul_pos (mul_pos kB_real_pos (by norm_num)) (Real.log_pos one_lt_two)))

example : 0 < residualEntropy 295 qubitHamiltonian (swapUnitary (Fin 2)) :=
  residualEntropy_pos _ _ _

assert_pure_kernel gibbsState_smul
assert_pure_kernel qubitWeight
assert_pure_kernel qubitWeight_nonneg
assert_pure_kernel qubitWeight_sum
assert_pure_kernel qubitWeight_one_eq
assert_pure_kernel Sᵥₙ_gibbs_qubit
assert_pure_kernel qubitWeight_one_le
assert_pure_kernel qubitWeight_one_tendsto
assert_pure_kernel qubitWeight_zero_tendsto
assert_pure_kernel Sᵥₙ_gibbs_qubit_tendsto
assert_pure_kernel swap_residual_entropy_tendsto_zero
assert_pure_kernel kB_real_pos
assert_pure_kernel invTemp
assert_pure_kernel invTemp_pos
assert_pure_kernel residualEntropy
assert_pure_kernel erasureHeat
assert_pure_kernel quantumErasureFloor
assert_pure_kernel quantumErasureFloor_le_heat
assert_pure_kernel quantumErasureFloor_le_kTln2
assert_pure_kernel quantumErasureFloor_le_landauer
assert_pure_kernel erasure_quality_needed
assert_pure_kernel posDef_of_ker_bot
assert_pure_kernel Sᵥₙ_pos_of_posDef_qubit
assert_pure_kernel finalState_traceRight_posDef
assert_pure_kernel residualEntropy_pos
assert_pure_kernel quantumErasureFloor_lt_kTln2
assert_pure_kernel erasureFloors
assert_pure_kernel swap_floor_eq
assert_pure_kernel swap_floor_mem
assert_pure_kernel swap_floor_tendsto
assert_pure_kernel landauer_floor_isLUB
assert_pure_kernel landauer_floor_not_attained
assert_pure_kernel exists_floor_gt
assert_pure_kernel exists_protocol_heat_gt
assert_pure_kernel landauer_real_iff_dominates_all_floors
assert_pure_kernel LandauerAccounted.dominates_all_floors
assert_pure_kernel inner_diagonal_diagonal
assert_pure_kernel swap_heat_eq
assert_pure_kernel swap_heat_tendsto_atTop
assert_pure_kernel idUnitary
assert_pure_kernel finalState_idUnitary
assert_pure_kernel identity_residualEntropy
assert_pure_kernel identity_heat
assert_pure_kernel identity_floor
assert_pure_kernel bare_landauer_fails
assert_pure_kernel upper_bound_fails_negative_temperature
assert_pure_kernel exact_erasure_impossible
assert_pure_kernel entropy_pos_needs_posDef
assert_pure_kernel swap_pureBath_residual_zero
assert_pure_kernel swap_residual_needs_pos_beta
assert_pure_kernel log_two_lt_6931471807
assert_pure_kernel bracketGapAccounting
assert_pure_kernel bracketGap_dominates_all_floors
assert_pure_kernel bracketGap_not_accounted
assert_pure_kernel dominates_all_floors_not_landauerAccounted

end PhysProof.Awareness
