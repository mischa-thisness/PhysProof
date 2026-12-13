import PhysProof.Foundations.InformationThermodynamics.QuantumLandauerErasure
import PhysProof.QuantumInfo.SSA
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import PhysProof.Util.AssertPureKernel

/-! Quantum Landauer: a full-rank bath forbids exact erasure — Formalizes the rank argument that QuantumLandauerErasure.lean left in the docstring of quantum_landauer_qubit. -/

set_option linter.style.longLine false

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder

namespace PhysProof.QuantumLandauerFullRank

open PhysProof.QuantumLandauerErasure

variable {dS dB : Type*} [Fintype dS] [DecidableEq dS] [Fintype dB] [DecidableEq dB]

theorem prod_ker_eq_bot (ρ : MState dS) (γ : MState dB) (hρ : ρ.M.ker = ⊥)
    (hγ : γ.M.ker = ⊥) : (ρ ⊗ᴹ γ).M.ker = ⊥ := by
  have := ρ.nonempty
  have := γ.nonempty
  have : ρ.M.NonSingular := HermitianMat.nonSingular_iff_ker_bot.mpr hρ
  have : γ.M.NonSingular := HermitianMat.nonSingular_iff_ker_bot.mpr hγ
  change (HermitianMat.kronecker ρ.M γ.M).ker = ⊥
  exact HermitianMat.nonSingular_ker_bot

theorem U_conj_ker_eq_bot {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (U : 𝐔[d])
    (hρ : ρ.M.ker = ⊥) : (ρ.U_conj U).M.ker = ⊥ := by
  have : ρ.M.NonSingular := HermitianMat.nonSingular_iff_ker_bot.mpr hρ
  have hU : IsUnit (U : Matrix d d ℂ) := Unitary.isUnit_coe
  change (ρ.M.conj U.val).ker = ⊥
  exact HermitianMat.nonSingular_iff_ker_bot.mp (HermitianMat.nonSingular_conj hU)

theorem finalState_ker_eq_bot (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB)
    (hρ : ρ.M.ker = ⊥) (hγ : γ.M.ker = ⊥) : (finalState U ρ γ).M.ker = ⊥ :=
  U_conj_ker_eq_bot _ U (prod_ker_eq_bot ρ γ hρ hγ)

theorem traceRight_ker_eq_bot (ρ : MState (dS × dB)) (hρ : ρ.M.ker = ⊥) :
    ρ.traceRight.M.ker = ⊥ := by
  have : Nonempty dB := ρ.nonempty.map Prod.snd
  have hpd : ρ.M.mat.PosDef :=
    (HermitianMat.nonSingular_iff_posDef_of_PSD ρ.nonneg).mp
      (HermitianMat.nonSingular_iff_ker_bot.mpr hρ)
  exact HermitianMat.nonSingular_iff_ker_bot.mp
    (HermitianMat.nonSingular_of_posDef (PosDef_traceRight ρ.M hpd))

theorem traceRight_finalState_ker_eq_bot (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB)
    (hρ : ρ.M.ker = ⊥) (hγ : γ.M.ker = ⊥) : (finalState U ρ γ).traceRight.M.ker = ⊥ :=
  traceRight_ker_eq_bot _ (finalState_ker_eq_bot U ρ γ hρ hγ)

theorem negMulLog_pos_of_mem_Ioo {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    0 < Real.negMulLog x := by
  rw [Real.negMulLog, neg_mul]
  have := Real.log_neg h0 h1
  nlinarith

theorem Sᵥₙ_pos_of_ker_eq_bot {d : Type*} [Fintype d] [DecidableEq d] [Nontrivial d]
    (ρ : MState d) (hρ : ρ.M.ker = ⊥) : 0 < Sᵥₙ ρ := by
  have : ρ.M.NonSingular := HermitianMat.nonSingular_iff_ker_bot.mpr hρ
  have hne := HermitianMat.nonSingular_eigenvalue_ne_zero (A := ρ.M)
  have hnn : ∀ i, 0 ≤ ρ.M.H.eigenvalues i := fun i => ρ.psd.eigenvalues_nonneg i
  have hpos : ∀ i, 0 < ρ.M.H.eigenvalues i := fun i => lt_of_le_of_ne (hnn i) (hne i).symm
  have hsum : ∑ i, ρ.M.H.eigenvalues i = 1 := by
    rw [HermitianMat.sum_eigenvalues_eq_trace, ρ.tr]
  obtain ⟨i, j, hij⟩ := exists_pair_ne d
  have hlt : ρ.M.H.eigenvalues i < 1 := by
    rw [← hsum]
    have := Finset.add_le_sum (s := Finset.univ) (f := ρ.M.H.eigenvalues) (fun k _ => hnn k)
      (Finset.mem_univ i) (Finset.mem_univ j) hij
    linarith [hpos j]
  rw [Sᵥₙ, Hₛ]
  have hterm : 0 < H₁ (ρ.spectrum.prob i) := by
    rw [H₁]
    exact negMulLog_pos_of_mem_Ioo (hpos i) hlt
  calc (0 : ℝ) < H₁ (ρ.spectrum.prob i) := hterm
    _ ≤ ∑ x, H₁ (ρ.spectrum.prob x) :=
      Finset.single_le_sum (f := fun x => H₁ (ρ.spectrum.prob x)) (fun k _ => H₁_nonneg _)
        (Finset.mem_univ i)

theorem Sᵥₙ_traceRight_finalState_pos [Nontrivial dS] (U : 𝐔[dS × dB]) (ρ : MState dS)
    (γ : MState dB) (hρ : ρ.M.ker = ⊥) (hγ : γ.M.ker = ⊥) :
    0 < Sᵥₙ (finalState U ρ γ).traceRight :=
  Sᵥₙ_pos_of_ker_eq_bot _ (traceRight_finalState_ker_eq_bot U ρ γ hρ hγ)

theorem entropy_drop_lt [Nontrivial dS] (U : 𝐔[dS × dB]) (ρ : MState dS) (γ : MState dB)
    (hρ : ρ.M.ker = ⊥) (hγ : γ.M.ker = ⊥) :
    Sᵥₙ ρ - Sᵥₙ (finalState U ρ γ).traceRight < Sᵥₙ ρ := by
  have := Sᵥₙ_traceRight_finalState_pos U ρ γ hρ hγ
  linarith

theorem quantum_landauer_qubit_strict (U : 𝐔[Fin 2 × dB]) (γ : MState dB)
    (hγ : γ.M.ker = ⊥) :
    Real.log 2 - Sᵥₙ (finalState U MState.uniform γ).traceRight < Real.log 2 := by
  have := Sᵥₙ_traceRight_finalState_pos U MState.uniform γ uniform_ker hγ
  linarith

theorem quantum_landauer_qubit_gibbs_strict [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) :
    Real.log 2 - Sᵥₙ (finalState U MState.uniform (gibbsState β H)).traceRight ≤
        β * bathHeat H U MState.uniform (gibbsState β H) ∧
      Real.log 2 - Sᵥₙ (finalState U MState.uniform (gibbsState β H)).traceRight <
        Real.log 2 :=
  ⟨quantum_landauer_qubit β H U, quantum_landauer_qubit_strict U _ (gibbsState_ker β H)⟩

theorem no_exact_erasure_full_rank [Nontrivial dS] (U : 𝐔[dS × dB]) (ρ : MState dS)
    (γ : MState dB) (hρ : ρ.M.ker = ⊥) (hγ : γ.M.ker = ⊥) :
    ¬ ∃ ψ : Ket dS, (finalState U ρ γ).traceRight = MState.pure ψ := by
  rintro ⟨ψ, hψ⟩
  have h := Sᵥₙ_traceRight_finalState_pos U ρ γ hρ hγ
  rw [hψ, Sᵥₙ_of_pure_zero] at h
  exact lt_irrefl 0 h

theorem no_exact_erasure_full_rank_bath (U : 𝐔[Fin 2 × dB]) (γ : MState dB)
    (hγ : γ.M.ker = ⊥) :
    ¬ ∃ ψ : Ket (Fin 2), (finalState U MState.uniform γ).traceRight = MState.pure ψ :=
  no_exact_erasure_full_rank U MState.uniform γ uniform_ker hγ

theorem no_exact_erasure_gibbs_bath [Nonempty dB] (β : ℝ) (H : HermitianMat dB ℂ)
    (U : 𝐔[Fin 2 × dB]) :
    ¬ ∃ ψ : Ket (Fin 2),
      (finalState U MState.uniform (gibbsState β H)).traceRight = MState.pure ψ :=
  no_exact_erasure_full_rank_bath U _ (gibbsState_ker β H)

theorem exp_log_of_posDef {d : Type*} [Fintype d] [DecidableEq d] (A : HermitianMat d ℂ)
    (hA : A.mat.PosDef) : A.log.exp = A := by
  rw [HermitianMat.exp, HermitianMat.log, HermitianMat.cfc_comp,
    HermitianMat.cfc_congr_of_posDef A hA (g := id) (fun x hx => by
      simp [Real.exp_log (show (0 : ℝ) < x from hx)])]
  exact HermitianMat.cfc_id A

theorem gibbsState_neg_log [Nonempty dB] (γ : MState dB) (hγ : γ.M.ker = ⊥) :
    gibbsState 1 (-γ.M.log) = γ := by
  have hpd : γ.M.mat.PosDef :=
    (HermitianMat.nonSingular_iff_posDef_of_PSD γ.nonneg).mp
      (HermitianMat.nonSingular_iff_ker_bot.mpr hγ)
  have hexp : ((-1 : ℝ) • -γ.M.log).exp = γ.M := by
    rw [neg_one_smul, neg_neg, exp_log_of_posDef _ hpd]
  have hZ : partitionFunction 1 (-γ.M.log) = 1 := by
    rw [partitionFunction, hexp, γ.tr]
  apply MState.ext
  change (partitionFunction 1 (-γ.M.log))⁻¹ • ((-1 : ℝ) • -γ.M.log).exp = γ.M
  rw [hZ, hexp, inv_one, one_smul]

theorem ker_eq_bot_iff_gibbs [Nonempty dB] (γ : MState dB) :
    γ.M.ker = ⊥ ↔ ∃ H : HermitianMat dB ℂ, γ = gibbsState 1 H :=
  ⟨fun h => ⟨-γ.M.log, (gibbsState_neg_log γ h).symm⟩,
    fun ⟨H, hH⟩ => hH ▸ gibbsState_ker 1 H⟩

theorem pureBath_eq_pure : pureBath = MState.pure (Ket.basis 0) := by
  apply MState.ext_m
  rw [pureBath_m]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [MState.pure_apply, Ket.basis, Ket.apply]

theorem pure_bath_swap_exact_erasure :
    (finalState (swapUnitary (Fin 2)) MState.uniform pureBath).traceRight =
      MState.pure (Ket.basis 0) := by
  rw [swap_traceRight, pureBath_eq_pure]

theorem no_exact_erasure_needs_full_rank_bath :
    ¬ ∀ (U : 𝐔[Fin 2 × Fin 2]) (γ : MState (Fin 2)),
      ¬ ∃ ψ : Ket (Fin 2), (finalState U MState.uniform γ).traceRight = MState.pure ψ :=
  fun h => h (swapUnitary (Fin 2)) pureBath ⟨Ket.basis 0, pure_bath_swap_exact_erasure⟩

theorem qubit_strict_needs_full_rank_bath :
    ¬ ∀ (U : 𝐔[Fin 2 × Fin 2]) (γ : MState (Fin 2)),
      Real.log 2 - Sᵥₙ (finalState U MState.uniform γ).traceRight < Real.log 2 := by
  intro h
  have h1 := h (swapUnitary (Fin 2)) pureBath
  rw [swap_traceRight, Sᵥₙ_pureBath, sub_zero] at h1
  exact lt_irrefl _ h1

def swapFirst (d e : Type*) : Equiv.Perm (d × (d × e)) where
  toFun x := (x.2.1, (x.1, x.2.2))
  invFun x := (x.2.1, (x.1, x.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

theorem prod_relabel_swapFirst {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (ρ σ : MState d) (τ : MState e) :
    (ρ ⊗ᴹ (σ ⊗ᴹ τ)).relabel (swapFirst d e) = σ ⊗ᴹ (ρ ⊗ᴹ τ) := by
  apply MState.ext_m
  ext x y
  change ((ρ.M.kronecker (σ.M.kronecker τ.M)).mat) ((swapFirst d e) x) ((swapFirst d e) y) =
    (σ.M.kronecker (ρ.M.kronecker τ.M)).mat x y
  simp only [HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply, swapFirst, Equiv.coe_fn_mk]
  ring

theorem finalState_swapFirst {d e : Type*} [Fintype d] [DecidableEq d] [Fintype e]
    [DecidableEq e] (ρ σ : MState d) (τ : MState e) :
    (finalState (permUnitary (swapFirst d e)) ρ (σ ⊗ᴹ τ)).traceRight = σ := by
  rw [finalState, U_conj_permUnitary, prod_relabel_swapFirst, MState.traceRight_prod_eq]

def halfPureBath : MState (Fin 2 × Fin 2) := pureBath ⊗ᴹ MState.uniform

theorem Sᵥₙ_halfPureBath : Sᵥₙ halfPureBath = Real.log 2 := by
  rw [halfPureBath, PhysProof.QuantumDarwinism.SpectrumBroadcastInformationLoss.entropy_product,
    Sᵥₙ_pureBath, Sᵥₙ_uniform_qubit, zero_add]

theorem halfPureBath_swap_exact_erasure :
    (finalState (permUnitary (swapFirst (Fin 2) (Fin 2))) MState.uniform
      halfPureBath).traceRight = MState.pure (Ket.basis 0) := by
  rw [halfPureBath, finalState_swapFirst, pureBath_eq_pure]

theorem halfPureBath_ker_ne_bot : halfPureBath.M.ker ≠ ⊥ := fun h =>
  no_exact_erasure_full_rank_bath _ halfPureBath h ⟨Ket.basis 0, halfPureBath_swap_exact_erasure⟩

theorem exact_erasure_does_not_need_pure_bath :
    ¬ ∀ (U : 𝐔[Fin 2 × (Fin 2 × Fin 2)]) (γ : MState (Fin 2 × Fin 2)),
      (∃ ψ : Ket (Fin 2), (finalState U MState.uniform γ).traceRight = MState.pure ψ) →
        Sᵥₙ γ = 0 := by
  intro h
  have h0 := h _ halfPureBath ⟨Ket.basis 0, halfPureBath_swap_exact_erasure⟩
  rw [Sᵥₙ_halfPureBath] at h0
  exact (Real.log_pos one_lt_two).ne' h0

theorem U_conj_one {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ρ.U_conj 1 = ρ := by
  apply MState.ext_m
  change ((1 : 𝐔[d]) : Matrix d d ℂ) * ρ.m * ((1 : 𝐔[d]) : Matrix d d ℂ)ᴴ = ρ.m
  simp

theorem pure_system_stays_pure (γ : MState dB) :
    (finalState 1 pureBath γ).traceRight = MState.pure (Ket.basis 0) := by
  rw [finalState, U_conj_one, MState.traceRight_prod_eq, pureBath_eq_pure]

theorem no_exact_erasure_needs_full_rank_system :
    ¬ ∀ (U : 𝐔[Fin 2 × Fin 2]) (ρ γ : MState (Fin 2)), γ.M.ker = ⊥ →
      ¬ ∃ ψ : Ket (Fin 2), (finalState U ρ γ).traceRight = MState.pure ψ :=
  fun h => h 1 pureBath MState.uniform uniform_ker ⟨Ket.basis 0, pure_system_stays_pure _⟩

theorem entropy_pos_needs_nontrivial :
    ¬ ∀ ρ : MState (Fin 1), ρ.M.ker = ⊥ → 0 < Sᵥₙ ρ := by
  intro h
  have h1 := h MState.uniform uniform_ker
  rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform] at h1
  simp at h1

theorem coinState_ker {p : Prob} (h0 : 0 < (p : ℝ)) (h1 : (p : ℝ) < 1) :
    (MState.ofClassical (ProbDistribution.coin p)).M.ker = ⊥ := by
  apply HermitianMat.nonSingular_iff_ker_bot.mp
  rw [HermitianMat.nonSingular_iff_det_ne_zero, MState.coe_ofClassical, HermitianMat.diagonal_mat,
    Matrix.det_diagonal, Fin.prod_univ_two]
  simp only [ProbDistribution.coin_val_zero, ProbDistribution.coin_val_one, Prob.coe_one_minus]
  have : (1 : ℝ) - p ≠ 0 := by linarith
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne') (Complex.ofReal_ne_zero.mpr this)

theorem no_uniform_gap (ε : ℝ) (hε : 0 < ε) :
    ∃ γ : MState (Fin 2), γ.M.ker = ⊥ ∧
      Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform γ).traceRight < ε := by
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    Real.binEntropy_continuous.continuousAt ε hε
  set x : ℝ := min (δ / 2) (1 / 2) with hx
  have hx0 : 0 < x := lt_min (by linarith) (by norm_num)
  have hx1 : x < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hxδ : x < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  let p : Prob := ⟨x, hx0.le, hx1.le⟩
  refine ⟨MState.ofClassical (ProbDistribution.coin p), coinState_ker hx0 hx1, ?_⟩
  rw [swap_traceRight, Sᵥₙ_ofClassical, Hₛ_coin]
  have hd : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx0]
    exact hxδ
  have := hball hd
  rw [Real.binEntropy_zero, Real.dist_eq, sub_zero] at this
  exact lt_of_le_of_lt (le_abs_self _) this

theorem no_bath_independent_gap :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (U : 𝐔[Fin 2 × Fin 2]) (γ : MState (Fin 2)), γ.M.ker = ⊥ →
      c ≤ Sᵥₙ (finalState U MState.uniform γ).traceRight := by
  rintro ⟨c, hc, h⟩
  obtain ⟨γ, hγ, hS⟩ := no_uniform_gap c hc
  exact absurd (h (swapUnitary (Fin 2)) γ hγ) (not_le.mpr hS)

theorem no_uniform_gap_gibbs (ε : ℝ) (hε : 0 < ε) :
    ∃ H : HermitianMat (Fin 2) ℂ,
      Sᵥₙ (finalState (swapUnitary (Fin 2)) MState.uniform (gibbsState 1 H)).traceRight < ε := by
  obtain ⟨γ, hγ, hS⟩ := no_uniform_gap ε hε
  exact ⟨-γ.M.log, by rw [gibbsState_neg_log γ hγ]; exact hS⟩

example : 0 < Sᵥₙ (finalState cnotUnitary MState.uniform (gibbsState 2 qubitHamiltonian)).traceRight :=
  Sᵥₙ_traceRight_finalState_pos _ _ _ uniform_ker (gibbsState_ker 2 qubitHamiltonian)

example : Real.log 2 -
      Sᵥₙ (finalState cnotUnitary MState.uniform (gibbsState 2 qubitHamiltonian)).traceRight <
    Real.log 2 :=
  (quantum_landauer_qubit_gibbs_strict 2 qubitHamiltonian cnotUnitary).2

example (U : 𝐔[Fin 2 × Fin 2]) : ¬ ∃ ψ : Ket (Fin 2), (finalState U MState.uniform
    (gibbsState (-1) qubitHamiltonian)).traceRight = MState.pure ψ :=
  no_exact_erasure_gibbs_bath (-1) qubitHamiltonian U

example (U : 𝐔[Fin 3 × Fin 2]) :
    (finalState U (MState.uniform : MState (Fin 3)) (MState.uniform : MState (Fin 2))).traceRight.M.ker = ⊥ :=
  traceRight_finalState_ker_eq_bot U _ _ uniform_ker uniform_ker

example : gibbsState 1 (-(MState.uniform : MState (Fin 2)).M.log) = MState.uniform :=
  gibbsState_neg_log _ uniform_ker

assert_pure_kernel prod_ker_eq_bot
assert_pure_kernel U_conj_ker_eq_bot
assert_pure_kernel finalState_ker_eq_bot
assert_pure_kernel traceRight_ker_eq_bot
assert_pure_kernel traceRight_finalState_ker_eq_bot
assert_pure_kernel negMulLog_pos_of_mem_Ioo
assert_pure_kernel Sᵥₙ_pos_of_ker_eq_bot
assert_pure_kernel Sᵥₙ_traceRight_finalState_pos
assert_pure_kernel entropy_drop_lt
assert_pure_kernel quantum_landauer_qubit_strict
assert_pure_kernel quantum_landauer_qubit_gibbs_strict
assert_pure_kernel no_exact_erasure_full_rank
assert_pure_kernel no_exact_erasure_full_rank_bath
assert_pure_kernel no_exact_erasure_gibbs_bath
assert_pure_kernel exp_log_of_posDef
assert_pure_kernel gibbsState_neg_log
assert_pure_kernel ker_eq_bot_iff_gibbs
assert_pure_kernel pureBath_eq_pure
assert_pure_kernel pure_bath_swap_exact_erasure
assert_pure_kernel no_exact_erasure_needs_full_rank_bath
assert_pure_kernel qubit_strict_needs_full_rank_bath
assert_pure_kernel swapFirst
assert_pure_kernel prod_relabel_swapFirst
assert_pure_kernel finalState_swapFirst
assert_pure_kernel halfPureBath
assert_pure_kernel Sᵥₙ_halfPureBath
assert_pure_kernel halfPureBath_swap_exact_erasure
assert_pure_kernel halfPureBath_ker_ne_bot
assert_pure_kernel exact_erasure_does_not_need_pure_bath
assert_pure_kernel U_conj_one
assert_pure_kernel pure_system_stays_pure
assert_pure_kernel no_exact_erasure_needs_full_rank_system
assert_pure_kernel entropy_pos_needs_nontrivial
assert_pure_kernel coinState_ker
assert_pure_kernel no_uniform_gap
assert_pure_kernel no_bath_independent_gap
assert_pure_kernel no_uniform_gap_gibbs

end PhysProof.QuantumLandauerFullRank
