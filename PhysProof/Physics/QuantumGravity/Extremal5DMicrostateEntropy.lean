import PhysProof.Physics.QuantumGravity.Extremal5DBlackHoleCounting
import PhysProof.QuantumInfo.Relative
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Extremal 5D Black Hole Microstate Entropy — Bridges `stateCount` to `-tr(ρ log ρ)` on maximally mixed `MState` and `A/(4G₅)`. Microstate count and string charge-radius relations stay inputs; gives a common type, not a reason. -/

noncomputable section

open Finset Filter Topology Matrix
open PhysProof.QuantumGravity.Extremal5DBlackHoleCounting
open scoped BigOperators ComplexOrder MatrixOrder RealInnerProductSpace

namespace PhysProof.QuantumGravity.Extremal5DMicrostateEntropy

section TraceAndMaxEntropy

private theorem uniform_M_eq_smul_one {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    0 < Fintype.card α ∧
    (MState.uniform : MState α).M =
      ((Fintype.card α : ℝ)⁻¹) • (1 : HermitianMat α ℂ) := by
  refine ⟨Fintype.card_pos, ?_⟩
  apply HermitianMat.ext
  rw [MState.uniform, MState.coe_ofClassical, HermitianMat.mat_smul, HermitianMat.mat_one,
    HermitianMat.diagonal_mat]
  ext i j
  by_cases h : i = j
  · subst h
    simp [ProbDistribution.uniform_def]
  · simp [h]

private theorem uniform_ker_bot {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    (MState.uniform : MState α).M.ker = ⊥ := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have _ : (1 : HermitianMat α ℂ).NonSingular := by
    rw [HermitianMat.nonSingular_iff_det_ne_zero]
    simp
  have : (MState.uniform : MState α).M.NonSingular := by
    rw [(uniform_M_eq_smul_one (α := α)).2]
    exact HermitianMat.nonSingular_smul (isUnit_iff_ne_zero.mpr (inv_ne_zero hcard.ne'))
  exact HermitianMat.nonSingular_iff_ker_bot.mp this

private theorem log_uniform_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] :
    0 < Fintype.card α ∧
    (MState.uniform : MState α).M.log =
      (-Real.log (Fintype.card α : ℝ)) • (1 : HermitianMat α ℂ) := by
  refine ⟨Fintype.card_pos, ?_⟩
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have _ : (1 : HermitianMat α ℂ).NonSingular := by
    rw [HermitianMat.nonSingular_iff_det_ne_zero]
    simp
  rw [(uniform_M_eq_smul_one (α := α)).2, HermitianMat.log_smul (inv_ne_zero hcard.ne'),
    HermitianMat.log_one, add_zero, Real.log_inv]

theorem Svn_eq_neg_re_trace_mul_log {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : MState α) :
    Sᵥₙ ρ = -(ρ.m * ρ.M.log.mat).trace.re ∧
      ((Sᵥₙ ρ : ℝ) : ℂ) = -(ρ.m * ρ.M.log.mat).trace := by
  have h1 : Sᵥₙ ρ = -⟪ρ.M, ρ.M.log⟫ := by
    rw [Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
  refine ⟨?_, ?_⟩
  · rw [h1, HermitianMat.inner_eq_re_trace]
  · rw [h1, Complex.ofReal_neg, HermitianMat.inner_eq_trace_rc]

theorem Svn_uniform_fin_eq_log (d : ℕ) (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let ρ : MState (Fin d) := MState.uniform
    Sᵥₙ ρ = Real.log (d : ℝ) ∧
      -(ρ.m * ρ.M.log.mat).trace.re = Real.log (d : ℝ) ∧
      (d : ℝ) • ρ.M = 1 := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let ρ : MState (Fin d) := MState.uniform
  have hS : Sᵥₙ ρ = Real.log (d : ℝ) := by
    dsimp only [ρ]
    rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ, Fintype.card_fin]
  have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨hS, ?_, ?_⟩
  · rw [← (Svn_eq_neg_re_trace_mul_log ρ).1, hS]
  · rw [(uniform_M_eq_smul_one (α := Fin d)).2, Fintype.card_fin, smul_smul,
      mul_inv_cancel₀ hdne, one_smul]

theorem Svn_fin_max_iff_uniform (d : ℕ) (hd : 0 < d) (ρ : MState (Fin d)) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let σ : MState (Fin d) := MState.uniform
    Sᵥₙ ρ ≤ Real.log (d : ℝ) ∧
      (Sᵥₙ ρ = Real.log (d : ℝ) ↔ ρ = σ) ∧
      ⟪ρ.M, ρ.M.log - σ.M.log⟫ = Real.log (d : ℝ) - Sᵥₙ ρ ∧
      qRelativeEnt ρ σ = ENNReal.ofReal (Real.log (d : ℝ) - Sᵥₙ ρ) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let σ : MState (Fin d) := MState.uniform
  have hker : σ.M.ker ≤ ρ.M.ker := by
    dsimp only [σ]
    rw [uniform_ker_bot]
    exact bot_le
  have hinner : ⟪ρ.M, ρ.M.log - σ.M.log⟫ = Real.log (d : ℝ) - Sᵥₙ ρ := by
    dsimp only [σ]
    rw [(log_uniform_eq (α := Fin d)).2, Fintype.card_fin, HermitianMat.inner_sub_left,
      HermitianMat.inner_smul_right, HermitianMat.inner_one, MState.tr,
      Sᵥₙ_eq_neg_trace_log, HermitianMat.inner_comm]
    ring
  have hnn : 0 ≤ ⟪ρ.M, ρ.M.log - σ.M.log⟫ := relative_inner_nonneg ρ σ hker
  have hiff : ⟪ρ.M, ρ.M.log - σ.M.log⟫ = 0 ↔ ρ = σ := relative_inner_eq_zero_iff ρ σ hker
  refine ⟨by linarith, ?_, hinner, ?_⟩
  · rw [← hiff, hinner]
    constructor <;> intro h <;> linarith
  · unfold qRelativeEnt
    rw [ite_eq_left hker, hinner]

theorem Svn_pure_fin_lt_uniform (d : ℕ) (hd : 1 < d) (ψ : Ket (Fin d)) :
    letI : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hd⟩⟩
    Sᵥₙ (MState.pure ψ) = 0 ∧
      0 < Real.log (d : ℝ) ∧
      Sᵥₙ (MState.pure ψ) < Sᵥₙ (MState.uniform : MState (Fin d)) ∧
      MState.pure ψ ≠ (MState.uniform : MState (Fin d)) := by
  let _ : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hd⟩⟩
  have h0 : Sᵥₙ (MState.pure ψ) = 0 := Sᵥₙ_of_pure_zero ψ
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hlog : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hunif : Sᵥₙ (MState.uniform : MState (Fin d)) = Real.log (d : ℝ) :=
    (Svn_uniform_fin_eq_log d (Nat.zero_lt_of_lt hd)).1
  refine ⟨h0, hlog, ?_, ?_⟩
  · rw [h0, hunif]
    exact hlog
  · intro heq
    have hS := congrArg Sᵥₙ heq
    rw [h0, hunif] at hS
    linarith

theorem uniform_U_conj_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U : 𝐔[α]) :
    (MState.uniform : MState α).U_conj U = MState.uniform := by
  apply MState.ext_m
  change U.val * (MState.uniform : MState α).m * U.valᴴ = (MState.uniform : MState α).m
  have hM : (MState.uniform : MState α).m =
      (((Fintype.card α : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix α α ℂ) := by
    have h1 := congrArg HermitianMat.mat (uniform_M_eq_smul_one (α := α)).2
    simpa only [MState.m, HermitianMat.mat_smul, HermitianMat.mat_one] using h1
  have hU : U.val * U.valᴴ = 1 := Unitary.coe_mul_star_self U
  rw [hM, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU]

theorem Svn_uniform_of_card_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (d : ℕ) (hcard : Fintype.card α = d) :
    0 < d ∧ Sᵥₙ (MState.uniform : MState α) = Real.log (d : ℝ) := by
  refine ⟨hcard ▸ Fintype.card_pos, ?_⟩
  rw [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform, Finset.card_univ, hcard]

end TraceAndMaxEntropy

section FiveDimMicrostateBridge

def microstateMaximallyMixed (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5) :
    MState (Fin (stateCount (Q1 * Q5) N)) :=
  letI : Nonempty (Fin (stateCount (Q1 * Q5) N)) :=
    ⟨⟨0, stateCount_pos (Q1 * Q5) N (Nat.mul_pos hQ1 hQ5)⟩⟩
  MState.uniform

def normalizedVonNeumannEntropy {d : ℕ} (ρ : MState (Fin d)) (N : ℕ) : ℝ :=
  Sᵥₙ ρ / Real.sqrt (N : ℝ)

def vonNeumannToBekensteinHawkingRatio {d : ℕ} (ρ : MState (Fin d))
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) : ℝ :=
  Sᵥₙ ρ / (horizonArea p / (4 * G5))

def relativeEntropyToMaxMixedRatio (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (ρ : MState (Fin (stateCount (Q1 * Q5) N)))
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) : ℝ :=
  ⟪ρ.M, ρ.M.log - (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log⟫ /
    (horizonArea p / (4 * G5))

theorem stateCount_one_eq_eight_mul (Q : ℕ) :
    stateCount Q 1 = 8 * Q := by
  have hpow : ∀ m : ℕ,
      PowerSeries.coeff 0 ((modeSeries 1) ^ m) = 1 ∧
      PowerSeries.coeff 1 ((modeSeries 1) ^ m) = 2 * m := by
    intro m
    induction m with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [pow_zero, PowerSeries.coeff_one]; rfl
      · rw [pow_zero, PowerSeries.coeff_one]; rfl
    | succ m ih =>
      rw [pow_succ']
      have hm0 : PowerSeries.coeff 0 (modeSeries 1) = 1 := by
        simp only [modeSeries, PowerSeries.coeff_mk, ite_true]
      have hm1 : PowerSeries.coeff 1 (modeSeries 1) = 2 := by
        simp only [modeSeries, PowerSeries.coeff_mk, Nat.one_ne_zero, ite_false, one_dvd, ite_true]
      refine ⟨?_, ?_⟩
      · rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          hm0, ih.1, one_mul]
      · rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun x y => PowerSeries.coeff x (modeSeries 1) *
            PowerSeries.coeff y ((modeSeries 1) ^ m))]
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
          Nat.sub_self, hm0, hm1, ih.1, ih.2]
        omega
  unfold stateCount coloredOverpartitionCount truncatedProduct
  have hIcc : Finset.Icc 1 1 = ({1} : Finset ℕ) := by decide
  rw [hIcc, Finset.prod_singleton, (hpow (4 * Q)).2]
  omega

theorem stateCount_ge_eight_mul (Q N : ℕ) (hN : 1 ≤ N) :
    8 * Q ≤ stateCount Q N := by
  by_cases hQ : Q = 0
  · subst hQ
    simp
  · have h1 : 1 ≤ 4 * Q := by omega
    have hmono := coloredOverpartitionCount_mono (4 * Q) h1 hN
    have hsc1 : coloredOverpartitionCount (4 * Q) 1 = 8 * Q := stateCount_one_eq_eight_mul Q
    simpa only [stateCount, hsc1] using hmono

theorem horizonArea_pos (p : FiveDimExtremalMetricParams) :
    0 < horizonArea p := by
  unfold horizonArea
  rw [unitThreeSphereVolume_eq]
  exact mul_pos (mul_pos (by norm_num) (pow_pos Real.pi_pos 2))
    (mul_pos (mul_pos p.hr1 p.hr5) p.hrN)

theorem microstateMaximallyMixed_entropy_eq_log_stateCount
    (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5) :
    0 < stateCount (Q1 * Q5) N ∧
    Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) =
      Real.log (stateCount (Q1 * Q5) N : ℝ) ∧
    -((microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).m *
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log.mat).trace.re =
      Real.log (stateCount (Q1 * Q5) N : ℝ) ∧
    (∀ U : 𝐔[Fin (stateCount (Q1 * Q5) N)],
      (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).U_conj U =
        microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) := by
  have hpos : 0 < stateCount (Q1 * Q5) N :=
    stateCount_pos (Q1 * Q5) N (Nat.mul_pos hQ1 hQ5)
  have hU := Svn_uniform_fin_eq_log (stateCount (Q1 * Q5) N) hpos
  refine ⟨hpos, hU.1, hU.2.1, fun U => ?_⟩
  unfold microstateMaximallyMixed
  let _ : Nonempty (Fin (stateCount (Q1 * Q5) N)) := ⟨⟨0, hpos⟩⟩
  exact uniform_U_conj_eq U

theorem microstateMaximallyMixed_normalized_Svn_tendsto
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5) :
    Tendsto
      (fun N : ℕ =>
        normalizedVonNeumannEntropy (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) N)
      atTop (𝓝 (2 * Real.pi * Real.sqrt ((Q1 * Q5 : ℕ) : ℝ))) := by
  have hQ : 1 ≤ Q1 * Q5 := Nat.mul_pos hQ1 hQ5
  have hbase := normalizedStateEntropy_tendsto (Q1 * Q5) hQ
  refine hbase.congr fun N => ?_
  unfold normalizedStateEntropy normalizedVonNeumannEntropy
  rw [(microstateMaximallyMixed_entropy_eq_log_stateCount Q1 Q5 N hQ1 hQ5).2.1]

theorem vonNeumannToBekensteinHawkingRatio_eq_negTraceLog_div
    {d : ℕ} (ρ : MState (Fin d)) (p : FiveDimExtremalMetricParams)
    (G5 : ℝ) (hG5 : 0 < G5) :
    0 < horizonArea p / (4 * G5) ∧
    vonNeumannToBekensteinHawkingRatio ρ p G5 =
      (-(ρ.m * ρ.M.log.mat).trace.re) / (horizonArea p / (4 * G5)) := by
  refine ⟨div_pos (horizonArea_pos p) (mul_pos (by norm_num) hG5), ?_⟩
  unfold vonNeumannToBekensteinHawkingRatio
  rw [(Svn_eq_neg_re_trace_mul_log ρ).1]

theorem microstateMaximallyMixed_ratio_eq_countingRatio
    (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) :
    vonNeumannToBekensteinHawkingRatio (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) p G5 =
      entropyToBekensteinHawkingRatio Q1 Q5 N p G5 := by
  unfold vonNeumannToBekensteinHawkingRatio entropyToBekensteinHawkingRatio
  rw [(microstateMaximallyMixed_entropy_eq_log_stateCount Q1 Q5 N hQ1 hQ5).2.1]

theorem microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    Tendsto
      (fun N : ℕ =>
        vonNeumannToBekensteinHawkingRatio
          (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) (p N) G5)
      atTop (𝓝 1) := by
  have hbase := microstate_matches_5D_horizonArea_div_fourG5 Q1 Q5 hQ1 hQ5
    G5 g_s alphaPrime R_circle hG5 hg hα hR p h_string_D1 h_string_D5 h_string_KK
  refine hbase.congr fun N => ?_
  exact (microstateMaximallyMixed_ratio_eq_countingRatio Q1 Q5 N hQ1 hQ5 (p N) G5).symm

theorem microstateMaximallyMixed_negTraceLog_asymptotic_sandwich
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (1 - ε) * (horizonArea (p N) / (4 * G5)) ≤
        -((microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).m *
            (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log.mat).trace.re ∧
      -((microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).m *
          (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log.mat).trace.re ≤
        (1 + ε) * (horizonArea (p N) / (4 * G5)) := by
  have htend := microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
    Q1 Q5 hQ1 hQ5 G5 g_s alphaPrime R_circle hG5 hg hα hR p
    h_string_D1 h_string_D5 h_string_KK
  have hev : ∀ᶠ N : ℕ in atTop,
      vonNeumannToBekensteinHawkingRatio
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) (p N) G5 ∈
        Set.Ioo (1 - ε) (1 + ε) :=
    htend.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev] with N hN
  have hrat := vonNeumannToBekensteinHawkingRatio_eq_negTraceLog_div
    (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) (p N) G5 hG5
  have hApos : 0 < horizonArea (p N) / (4 * G5) := hrat.1
  rw [hrat.2] at hN
  have hlo : (1 - ε) * (horizonArea (p N) / (4 * G5)) <
      -((microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).m *
          (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log.mat).trace.re :=
    (lt_div_iff₀ hApos).mp hN.1
  have hhi :
      -((microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).m *
          (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log.mat).trace.re <
      (1 + ε) * (horizonArea (p N) / (4 * G5)) :=
    (div_lt_iff₀ hApos).mp hN.2
  exact ⟨hlo.le, hhi.le⟩

theorem microstate_ratio_le_maxMixed_and_eq_iff
    (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (ρ : MState (Fin (stateCount (Q1 * Q5) N)))
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) (hG5 : 0 < G5) :
    vonNeumannToBekensteinHawkingRatio ρ p G5 +
        relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 ρ p G5 =
      vonNeumannToBekensteinHawkingRatio
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) p G5 ∧
    0 ≤ relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 ρ p G5 ∧
    vonNeumannToBekensteinHawkingRatio ρ p G5 ≤
      vonNeumannToBekensteinHawkingRatio
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) p G5 ∧
    (vonNeumannToBekensteinHawkingRatio ρ p G5 =
        vonNeumannToBekensteinHawkingRatio
          (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) p G5 ↔
      ρ = microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) := by
  have hpos : 0 < stateCount (Q1 * Q5) N :=
    stateCount_pos (Q1 * Q5) N (Nat.mul_pos hQ1 hQ5)
  have hmax := Svn_fin_max_iff_uniform (stateCount (Q1 * Q5) N) hpos ρ
  have hSmax : Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) =
      Real.log (stateCount (Q1 * Q5) N : ℝ) :=
    (microstateMaximallyMixed_entropy_eq_log_stateCount Q1 Q5 N hQ1 hQ5).2.1
  have hApos : 0 < horizonArea p / (4 * G5) :=
    div_pos (horizonArea_pos p) (mul_pos (by norm_num) hG5)
  have hinner : ⟪ρ.M, ρ.M.log - (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log⟫ =
      Real.log (stateCount (Q1 * Q5) N : ℝ) - Sᵥₙ ρ := hmax.2.2.1
  have hsum : vonNeumannToBekensteinHawkingRatio ρ p G5 +
      relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 ρ p G5 =
      vonNeumannToBekensteinHawkingRatio
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) p G5 := by
    unfold vonNeumannToBekensteinHawkingRatio relativeEntropyToMaxMixedRatio
    rw [← add_div, hSmax, hinner]
    ring
  have hdef_nn : 0 ≤ relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 ρ p G5 := by
    unfold relativeEntropyToMaxMixedRatio
    rw [hinner]
    exact div_nonneg (sub_nonneg.mpr hmax.1) hApos.le
  refine ⟨hsum, hdef_nn, by linarith, ?_⟩
  unfold vonNeumannToBekensteinHawkingRatio
  rw [div_left_inj₀ hApos.ne', hSmax]
  exact hmax.2.1

theorem microstate_family_matches_5D_horizonArea_iff_subarea_relativeEntropy
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle))
    (ρ : ∀ N : ℕ, MState (Fin (stateCount (Q1 * Q5) N))) :
    Tendsto (fun N : ℕ => vonNeumannToBekensteinHawkingRatio (ρ N) (p N) G5) atTop (𝓝 1) ↔
      Tendsto
        (fun N : ℕ =>
          relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 (ρ N) (p N) G5)
        atTop (𝓝 0) := by
  have hmax := microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
    Q1 Q5 hQ1 hQ5 G5 g_s alphaPrime R_circle hG5 hg hα hR p
    h_string_D1 h_string_D5 h_string_KK
  have hdecomp : ∀ N : ℕ,
      vonNeumannToBekensteinHawkingRatio (ρ N) (p N) G5 +
        relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 (ρ N) (p N) G5 =
      vonNeumannToBekensteinHawkingRatio
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) (p N) G5 := fun N =>
    (microstate_ratio_le_maxMixed_and_eq_iff Q1 Q5 N hQ1 hQ5 (ρ N) (p N) G5 hG5).1
  constructor
  · intro hρ
    have hsub := hmax.sub hρ
    rw [sub_self] at hsub
    refine hsub.congr fun N => ?_
    linarith [hdecomp N]
  · intro hdef
    have hsub := hmax.sub hdef
    rw [sub_zero] at hsub
    refine hsub.congr fun N => ?_
    linarith [hdecomp N]

theorem microstate_family_ratio_eventually_lt_one_add
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle))
    (ρ : ∀ N : ℕ, MState (Fin (stateCount (Q1 * Q5) N)))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      vonNeumannToBekensteinHawkingRatio (ρ N) (p N) G5 < 1 + ε := by
  have hmax := microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
    Q1 Q5 hQ1 hQ5 G5 g_s alphaPrime R_circle hG5 hg hα hR p
    h_string_D1 h_string_D5 h_string_KK
  have hev : ∀ᶠ N : ℕ in atTop,
      vonNeumannToBekensteinHawkingRatio
        (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) (p N) G5 < 1 + ε :=
    hmax.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hev] with N hN
  have hle :=
    (microstate_ratio_le_maxMixed_and_eq_iff Q1 Q5 N hQ1 hQ5 (ρ N) (p N) G5 hG5).2.2.1
  exact lt_of_le_of_lt hle hN

theorem pure_microstate_family_fails_horizonArea_match
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (p : ℕ → FiveDimExtremalMetricParams) (G5 : ℝ) (hG5 : 0 < G5)
    (ψ : ∀ N : ℕ, Ket (Fin (stateCount (Q1 * Q5) N))) :
    (∀ N : ℕ,
      0 < horizonArea (p N) / (4 * G5) ∧
      Sᵥₙ (MState.pure (ψ N)) = 0 ∧
      vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) G5 = 0) ∧
    (∀ N : ℕ, 1 ≤ N →
      Sᵥₙ (MState.pure (ψ N)) < Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5)) ∧
    Tendsto
      (fun N : ℕ => vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) G5)
      atTop (𝓝 0) ∧
    ¬ Tendsto
      (fun N : ℕ => vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) G5)
      atTop (𝓝 1) := by
  have hpoint : ∀ N : ℕ,
      0 < horizonArea (p N) / (4 * G5) ∧
      Sᵥₙ (MState.pure (ψ N)) = 0 ∧
      vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) G5 = 0 := by
    intro N
    have hApos : 0 < horizonArea (p N) / (4 * G5) :=
      div_pos (horizonArea_pos (p N)) (mul_pos (by norm_num) hG5)
    have hS0 : Sᵥₙ (MState.pure (ψ N)) = 0 := Sᵥₙ_of_pure_zero (ψ N)
    refine ⟨hApos, hS0, ?_⟩
    unfold vonNeumannToBekensteinHawkingRatio
    rw [hS0, zero_div]
  have htend0 : Tendsto
      (fun N : ℕ => vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) G5)
      atTop (𝓝 0) := by
    have hconst : (fun N : ℕ =>
        vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) G5) =
        fun _ : ℕ => (0 : ℝ) := funext fun N => (hpoint N).2.2
    rw [hconst]
    exact tendsto_const_nhds
  refine ⟨hpoint, ?_, htend0, ?_⟩
  · intro N hN
    have hge : 8 * (Q1 * Q5) ≤ stateCount (Q1 * Q5) N :=
      stateCount_ge_eight_mul (Q1 * Q5) N hN
    have hQpos : 1 ≤ Q1 * Q5 := Nat.mul_pos hQ1 hQ5
    have hgt1 : 1 < stateCount (Q1 * Q5) N := by omega
    exact (Svn_pure_fin_lt_uniform (stateCount (Q1 * Q5) N) hgt1 (ψ N)).2.2.1
  · intro htend1
    have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique htend0 htend1
    norm_num at h01

end FiveDimMicrostateBridge

section ConcreteWitnesses

private def dropZeroUniformProb (d : ℕ) (hd : 2 ≤ d) : ProbDistribution (Fin d) :=
  ProbDistribution.mk'
    (fun i : Fin d => if i.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹)
    (fun i => by
      split_ifs
      · exact le_rfl
      · exact inv_nonneg.mpr (Nat.cast_nonneg _))
    (by
      let i0 : Fin d := ⟨0, by omega⟩
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun i : Fin d => if i.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹)
        (Finset.mem_univ i0)
      rw [← hsplit]
      have h0 : (if i0.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹) = 0 := by
        simp [i0]
      rw [h0, zero_add]
      have hconst : ∑ i ∈ Finset.univ.erase i0,
          (if i.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹) =
          ∑ _i ∈ Finset.univ.erase i0, ((d - 1 : ℕ) : ℝ)⁻¹ := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hval : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
        simp [hval]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_inv_cancel₀ hd1ne)

private theorem Svn_dropZeroUniform (d : ℕ) (hd : 2 ≤ d) :
    0 < d - 1 ∧
    Sᵥₙ (MState.ofClassical (dropZeroUniformProb d hd)) =
      Real.log ((d - 1 : ℕ) : ℝ) := by
  refine ⟨by omega, ?_⟩
  rw [Sᵥₙ_ofClassical]
  unfold Hₛ H₁ dropZeroUniformProb
  simp only [ProbDistribution.mk'_coe]
  let i0 : Fin d := ⟨0, by omega⟩
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
    (fun i : Fin d => Real.negMulLog (if i.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹))
    (Finset.mem_univ i0)
  rw [← hsplit]
  have h0 : Real.negMulLog (if i0.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹) = 0 := by
    simp [i0]
  rw [h0, zero_add]
  have hconst : ∑ i ∈ Finset.univ.erase i0,
      Real.negMulLog (if i.val = 0 then (0 : ℝ) else ((d - 1 : ℕ) : ℝ)⁻¹) =
      ∑ _i ∈ Finset.univ.erase i0, Real.negMulLog (((d - 1 : ℕ) : ℝ)⁻¹) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
    have hval : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
    simp [hval]
  rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hd1ne]

theorem witness_Q1_Q5_one_exact_entropies_and_sharpness :
    stateCount (1 * 1) 1 = 8 ∧
    stateCount (1 * 1) 2 = 40 ∧
    stateCount (1 * 1) 3 = 160 ∧
    Sᵥₙ (microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one) = Real.log 8 ∧
    -((microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one).m *
        (microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one).M.log.mat).trace.re =
      Real.log 8 ∧
    Sᵥₙ (microstateMaximallyMixed 1 1 2 Nat.zero_lt_one Nat.zero_lt_one) = Real.log 40 ∧
    Sᵥₙ (microstateMaximallyMixed 1 1 3 Nat.zero_lt_one Nat.zero_lt_one) = Real.log 160 ∧
    (∃ (ψ : Ket (Fin (stateCount (1 * 1) 1)))
      (ρ_two : MState (Fin (stateCount (1 * 1) 1))),
      Sᵥₙ (MState.pure ψ) = 0 ∧
      Sᵥₙ (MState.pure ψ) ≠ Real.log 8 ∧
      MState.pure ψ ≠ microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one ∧
      Sᵥₙ ρ_two = Real.log 2 ∧
      0 < Sᵥₙ ρ_two ∧
      Sᵥₙ ρ_two < Sᵥₙ (microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one) ∧
      ρ_two ≠ microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one) := by
  have hsv := stateCount_Q1_small_values
  have h8 : stateCount (1 * 1) 1 = 8 := by simpa only [Nat.one_mul] using hsv.2.1
  have h40 : stateCount (1 * 1) 2 = 40 := by simpa only [Nat.one_mul] using hsv.2.2.1
  have h160 : stateCount (1 * 1) 3 = 160 := by simpa only [Nat.one_mul] using hsv.2.2.2
  have hm1 := microstateMaximallyMixed_entropy_eq_log_stateCount 1 1 1
    Nat.zero_lt_one Nat.zero_lt_one
  have hm2 := microstateMaximallyMixed_entropy_eq_log_stateCount 1 1 2
    Nat.zero_lt_one Nat.zero_lt_one
  have hm3 := microstateMaximallyMixed_entropy_eq_log_stateCount 1 1 3
    Nat.zero_lt_one Nat.zero_lt_one
  have hS1 : Sᵥₙ (microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one) =
      Real.log 8 := by
    rw [hm1.2.1, h8]; norm_num
  have hTr1 : -((microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one).m *
      (microstateMaximallyMixed 1 1 1 Nat.zero_lt_one Nat.zero_lt_one).M.log.mat).trace.re =
      Real.log 8 := by
    rw [hm1.2.2.1, h8]; norm_num
  have hS2 : Sᵥₙ (microstateMaximallyMixed 1 1 2 Nat.zero_lt_one Nat.zero_lt_one) =
      Real.log 40 := by
    rw [hm2.2.1, h40]; norm_num
  have hS3 : Sᵥₙ (microstateMaximallyMixed 1 1 3 Nat.zero_lt_one Nat.zero_lt_one) =
      Real.log 160 := by
    rw [hm3.2.1, h160]; norm_num
  refine ⟨h8, h40, h160, hS1, hTr1, hS2, hS3, ?_⟩
  let i0 : Fin (stateCount (1 * 1) 1) := ⟨0, by rw [h8]; omega⟩
  let i1 : Fin (stateCount (1 * 1) 1) := ⟨1, by rw [h8]; omega⟩
  have hi01 : i0 ≠ i1 := by
    intro h
    have hv := congrArg Fin.val h
    simp [i0, i1] at hv
  let ψ : Ket (Fin (stateCount (1 * 1) 1)) := Ket.basis i0
  let pTwo : ProbDistribution (Fin (stateCount (1 * 1) 1)) :=
    ProbDistribution.mk'
      (fun i => (if i = i0 then (1 / 2 : ℝ) else 0) + (if i = i1 then (1 / 2 : ℝ) else 0))
      (fun i => add_nonneg (by split_ifs <;> norm_num) (by split_ifs <;> norm_num))
      (by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        norm_num)
  let ρ_two : MState (Fin (stateCount (1 * 1) 1)) := MState.ofClassical pTwo
  have hSpure : Sᵥₙ (MState.pure ψ) = 0 := Sᵥₙ_of_pure_zero ψ
  have hlog8_pos : (0 : ℝ) < Real.log 8 := Real.log_pos (by norm_num)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt8 : Real.log 2 < Real.log 8 := Real.log_lt_log (by norm_num) (by norm_num)
  have hStwo : Sᵥₙ ρ_two = Real.log 2 := by
    dsimp only [ρ_two]
    rw [Sᵥₙ_ofClassical]
    unfold Hₛ H₁ pTwo
    simp only [ProbDistribution.mk'_coe]
    have hsplit : ∀ i : Fin (stateCount (1 * 1) 1),
        Real.negMulLog ((if i = i0 then (1 / 2 : ℝ) else 0) +
          (if i = i1 then (1 / 2 : ℝ) else 0)) =
        (if i = i0 then Real.negMulLog (1 / 2 : ℝ) else 0) +
        (if i = i1 then Real.negMulLog (1 / 2 : ℝ) else 0) := by
      intro i
      by_cases h0 : i = i0
      · subst h0
        simp [hi01]
      · by_cases h1 : i = i1
        · subst h1
          simp [Ne.symm hi01]
        · simp [h0, h1]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Real.negMulLog, one_div,
      Real.log_inv]
    ring
  refine ⟨ψ, ρ_two, hSpure, ?_, ?_, hStwo, ?_, ?_, ?_⟩
  · rw [hSpure]; exact hlog8_pos.ne
  · intro heq
    have hS := congrArg Sᵥₙ heq
    rw [hSpure, hS1] at hS
    linarith
  · rw [hStwo]; exact hlog2_pos
  · rw [hStwo, hS1]; exact hlog2_lt8
  · intro heq
    have hS := congrArg Sᵥₙ heq
    rw [hStwo, hS1] at hS
    linarith

theorem witness_unequal_charges_horizonArea_bridge_and_pure_contrast :
    ∃ (p : ℕ → FiveDimExtremalMetricParams)
      (ψ : ∀ N : ℕ, Ket (Fin (stateCount (2 * 3) N))),
      (∀ N : ℕ, 1 ≤ N →
        (p N).r1 ^ 2 = 4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2) ∧
        (p N).r5 ^ 2 = (2 : ℝ) * (1 / 2) * (3 : ℕ) ∧
        (p N).rN ^ 2 = 4 * (1 : ℝ) * (N : ℝ) / (Real.pi * 3)) ∧
      horizonArea (p 6) / (4 * (1 : ℝ)) = 12 * Real.pi ∧
      stateCount (2 * 3) 1 = 48 ∧
      Sᵥₙ (microstateMaximallyMixed 2 3 1 Nat.zero_lt_two (Nat.succ_pos 2)) = Real.log 48 ∧
      48 ≤ stateCount (2 * 3) 6 ∧
      Real.log 48 ≤ Sᵥₙ (microstateMaximallyMixed 2 3 6 Nat.zero_lt_two (Nat.succ_pos 2)) ∧
      Tendsto
        (fun N : ℕ =>
          vonNeumannToBekensteinHawkingRatio
            (microstateMaximallyMixed 2 3 N Nat.zero_lt_two (Nat.succ_pos 2)) (p N) 1)
        atTop (𝓝 1) ∧
      (∀ N : ℕ, vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) 1 = 0) ∧
      ¬ Tendsto
        (fun N : ℕ => vonNeumannToBekensteinHawkingRatio (MState.pure (ψ N)) (p N) 1)
        atTop (𝓝 1) ∧
      Tendsto
        (fun N : ℕ =>
          relativeEntropyToMaxMixedRatio 2 3 N Nat.zero_lt_two (Nat.succ_pos 2)
            (MState.pure (ψ N)) (p N) 1)
        atTop (𝓝 1) := by
  obtain ⟨p, hp, _⟩ := witness_threeCharge_parametric_family 2 3 Nat.zero_lt_two (Nat.succ_pos 2)
    1 (1 / 2) 2 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let ψ : ∀ N : ℕ, Ket (Fin (stateCount (2 * 3) N)) := fun N =>
    Ket.basis ⟨0, stateCount_pos (2 * 3) N (by omega)⟩
  have hd1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * (1 : ℝ) * 3 * (2 : ℕ) / ((1 / 2 : ℝ) * Real.pi * 2) := fun N hN =>
    (hp N hN).1
  have hd5 : ∀ N : ℕ, 1 ≤ N → (p N).r5 ^ 2 = (2 : ℝ) * (1 / 2) * (3 : ℕ) := fun N hN =>
    (hp N hN).2.1
  have hkk : ∀ N : ℕ, 1 ≤ N → (p N).rN ^ 2 = 4 * (1 : ℝ) * (N : ℝ) / (Real.pi * 3) := fun N hN =>
    (hp N hN).2.2.1
  have hA6 : horizonArea (p 6) / (4 * (1 : ℝ)) = 12 * Real.pi := by
    have h6 := (hp 6 (by omega)).2.2.2
    rw [h6]
    have h36 : Real.sqrt ((2 * 3 * 6 : ℕ) : ℝ) = 6 := by
      rw [show ((2 * 3 * 6 : ℕ) : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h36]
    ring
  have hsc1 : stateCount (2 * 3) 1 = 48 := by
    rw [stateCount_one_eq_eight_mul]
  have hS1 : Sᵥₙ (microstateMaximallyMixed 2 3 1 Nat.zero_lt_two (Nat.succ_pos 2)) =
      Real.log 48 := by
    rw [(microstateMaximallyMixed_entropy_eq_log_stateCount 2 3 1
      Nat.zero_lt_two (Nat.succ_pos 2)).2.1, hsc1]
    norm_num
  have hsc6 : 48 ≤ stateCount (2 * 3) 6 := by
    simpa only [show 8 * (2 * 3) = 48 by decide] using stateCount_ge_eight_mul (2 * 3) 6 (by omega)
  have hS6 : Real.log 48 ≤
      Sᵥₙ (microstateMaximallyMixed 2 3 6 Nat.zero_lt_two (Nat.succ_pos 2)) := by
    rw [(microstateMaximallyMixed_entropy_eq_log_stateCount 2 3 6
      Nat.zero_lt_two (Nat.succ_pos 2)).2.1]
    exact Real.log_le_log (by norm_num) (by exact_mod_cast hsc6)
  have htendMax := microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
    2 3 Nat.zero_lt_two (Nat.succ_pos 2) 1 (1 / 2) 2 3
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) p hd1 hd5 hkk
  have hpure := pure_microstate_family_fails_horizonArea_match
    2 3 Nat.zero_lt_two (Nat.succ_pos 2) p 1 (by norm_num) ψ
  have htendDef : Tendsto
      (fun N : ℕ =>
        relativeEntropyToMaxMixedRatio 2 3 N Nat.zero_lt_two (Nat.succ_pos 2)
          (MState.pure (ψ N)) (p N) 1)
      atTop (𝓝 1) := by
    refine htendMax.congr fun N => ?_
    have hdec := (microstate_ratio_le_maxMixed_and_eq_iff 2 3 N Nat.zero_lt_two (Nat.succ_pos 2)
      (MState.pure (ψ N)) (p N) 1 (by norm_num)).1
    rw [(hpure.1 N).2.2, zero_add] at hdec
    exact hdec.symm
  refine ⟨p, ψ, fun N hN => ⟨hd1 N hN, hd5 N hN, hkk N hN⟩,
    hA6, hsc1, hS1, hsc6, hS6, htendMax, fun N => (hpure.1 N).2.2, hpure.2.2.2, htendDef⟩

theorem witness_nonuniform_family_still_matches_horizonArea
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (G5 g_s alphaPrime R_circle : ℝ)
    (hG5 : 0 < G5) (hg : 0 < g_s) (hα : 0 < alphaPrime) (hR : 0 < R_circle)
    (p : ℕ → FiveDimExtremalMetricParams)
    (h_string_D1 : ∀ N : ℕ, 1 ≤ N →
      (p N).r1 ^ 2 = 4 * G5 * R_circle * (Q1 : ℝ) / (g_s * Real.pi * alphaPrime))
    (h_string_D5 : ∀ N : ℕ, 1 ≤ N →
      (p N).r5 ^ 2 = alphaPrime * g_s * (Q5 : ℝ))
    (h_string_KK : ∀ N : ℕ, 1 ≤ N →
      (p N).rN ^ 2 = 4 * G5 * (N : ℝ) / (Real.pi * R_circle)) :
    ∃ ρ : ∀ N : ℕ, MState (Fin (stateCount (Q1 * Q5) N)),
      (∀ N : ℕ, 1 ≤ N →
        ρ N ≠ microstateMaximallyMixed Q1 Q5 N hQ1 hQ5 ∧
        Sᵥₙ (ρ N) < Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5)) ∧
      Tendsto (fun N : ℕ => vonNeumannToBekensteinHawkingRatio (ρ N) (p N) G5) atTop (𝓝 1) := by
  have hd_ge2 : ∀ N : ℕ, 1 ≤ N → 2 ≤ stateCount (Q1 * Q5) N := by
    intro N hN
    have hge := stateCount_ge_eight_mul (Q1 * Q5) N hN
    have hQpos : 1 ≤ Q1 * Q5 := Nat.mul_pos hQ1 hQ5
    omega
  let ρ : ∀ N : ℕ, MState (Fin (stateCount (Q1 * Q5) N)) := fun N =>
    if hN : 1 ≤ N then
      MState.ofClassical (dropZeroUniformProb (stateCount (Q1 * Q5) N) (hd_ge2 N hN))
    else
      microstateMaximallyMixed Q1 Q5 N hQ1 hQ5
  have hstrict : ∀ N : ℕ, 1 ≤ N →
      ρ N ≠ microstateMaximallyMixed Q1 Q5 N hQ1 hQ5 ∧
      Sᵥₙ (ρ N) < Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) := by
    intro N hN
    have hge2 := hd_ge2 N hN
    have hSρ : Sᵥₙ (ρ N) = Real.log ((stateCount (Q1 * Q5) N - 1 : ℕ) : ℝ) := by
      dsimp only [ρ]
      rw [dite_eq_left hN]
      exact (Svn_dropZeroUniform (stateCount (Q1 * Q5) N) hge2).2
    have hSmax : Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) =
        Real.log (stateCount (Q1 * Q5) N : ℝ) :=
      (microstateMaximallyMixed_entropy_eq_log_stateCount Q1 Q5 N hQ1 hQ5).2.1
    have hlt : Sᵥₙ (ρ N) < Sᵥₙ (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) := by
      rw [hSρ, hSmax]
      have hlt_nat : stateCount (Q1 * Q5) N - 1 < stateCount (Q1 * Q5) N := by omega
      exact Real.log_lt_log (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hlt_nat)
    refine ⟨?_, hlt⟩
    intro heq
    have hS := congrArg Sᵥₙ heq
    linarith
  have hdef_tendsto : Tendsto
      (fun N : ℕ =>
        relativeEntropyToMaxMixedRatio Q1 Q5 N hQ1 hQ5 (ρ N) (p N) G5)
      atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun N : ℕ => Real.log 2 / (2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)))
        atTop (𝓝 0) := by
      have hQpos : (0 : ℝ) < ((Q1 * Q5 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hQ1 hQ5)
      have hsqrt_atTop : Tendsto
          (fun N : ℕ => 2 * Real.pi * Real.sqrt ((Q1 * Q5 * N : ℕ) : ℝ)) atTop atTop := by
        have h1 : Tendsto (fun N : ℕ => ((Q1 * Q5 : ℕ) : ℝ) * (N : ℝ)) atTop atTop :=
          Tendsto.const_mul_atTop hQpos tendsto_natCast_atTop_atTop
        have h2 : Tendsto (fun N : ℕ => Real.sqrt (((Q1 * Q5 : ℕ) : ℝ) * (N : ℝ))) atTop atTop :=
          Real.tendsto_sqrt_atTop.comp h1
        have h3 := Tendsto.const_mul_atTop (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos) h2
        refine h3.congr fun N => ?_
        rw [show ((Q1 * Q5 * N : ℕ) : ℝ) = ((Q1 * Q5 : ℕ) : ℝ) * (N : ℝ) by push_cast; ring]
      simpa only [div_eq_mul_inv, Function.comp_apply, mul_zero] using
        (tendsto_inv_atTop_zero.comp hsqrt_atTop).const_mul (Real.log 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · exact Eventually.of_forall fun N =>
        (microstate_ratio_le_maxMixed_and_eq_iff Q1 Q5 N hQ1 hQ5 (ρ N) (p N) G5 hG5).2.1
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hge2 := hd_ge2 N hN
      have hpos : 0 < stateCount (Q1 * Q5) N := by omega
      have hSρ : Sᵥₙ (ρ N) = Real.log ((stateCount (Q1 * Q5) N - 1 : ℕ) : ℝ) := by
        dsimp only [ρ]
        rw [dite_eq_left hN]
        exact (Svn_dropZeroUniform (stateCount (Q1 * Q5) N) hge2).2
      have hinner :
          ⟪(ρ N).M, (ρ N).M.log - (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5).M.log⟫ =
            Real.log (stateCount (Q1 * Q5) N : ℝ) - Sᵥₙ (ρ N) :=
        (Svn_fin_max_iff_uniform (stateCount (Q1 * Q5) N) hpos (ρ N)).2.2.1
      have hdiff_le : Real.log (stateCount (Q1 * Q5) N : ℝ) - Sᵥₙ (ρ N) ≤ Real.log 2 := by
        rw [hSρ]
        have hd1pos : (0 : ℝ) < ((stateCount (Q1 * Q5) N - 1 : ℕ) : ℝ) :=
          Nat.cast_pos.mpr (by omega)
        have hdpos : (0 : ℝ) < (stateCount (Q1 * Q5) N : ℝ) := Nat.cast_pos.mpr hpos
        rw [← Real.log_div hdpos.ne' hd1pos.ne']
        refine Real.log_le_log (div_pos hdpos hd1pos) ?_
        rw [div_le_iff₀ hd1pos]
        have hnat : stateCount (Q1 * Q5) N ≤ 2 * (stateCount (Q1 * Q5) N - 1) := by omega
        exact_mod_cast hnat
      have harea := horizonArea_div_fourG5_eq_twoPi_sqrt (p N) G5 g_s alphaPrime R_circle
        hG5 hg hα hR Q1 Q5 N (h_string_D1 N hN) (h_string_D5 N hN) (h_string_KK N hN)
      have hApos : 0 < horizonArea (p N) / (4 * G5) :=
        div_pos (horizonArea_pos (p N)) (mul_pos (by norm_num) hG5)
      unfold relativeEntropyToMaxMixedRatio
      rw [hinner, harea]
      rw [harea] at hApos
      exact div_le_div_of_nonneg_right hdiff_le hApos.le
  refine ⟨ρ, hstrict, ?_⟩
  exact (microstate_family_matches_5D_horizonArea_iff_subarea_relativeEntropy
    Q1 Q5 hQ1 hQ5 G5 g_s alphaPrime R_circle hG5 hg hα hR p
    h_string_D1 h_string_D5 h_string_KK ρ).mpr hdef_tendsto

end ConcreteWitnesses

assert_pure_kernel microstateMaximallyMixed
assert_pure_kernel normalizedVonNeumannEntropy
assert_pure_kernel vonNeumannToBekensteinHawkingRatio
assert_pure_kernel relativeEntropyToMaxMixedRatio
assert_pure_kernel Svn_eq_neg_re_trace_mul_log
assert_pure_kernel Svn_uniform_fin_eq_log
assert_pure_kernel Svn_fin_max_iff_uniform
assert_pure_kernel Svn_pure_fin_lt_uniform
assert_pure_kernel uniform_U_conj_eq
assert_pure_kernel Svn_uniform_of_card_eq
assert_pure_kernel stateCount_one_eq_eight_mul
assert_pure_kernel stateCount_ge_eight_mul
assert_pure_kernel horizonArea_pos
assert_pure_kernel microstateMaximallyMixed_entropy_eq_log_stateCount
assert_pure_kernel microstateMaximallyMixed_normalized_Svn_tendsto
assert_pure_kernel vonNeumannToBekensteinHawkingRatio_eq_negTraceLog_div
assert_pure_kernel microstateMaximallyMixed_ratio_eq_countingRatio
assert_pure_kernel microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
assert_pure_kernel microstateMaximallyMixed_negTraceLog_asymptotic_sandwich
assert_pure_kernel microstate_ratio_le_maxMixed_and_eq_iff
assert_pure_kernel microstate_family_matches_5D_horizonArea_iff_subarea_relativeEntropy
assert_pure_kernel microstate_family_ratio_eventually_lt_one_add
assert_pure_kernel pure_microstate_family_fails_horizonArea_match
assert_pure_kernel witness_Q1_Q5_one_exact_entropies_and_sharpness
assert_pure_kernel witness_unequal_charges_horizonArea_bridge_and_pure_contrast
assert_pure_kernel witness_nonuniform_family_still_matches_horizonArea

assert_statement_coupled Svn_eq_neg_re_trace_mul_log [Sᵥₙ, MState, HermitianMat.log]
assert_statement_coupled Svn_uniform_fin_eq_log [Sᵥₙ, MState.uniform, HermitianMat.log]
assert_statement_coupled Svn_fin_max_iff_uniform [Sᵥₙ, MState.uniform, qRelativeEnt]
assert_statement_coupled Svn_pure_fin_lt_uniform [Sᵥₙ, MState.pure, MState.uniform]
assert_statement_coupled uniform_U_conj_eq [MState.uniform, MState.U_conj]
assert_statement_coupled Svn_uniform_of_card_eq [Sᵥₙ, MState.uniform]
assert_statement_coupled stateCount_one_eq_eight_mul [stateCount]
assert_statement_coupled stateCount_ge_eight_mul [stateCount]
assert_statement_coupled horizonArea_pos [horizonArea, FiveDimExtremalMetricParams]
assert_statement_coupled microstateMaximallyMixed_entropy_eq_log_stateCount
  [Sᵥₙ, microstateMaximallyMixed, stateCount, HermitianMat.log, MState.U_conj]
assert_statement_coupled microstateMaximallyMixed_normalized_Svn_tendsto
  [normalizedVonNeumannEntropy, microstateMaximallyMixed]
assert_statement_coupled vonNeumannToBekensteinHawkingRatio_eq_negTraceLog_div
  [vonNeumannToBekensteinHawkingRatio, horizonArea, HermitianMat.log]
assert_statement_coupled microstateMaximallyMixed_ratio_eq_countingRatio
  [vonNeumannToBekensteinHawkingRatio, microstateMaximallyMixed, entropyToBekensteinHawkingRatio]
assert_statement_coupled microstateMaximallyMixed_Svn_matches_5D_horizonArea_div_fourG5
  [vonNeumannToBekensteinHawkingRatio, microstateMaximallyMixed, FiveDimExtremalMetricParams]
assert_statement_coupled microstateMaximallyMixed_negTraceLog_asymptotic_sandwich
  [microstateMaximallyMixed, horizonArea, HermitianMat.log, FiveDimExtremalMetricParams]
assert_statement_coupled microstate_ratio_le_maxMixed_and_eq_iff
  [vonNeumannToBekensteinHawkingRatio, relativeEntropyToMaxMixedRatio, microstateMaximallyMixed]
assert_statement_coupled microstate_family_matches_5D_horizonArea_iff_subarea_relativeEntropy
  [vonNeumannToBekensteinHawkingRatio, relativeEntropyToMaxMixedRatio,
   FiveDimExtremalMetricParams]
assert_statement_coupled microstate_family_ratio_eventually_lt_one_add
  [vonNeumannToBekensteinHawkingRatio, FiveDimExtremalMetricParams]
assert_statement_coupled pure_microstate_family_fails_horizonArea_match
  [Sᵥₙ, MState.pure, vonNeumannToBekensteinHawkingRatio, microstateMaximallyMixed, horizonArea]
assert_statement_coupled witness_Q1_Q5_one_exact_entropies_and_sharpness
  [stateCount, Sᵥₙ, microstateMaximallyMixed, MState.pure, HermitianMat.log]
assert_statement_coupled witness_unequal_charges_horizonArea_bridge_and_pure_contrast
  [FiveDimExtremalMetricParams, horizonArea, stateCount, Sᵥₙ, microstateMaximallyMixed,
   vonNeumannToBekensteinHawkingRatio, MState.pure, relativeEntropyToMaxMixedRatio]
assert_statement_coupled witness_nonuniform_family_still_matches_horizonArea
  [FiveDimExtremalMetricParams, stateCount, Sᵥₙ, microstateMaximallyMixed,
   vonNeumannToBekensteinHawkingRatio]

end PhysProof.QuantumGravity.Extremal5DMicrostateEntropy
