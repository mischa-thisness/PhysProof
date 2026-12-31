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

theorem Svn_eq_neg_re_trace_mul_log {α : Type*} [Fintype α] [DecidableEq α]
    (ρ : MState α) :
    Sᵥₙ ρ = -(ρ.m * ρ.M.log.mat).trace.re ∧
      ((Sᵥₙ ρ : ℝ) : ℂ) = -(ρ.m * ρ.M.log.mat).trace := by
  sorry

theorem Svn_uniform_fin_eq_log (d : ℕ) (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let ρ : MState (Fin d) := MState.uniform
    Sᵥₙ ρ = Real.log (d : ℝ) ∧
      -(ρ.m * ρ.M.log.mat).trace.re = Real.log (d : ℝ) ∧
      (d : ℝ) • ρ.M = 1 := by
  sorry

theorem Svn_fin_max_iff_uniform (d : ℕ) (hd : 0 < d) (ρ : MState (Fin d)) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    let σ : MState (Fin d) := MState.uniform
    Sᵥₙ ρ ≤ Real.log (d : ℝ) ∧
      (Sᵥₙ ρ = Real.log (d : ℝ) ↔ ρ = σ) ∧
      ⟪ρ.M, ρ.M.log - σ.M.log⟫ = Real.log (d : ℝ) - Sᵥₙ ρ ∧
      qRelativeEnt ρ σ = ENNReal.ofReal (Real.log (d : ℝ) - Sᵥₙ ρ) := by
  sorry

theorem Svn_pure_fin_lt_uniform (d : ℕ) (hd : 1 < d) (ψ : Ket (Fin d)) :
    letI : Nonempty (Fin d) := ⟨⟨0, Nat.zero_lt_of_lt hd⟩⟩
    Sᵥₙ (MState.pure ψ) = 0 ∧
      0 < Real.log (d : ℝ) ∧
      Sᵥₙ (MState.pure ψ) < Sᵥₙ (MState.uniform : MState (Fin d)) ∧
      MState.pure ψ ≠ (MState.uniform : MState (Fin d)) := by
  sorry

theorem uniform_U_conj_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (U : 𝐔[α]) :
    (MState.uniform : MState α).U_conj U = MState.uniform := by
  sorry

theorem Svn_uniform_of_card_eq {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (d : ℕ) (hcard : Fintype.card α = d) :
    0 < d ∧ Sᵥₙ (MState.uniform : MState α) = Real.log (d : ℝ) := by
  sorry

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
  sorry

theorem stateCount_ge_eight_mul (Q N : ℕ) (hN : 1 ≤ N) :
    8 * Q ≤ stateCount Q N := by
  sorry

theorem horizonArea_pos (p : FiveDimExtremalMetricParams) :
    0 < horizonArea p := by
  sorry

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
  sorry

theorem microstateMaximallyMixed_normalized_Svn_tendsto
    (Q1 Q5 : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5) :
    Tendsto
      (fun N : ℕ =>
        normalizedVonNeumannEntropy (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) N)
      atTop (𝓝 (2 * Real.pi * Real.sqrt ((Q1 * Q5 : ℕ) : ℝ))) := by
  sorry

theorem vonNeumannToBekensteinHawkingRatio_eq_negTraceLog_div
    {d : ℕ} (ρ : MState (Fin d)) (p : FiveDimExtremalMetricParams)
    (G5 : ℝ) (hG5 : 0 < G5) :
    0 < horizonArea p / (4 * G5) ∧
    vonNeumannToBekensteinHawkingRatio ρ p G5 =
      (-(ρ.m * ρ.M.log.mat).trace.re) / (horizonArea p / (4 * G5)) := by
  sorry

theorem microstateMaximallyMixed_ratio_eq_countingRatio
    (Q1 Q5 N : ℕ) (hQ1 : 0 < Q1) (hQ5 : 0 < Q5)
    (p : FiveDimExtremalMetricParams) (G5 : ℝ) :
    vonNeumannToBekensteinHawkingRatio (microstateMaximallyMixed Q1 Q5 N hQ1 hQ5) p G5 =
      entropyToBekensteinHawkingRatio Q1 Q5 N p G5 := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end FiveDimMicrostateBridge

section ConcreteWitnesses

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
  sorry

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
  sorry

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
  sorry

end ConcreteWitnesses

assert_pure_kernel microstateMaximallyMixed
assert_pure_kernel normalizedVonNeumannEntropy
assert_pure_kernel vonNeumannToBekensteinHawkingRatio
assert_pure_kernel relativeEntropyToMaxMixedRatio

end PhysProof.QuantumGravity.Extremal5DMicrostateEntropy
