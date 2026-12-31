import PhysProof.QuantumInfo.VonNeumann
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Entropy Fluctuation Bound — Finite-dimensional `MState (Fin d)` modular variance bound from entropy gap to uniform, quiet-horizon asymptotics, and a 1-nat spiky contrast; fixes neither regime for physical horizons. -/

noncomputable section

open Finset Filter Topology
open scoped BigOperators RealInnerProductSpace

namespace PhysProof.QuantumGravity.EntropyFluctuationBound

section Definitions

def uniformEntropyGap {d : ℕ} (ρ : MState (Fin d)) : ℝ :=
  Real.log (d : ℝ) - Sᵥₙ ρ

def modularVariance {d : ℕ} (ρ : MState (Fin d)) : ℝ :=
  ⟪ρ.M, ρ.M.log ^ 2⟫ - Sᵥₙ ρ ^ 2

def fluctuationToEntropyRatio {d : ℕ} (ρ : MState (Fin d)) : ℝ :=
  modularVariance ρ / Sᵥₙ ρ

def spikyUniformProb (d : ℕ) (hd : 3 ≤ d) : ProbDistribution (Fin d) :=
  ProbDistribution.mk'
    (fun i : Fin d =>
      if i.val = 0 then
        1 / Real.log (d : ℝ)
      else
        (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
    (fun i => by
      have hexp : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have h3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hlog_gt : (1 : ℝ) < Real.log (d : ℝ) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ < Real.log (d : ℝ) := Real.log_lt_log (Real.exp_pos 1) (lt_of_lt_of_le hexp h3)
      have hlog_pos : 0 < Real.log (d : ℝ) := lt_trans zero_lt_one hlog_gt
      have hsub_pos : 0 < 1 - 1 / Real.log (d : ℝ) :=
        sub_pos.mpr ((div_lt_one hlog_pos).mpr hlog_gt)
      have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      split_ifs
      · exact div_nonneg zero_le_one hlog_pos.le
      · exact div_nonneg hsub_pos.le hd1_pos.le)
    (by
      let i0 : Fin d := ⟨0, by omega⟩
      have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun i : Fin d =>
          if i.val = 0 then 1 / Real.log (d : ℝ)
          else (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ))
        (Finset.mem_univ i0)
      rw [← hsplit]
      have h0 :
          (if i0.val = 0 then 1 / Real.log (d : ℝ)
            else (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
          1 / Real.log (d : ℝ) := by
        simp [i0]
      rw [h0]
      have hconst :
          ∑ i ∈ Finset.univ.erase i0,
            (if i.val = 0 then 1 / Real.log (d : ℝ)
              else (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ)) =
          ∑ _i ∈ Finset.univ.erase i0,
            (1 - 1 / Real.log (d : ℝ)) / ((d - 1 : ℕ) : ℝ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
        have hval : i.val ≠ 0 := fun hz => hne (Fin.ext hz)
        simp [hval]
      rw [hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hd1ne : ((d - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [mul_div_cancel₀ _ hd1ne]
      ring)

def spikyUniformState (d : ℕ) (hd : 3 ≤ d) : MState (Fin d) :=
  MState.ofClassical (spikyUniformProb d hd)

def perturbedUniformProb (d : ℕ) (hd : 2 ≤ d) : ProbDistribution (Fin d) :=
  ProbDistribution.mk'
    (fun i : Fin d =>
      if i.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
      else if i.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2
      else 1 / (d : ℝ))
    (fun i => by
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hd_ge2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      split_ifs
      · exact div_nonneg (by linarith) (sq_nonneg _)
      · exact div_nonneg (by linarith) (sq_nonneg _)
      · exact div_nonneg zero_le_one hd_pos.le)
    (by
      let i0 : Fin d := ⟨0, by omega⟩
      let i1 : Fin d := ⟨1, by omega⟩
      let f : Fin d → ℝ := fun i =>
        if i.val = 0 then ((d : ℝ) + 1) / (d : ℝ) ^ 2
        else if i.val = 1 then ((d : ℝ) - 1) / (d : ℝ) ^ 2
        else 1 / (d : ℝ)
      have h10 : i1 ≠ i0 := by
        intro h
        have hv := congrArg Fin.val h
        simp [i0, i1] at hv
      have hi1_mem : i1 ∈ Finset.univ.erase i0 :=
        Finset.mem_erase.mpr ⟨h10, Finset.mem_univ i1⟩
      change ∑ i : Fin d, f i = 1
      rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i0),
        ← Finset.add_sum_erase (Finset.univ.erase i0) f hi1_mem]
      have hf0 : f i0 = ((d : ℝ) + 1) / (d : ℝ) ^ 2 := by simp [f, i0]
      have hf1 : f i1 = ((d : ℝ) - 1) / (d : ℝ) ^ 2 := by simp [f, i1]
      have hrest :
          ∑ i ∈ (Finset.univ.erase i0).erase i1, f i =
          ∑ _i ∈ (Finset.univ.erase i0).erase i1, (1 / (d : ℝ)) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne1 : i ≠ i1 := (Finset.mem_erase.mp hi).1
        have hne0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        have hv0 : i.val ≠ 0 := fun hz => hne0 (Fin.ext hz)
        have hv1 : i.val ≠ 1 := fun hz => hne1 (Fin.ext hz)
        simp [f, hv0, hv1]
      rw [hf0, hf1, hrest, Finset.sum_const, Finset.card_erase_of_mem hi1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcast : ((d - 1 - 1 : ℕ) : ℝ) = (d : ℝ) - 2 := by
        rw [show d - 1 - 1 = d - 2 by omega, Nat.cast_sub hd]
        norm_num
      rw [hcast]
      have hdne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hdne]
      ring)

def perturbedUniformState (d : ℕ) (hd : 2 ≤ d) : MState (Fin d) :=
  MState.ofClassical (perturbedUniformProb d hd)

end Definitions

section SpectralAndBounds

theorem modularVariance_eq_spectral_sum {d : ℕ} (ρ : MState (Fin d)) :
    modularVariance ρ =
      (∑ i : Fin d,
        if 0 < (ρ.spectrum i : ℝ) then
          (ρ.spectrum i : ℝ) * (Real.log (ρ.spectrum i : ℝ)) ^ 2
        else 0) - Sᵥₙ ρ ^ 2 ∧
    modularVariance ρ =
      (∑ i : Fin d,
        if 0 < (ρ.spectrum i : ℝ) then
          (ρ.spectrum i : ℝ) * (-Real.log (ρ.spectrum i : ℝ) - Sᵥₙ ρ) ^ 2
        else 0) ∧
    modularVariance ρ = ⟪ρ.M, (-ρ.M.log - Sᵥₙ ρ • 1) ^ 2⟫ ∧
    0 ≤ modularVariance ρ := by
  sorry

theorem uniform_entropyGap_and_modularVariance_zero (d : ℕ) (hd : 0 < d) :
    letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    Sᵥₙ (MState.uniform : MState (Fin d)) = Real.log (d : ℝ) ∧
    uniformEntropyGap (MState.uniform : MState (Fin d)) = 0 ∧
    modularVariance (MState.uniform : MState (Fin d)) = 0 := by
  sorry

theorem modularVariance_le_of_uniformEntropyGap {d : ℕ} (ρ : MState (Fin d)) :
    0 < d ∧
    0 ≤ uniformEntropyGap ρ ∧
    0 ≤ modularVariance ρ ∧
    modularVariance ρ ≤
      (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log (d : ℝ) +
        Real.sqrt (uniformEntropyGap ρ / 2) := by
  sorry

theorem modularVariance_eventually_lt_entropy
    (d : ℕ → ℕ) (ρ : ∀ n : ℕ, MState (Fin (d n)))
    (hd_top : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop)
    (hgap : ∃ δ < (1 / 2 : ℝ), ∀ᶠ n : ℕ in atTop, uniformEntropyGap (ρ n) ≤ δ) :
    ∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n) := by
  sorry

theorem fluctuationToEntropyRatio_tendsto_zero
    (d : ℕ → ℕ) (ρ : ∀ n : ℕ, MState (Fin (d n)))
    (hd_top : Tendsto (fun n : ℕ => (d n : ℝ)) atTop atTop)
    (hgap : Tendsto (fun n : ℕ => uniformEntropyGap (ρ n)) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Sᵥₙ (ρ n)) atTop atTop ∧
    (∀ᶠ n : ℕ in atTop, 0 < Sᵥₙ (ρ n)) ∧
    Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0) := by
  sorry

theorem spikyUniformState_gap_and_fluctuationRatio_tendsto_one :
    (∀ (d : ℕ) (hd : 3 ≤ d),
      0 < Sᵥₙ (spikyUniformState d hd) ∧
      0 < uniformEntropyGap (spikyUniformState d hd) ∧
      0 < modularVariance (spikyUniformState d hd)) ∧
    Tendsto
      (fun n : ℕ => uniformEntropyGap (spikyUniformState (n + 3) (Nat.le_add_left 3 n)))
      atTop (𝓝 1) ∧
    Tendsto
      (fun n : ℕ => fluctuationToEntropyRatio (spikyUniformState (n + 3) (Nat.le_add_left 3 n)))
      atTop (𝓝 1) := by
  sorry

end SpectralAndBounds

section ConcreteWitnesses

theorem witness_uniform_fin4_and_fin1 :
    0 < Sᵥₙ (MState.uniform : MState (Fin 4)) ∧
    Sᵥₙ (MState.uniform : MState (Fin 4)) = Real.log 4 ∧
    uniformEntropyGap (MState.uniform : MState (Fin 4)) = 0 ∧
    modularVariance (MState.uniform : MState (Fin 4)) = 0 ∧
    fluctuationToEntropyRatio (MState.uniform : MState (Fin 4)) = 0 ∧
    (∀ ρ : MState (Fin 1),
      Sᵥₙ ρ = 0 ∧ uniformEntropyGap ρ = 0 ∧ modularVariance ρ = 0) := by
  sorry

theorem witness_threeQuarter_fin2 :
    let ρ : MState (Fin 2) := perturbedUniformState 2 (le_refl 2)
    Sᵥₙ ρ = 2 * Real.log 2 - (3 / 4 : ℝ) * Real.log 3 ∧
    uniformEntropyGap ρ = (3 / 4 : ℝ) * Real.log 3 - Real.log 2 ∧
    modularVariance ρ = (3 / 16 : ℝ) * Real.log 3 ^ 2 ∧
    0 < Sᵥₙ ρ ∧
    0 < uniformEntropyGap ρ ∧
    0 < modularVariance ρ ∧
    modularVariance ρ <
      (uniformEntropyGap ρ + Real.sqrt (uniformEntropyGap ρ / 2)) * Real.log 2 +
        Real.sqrt (uniformEntropyGap ρ / 2) := by
  sorry

theorem witness_spikyUniform_fin3 :
    let ρ : MState (Fin 3) := spikyUniformState 3 (le_refl 3)
    0 < Sᵥₙ ρ ∧
    0 < uniformEntropyGap ρ ∧
    Sᵥₙ ρ < modularVariance ρ ∧
    1 < fluctuationToEntropyRatio ρ := by
  sorry

theorem witness_nonuniform_quiet_horizon_family :
    let ρ : ∀ n : ℕ, MState (Fin (n + 2)) :=
      fun n => perturbedUniformState (n + 2) (Nat.le_add_left 2 n)
    (∀ n : ℕ, 0 < uniformEntropyGap (ρ n) ∧ 0 < modularVariance (ρ n)) ∧
    Tendsto (fun n : ℕ => ((n + 2 : ℕ) : ℝ)) atTop atTop ∧
    Tendsto (fun n : ℕ => uniformEntropyGap (ρ n)) atTop (𝓝 0) ∧
    (∀ᶠ n : ℕ in atTop, modularVariance (ρ n) < Sᵥₙ (ρ n)) ∧
    Tendsto (fun n : ℕ => fluctuationToEntropyRatio (ρ n)) atTop (𝓝 0) := by
  sorry

end ConcreteWitnesses

end PhysProof.QuantumGravity.EntropyFluctuationBound
