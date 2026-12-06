import PhysProof.Foundations.QuantumDarwinism.ClassicalBroadcast
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Synergy Broadcast (CAS Counterexample) — The synergy counterexample — the dual of casBroadcastSetup. -/

namespace PhysProof

namespace QuantumDarwinism

noncomputable def synergyBroadcastSetup (N : ℕ) : QDarwinismSetup N where
  H_S := EuclideanSpace ℂ (Fin 2)
  H_E := fun _ => EuclideanSpace ℂ (Fin 2)
  ρ_S := mixedQubit
  system_entropy := vonNeumannEntropy mixedQubit
  hsystem_entropy := rfl
  S_fragment := fun F => (F.card : ℝ) * vonNeumannEntropy mixedQubit
  S_system_fragment := fun F =>
    if F = Finset.univ then (N : ℝ) * vonNeumannEntropy mixedQubit
    else ((F.card : ℝ) + 1) * vonNeumannEntropy mixedQubit
  S_fragment_nonneg := fun F =>
    mul_nonneg (Nat.cast_nonneg _) (vonNeumannEntropy_nonneg mixedQubit)
  S_system_fragment_nonneg := fun F => by
    have h0 := vonNeumannEntropy_nonneg mixedQubit
    split
    · exact mul_nonneg (Nat.cast_nonneg _) h0
    · have hc : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
      nlinarith
  subadditivity := fun F => by
    have h0 := vonNeumannEntropy_nonneg mixedQubit
    by_cases hF : F = Finset.univ
    · subst hF
      rw [if_pos rfl, Finset.card_univ, Fintype.card_fin]
      linarith
    · rw [if_neg hF]
      exact le_of_eq (by ring)

theorem synergy_I_proper {N : ℕ} (F : Finset (Fin N))
    (hF : F ≠ Finset.univ) :
    fragmentMutualInfo (synergyBroadcastSetup N) F = 0 := by
  change vonNeumannEntropy mixedQubit +
      (F.card : ℝ) * vonNeumannEntropy mixedQubit -
      (if F = Finset.univ then (N : ℝ) * vonNeumannEntropy mixedQubit
        else ((F.card : ℝ) + 1) * vonNeumannEntropy mixedQubit) = 0
  rw [if_neg hF]
  ring

theorem synergy_I_univ (N : ℕ) (_hN : 0 < N) :
    fragmentMutualInfo (synergyBroadcastSetup N) Finset.univ =
      (synergyBroadcastSetup N).system_entropy := by
  change vonNeumannEntropy mixedQubit +
      ((Finset.univ : Finset (Fin N)).card : ℝ) *
        vonNeumannEntropy mixedQubit -
      (if (Finset.univ : Finset (Fin N)) = Finset.univ
        then (N : ℝ) * vonNeumannEntropy mixedQubit
        else (((Finset.univ : Finset (Fin N)).card : ℝ) + 1) *
          vonNeumannEntropy mixedQubit) = vonNeumannEntropy mixedQubit
  rw [if_pos rfl, Finset.card_univ, Fintype.card_fin]
  ring

theorem synergy_no_plateau {N : ℕ} (F : Finset (Fin N))
    (hF : F ≠ Finset.univ) :
    fragmentMutualInfo (synergyBroadcastSetup N) F <
      (synergyBroadcastSetup N).system_entropy := by
  rw [synergy_I_proper F hF]
  exact mixedQubit_entropy_pos

theorem synergy_minSufficientFraction (N : ℕ) (hN : 1 ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    minSufficientFraction (synergyBroadcastSetup N) δ = 1 := by
  have hS : 0 < vonNeumannEntropy mixedQubit := mixedQubit_entropy_pos
  have hN0 : 0 < N := hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hmem : fragmentMutualInfo (synergyBroadcastSetup N) Finset.univ ≥
      (1 - δ) * (synergyBroadcastSetup N).system_entropy := by
    rw [synergy_I_univ N hN0]
    change vonNeumannEntropy mixedQubit ≥
      (1 - δ) * vonNeumannEntropy mixedQubit
    nlinarith
  unfold minSufficientFraction
  apply le_antisymm
  ·
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro y ⟨F, hF, rfl⟩
      positivity
    · refine ⟨Finset.univ, hmem, ?_⟩
      simp [div_self hN_pos.ne']
  ·
    apply le_csInf
    · exact ⟨_, Finset.univ, hmem, rfl⟩
    · rintro y ⟨F, hF, rfl⟩
      by_cases hFu : F = Finset.univ
      · subst hFu
        simp [div_self hN_pos.ne']
      · have h0 := synergy_I_proper F hFu
        rw [h0] at hF
        have hF' : (0 : ℝ) ≥
            (1 - δ) * vonNeumannEntropy mixedQubit := hF
        have h1δ : (0 : ℝ) < 1 - δ := by linarith
        have hpos := mul_pos h1δ hS
        linarith

theorem synergy_redundancy (N : ℕ) (hN : 1 ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    redundancy (synergyBroadcastSetup N) δ = 1 := by
  unfold redundancy
  rw [synergy_minSufficientFraction N hN δ hδ0 hδ1]
  norm_num

theorem synergy_not_pure (N : ℕ) (hN : 0 < N) :
    IsEmpty (PureGlobalState (synergyBroadcastSetup N)) := by
  refine ⟨fun hpure => ?_⟩
  have h0 : (if (Finset.univ : Finset (Fin N)) = Finset.univ
      then (N : ℝ) * vonNeumannEntropy mixedQubit
      else (((Finset.univ : Finset (Fin N)).card : ℝ) + 1) *
        vonNeumannEntropy mixedQubit) = 0 := hpure.S_global_zero
  rw [if_pos rfl] at h0
  have hS := mixedQubit_entropy_pos
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  nlinarith

noncomputable def synergyBroadcastZeroPure :
    PureGlobalState (synergyBroadcastSetup 0) where
  S_global_zero := by
    change (if (Finset.univ : Finset (Fin 0)) = Finset.univ
      then ((0 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit
      else (((Finset.univ : Finset (Fin 0)).card : ℝ) + 1) *
        vonNeumannEntropy mixedQubit) = 0
    rw [if_pos rfl]
    norm_num
  fragment_complement := fun F => by
    have hu : Fᶜ = (Finset.univ : Finset (Fin 0)) :=
      Finset.eq_univ_of_forall fun x => x.elim0
    have hc : F.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty F)
    change (F.card : ℝ) * vonNeumannEntropy mixedQubit =
      (if Fᶜ = Finset.univ
        then ((0 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit
        else ((Fᶜ.card : ℝ) + 1) * vonNeumannEntropy mixedQubit)
    rw [hu, if_pos rfl, hc]
  system_fragment_complement := fun F => by
    have hu : F = (Finset.univ : Finset (Fin 0)) :=
      Finset.eq_univ_of_forall fun x => x.elim0
    have hc : Fᶜ.card = 0 :=
      Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty Fᶜ)
    change (if F = Finset.univ
        then ((0 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit
        else ((F.card : ℝ) + 1) * vonNeumannEntropy mixedQubit) =
      (Fᶜ.card : ℝ) * vonNeumannEntropy mixedQubit
    rw [if_pos hu, hc]

theorem synergy_zero_violates_arakiLieb :
    ¬ ((synergyBroadcastSetup 0).system_entropy -
        (synergyBroadcastSetup 0).S_fragment Finset.univ ≤
      (synergyBroadcastSetup 0).S_system_fragment Finset.univ) := by
  intro h
  have h' : vonNeumannEntropy mixedQubit -
      ((Finset.univ : Finset (Fin 0)).card : ℝ) *
        vonNeumannEntropy mixedQubit ≤
      (if (Finset.univ : Finset (Fin 0)) = Finset.univ
        then ((0 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit
        else (((Finset.univ : Finset (Fin 0)).card : ℝ) + 1) *
          vonNeumannEntropy mixedQubit) := h
  rw [if_pos rfl] at h'
  have hc : ((Finset.univ : Finset (Fin 0)).card : ℝ) = 0 := by simp
  rw [hc] at h'
  norm_num at h'
  linarith [mixedQubit_entropy_pos]

theorem synergy_arakiLieb (N : ℕ) (hN : 0 < N) (F : Finset (Fin N)) :
    (synergyBroadcastSetup N).system_entropy -
        (synergyBroadcastSetup N).S_fragment F ≤
      (synergyBroadcastSetup N).S_system_fragment F := by
  have hS := mixedQubit_entropy_pos
  have hc : (0 : ℝ) ≤ (F.card : ℝ) := Nat.cast_nonneg _
  change vonNeumannEntropy mixedQubit -
      (F.card : ℝ) * vonNeumannEntropy mixedQubit ≤
      (if F = Finset.univ then (N : ℝ) * vonNeumannEntropy mixedQubit
        else ((F.card : ℝ) + 1) * vonNeumannEntropy mixedQubit)
  by_cases hFu : F = Finset.univ
  · subst hFu
    rw [if_pos rfl, Finset.card_univ, Fintype.card_fin]
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  · rw [if_neg hFu]
    nlinarith

example : redundancy (synergyBroadcastSetup 3) (1 / 2) = 1 := by
  rw [synergy_redundancy 3 (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)]

example : fragmentMutualInfo (synergyBroadcastSetup 3) {0} = 0 :=
  synergy_I_proper {0} (by decide)

example : fragmentMutualInfo (synergyBroadcastSetup 3) {0, 1} = 0 :=
  synergy_I_proper {0, 1} (by decide)

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.synergy_I_proper
assert_no_sorry QuantumDarwinism.synergy_I_univ
assert_no_sorry QuantumDarwinism.synergy_no_plateau
assert_no_sorry QuantumDarwinism.synergy_minSufficientFraction
assert_no_sorry QuantumDarwinism.synergy_redundancy
assert_no_sorry QuantumDarwinism.synergy_not_pure
assert_no_sorry QuantumDarwinism.synergy_zero_violates_arakiLieb
assert_no_sorry QuantumDarwinism.synergy_arakiLieb
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel synergy_I_proper
assert_pure_kernel synergy_I_univ
assert_pure_kernel synergy_no_plateau
assert_pure_kernel synergy_minSufficientFraction
assert_pure_kernel synergy_redundancy
assert_pure_kernel synergy_not_pure
assert_pure_kernel synergy_zero_violates_arakiLieb
assert_pure_kernel synergy_arakiLieb
end PhysProof.QuantumDarwinism
