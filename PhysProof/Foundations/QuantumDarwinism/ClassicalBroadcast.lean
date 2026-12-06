import PhysProof.Foundations.QuantumDarwinism.ObjectivitySharpness
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Classical Broadcast (CAS) — The first general-N QDarwinismSetup instance — a classical coarse-graining / complex-adaptive-systems (CAS) reading of redundancy. -/

namespace PhysProof

namespace QuantumDarwinism

noncomputable def casBroadcastSetup (N : ℕ) : QDarwinismSetup N where
  H_S := EuclideanSpace ℂ (Fin 2)
  H_E := fun _ => EuclideanSpace ℂ (Fin 2)
  ρ_S := mixedQubit
  system_entropy := vonNeumannEntropy mixedQubit
  hsystem_entropy := rfl
  S_fragment := fun F =>
    if F = ∅ then 0 else vonNeumannEntropy mixedQubit
  S_system_fragment := fun _ => vonNeumannEntropy mixedQubit
  S_fragment_nonneg := fun F => by
    split
    · exact le_rfl
    · exact vonNeumannEntropy_nonneg mixedQubit
  S_system_fragment_nonneg := fun _ => vonNeumannEntropy_nonneg mixedQubit
  subadditivity := fun F => by
    have h0 := vonNeumannEntropy_nonneg mixedQubit
    split <;> linarith

theorem casBroadcast_plateau (N : ℕ) (F : Finset (Fin N)) (hFe : F ≠ ∅) :
    fragmentMutualInfo (casBroadcastSetup N) F =
      (casBroadcastSetup N).system_entropy := by
  change vonNeumannEntropy mixedQubit +
      (if F = ∅ then (0 : ℝ) else vonNeumannEntropy mixedQubit) -
      vonNeumannEntropy mixedQubit = vonNeumannEntropy mixedQubit
  rw [if_neg hFe]
  ring

theorem casBroadcast_I_empty (N : ℕ) :
    fragmentMutualInfo (casBroadcastSetup N) (∅ : Finset (Fin N)) = 0 := by
  change vonNeumannEntropy mixedQubit +
      (if (∅ : Finset (Fin N)) = ∅ then (0 : ℝ)
        else vonNeumannEntropy mixedQubit) -
      vonNeumannEntropy mixedQubit = 0
  rw [if_pos rfl]
  ring

theorem casBroadcast_ceiling_eq_S (N : ℕ) (hN : 0 < N) :
    fragmentMutualInfo (casBroadcastSetup N) Finset.univ =
      (casBroadcastSetup N).system_entropy := by
  have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN
  exact casBroadcast_plateau N Finset.univ Finset.univ_nonempty.ne_empty

theorem casBroadcast_not_pure (N : ℕ) :
    IsEmpty (PureGlobalState (casBroadcastSetup N)) := by
  refine ⟨fun hpure => ?_⟩
  have h0 : vonNeumannEntropy mixedQubit = 0 := hpure.S_global_zero
  exact absurd h0 (ne_of_gt mixedQubit_entropy_pos)

theorem casBroadcast_holevo_all (N : ℕ) (F : Finset (Fin N)) :
    fragmentMutualInfo (casBroadcastSetup N) F ≤
      (casBroadcastSetup N).S_fragment F := by
  by_cases hFe : F = ∅
  · subst hFe
    rw [casBroadcast_I_empty]
    exact (casBroadcastSetup N).S_fragment_nonneg ∅
  · rw [casBroadcast_plateau N F hFe]
    change vonNeumannEntropy mixedQubit ≤
      if F = ∅ then (0 : ℝ) else vonNeumannEntropy mixedQubit
    rw [if_neg hFe]

theorem casBroadcast_holevo (N : ℕ) (F : Finset (Fin N))
    (_hF : F ≠ Finset.univ) :
    fragmentMutualInfo (casBroadcastSetup N) F ≤
      (casBroadcastSetup N).S_fragment F :=
  casBroadcast_holevo_all N F

theorem casBroadcast_arakiLieb (N : ℕ) (F : Finset (Fin N)) :
    (casBroadcastSetup N).system_entropy -
      (casBroadcastSetup N).S_fragment F ≤
      (casBroadcastSetup N).S_system_fragment F := by
  have h0 := vonNeumannEntropy_nonneg mixedQubit
  change vonNeumannEntropy mixedQubit -
      (if F = ∅ then (0 : ℝ) else vonNeumannEntropy mixedQubit) ≤
      vonNeumannEntropy mixedQubit
  split <;> linarith

theorem casBroadcast_minSufficientFraction (N : ℕ) (hN : 1 ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    minSufficientFraction (casBroadcastSetup N) δ = 1 / N := by
  have hS : 0 < vonNeumannEntropy mixedQubit := mixedQubit_entropy_pos
  have hN0 : 0 < N := hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
  have hmem : fragmentMutualInfo (casBroadcastSetup N)
      {(⟨0, hN0⟩ : Fin N)} ≥
      (1 - δ) * (casBroadcastSetup N).system_entropy := by
    rw [casBroadcast_plateau N _ (Finset.singleton_ne_empty _)]
    change vonNeumannEntropy mixedQubit ≥
      (1 - δ) * vonNeumannEntropy mixedQubit
    linarith [mul_nonneg hδ0 hS.le]
  unfold minSufficientFraction
  apply le_antisymm
  ·
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro y ⟨F, hF, rfl⟩
      positivity
    · refine ⟨{(⟨0, hN0⟩ : Fin N)}, hmem, ?_⟩
      rw [Finset.card_singleton]
      norm_num
  ·
    apply le_csInf
    · exact ⟨_, {(⟨0, hN0⟩ : Fin N)}, hmem, rfl⟩
    · rintro y ⟨F, hF, rfl⟩
      have hFe : F ≠ ∅ := by
        intro hFempty
        subst hFempty
        rw [casBroadcast_I_empty] at hF
        have hF' : (0 : ℝ) ≥ (1 - δ) * vonNeumannEntropy mixedQubit := hF
        have h1δ : (0 : ℝ) < 1 - δ := by linarith
        have hpos := mul_pos h1δ hS
        linarith
      have hcard : (1 : ℝ) ≤ (F.card : ℝ) := by
        exact_mod_cast Finset.card_pos.mpr
          (Finset.nonempty_iff_ne_empty.mpr hFe)
      rw [div_le_div_iff₀ hN_pos hN_pos]
      exact mul_le_mul_of_nonneg_right hcard hN_pos.le

theorem casBroadcast_redundancy (N : ℕ) (hN : 1 ≤ N)
    (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    redundancy (casBroadcastSetup N) δ = N := by
  unfold redundancy
  rw [casBroadcast_minSufficientFraction N hN δ hδ0 hδ1, one_div_one_div]

example : redundancy (casBroadcastSetup 3) (1 / 2) = 3 := by
  rw [casBroadcast_redundancy 3 (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)]
  norm_num

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.casBroadcast_plateau
assert_no_sorry QuantumDarwinism.casBroadcast_I_empty
assert_no_sorry QuantumDarwinism.casBroadcast_ceiling_eq_S
assert_no_sorry QuantumDarwinism.casBroadcast_not_pure
assert_no_sorry QuantumDarwinism.casBroadcast_holevo_all
assert_no_sorry QuantumDarwinism.casBroadcast_holevo
assert_no_sorry QuantumDarwinism.casBroadcast_arakiLieb
assert_no_sorry QuantumDarwinism.casBroadcast_minSufficientFraction
assert_no_sorry QuantumDarwinism.casBroadcast_redundancy
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel casBroadcast_plateau
assert_pure_kernel casBroadcast_ceiling_eq_S
assert_pure_kernel casBroadcast_not_pure
assert_pure_kernel casBroadcast_minSufficientFraction
assert_pure_kernel casBroadcast_redundancy
end PhysProof.QuantumDarwinism
