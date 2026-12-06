import PhysProof.Foundations.QuantumDarwinism.Redundancy
import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcast
import PhysProof.Physics.Quantum.BekensteinBound
import PhysProof.Util.AssertPureKernel

/-! QD Objectivity Bound — Objectivity costs geometry — the Bekenstein bound caps quantum-Darwinist redundancy. -/

namespace PhysProof

namespace QuantumDarwinism

theorem system_entropy_le_bekenstein
    {N : ℕ} (setup : QDarwinismSetup N) (R E : ℝ)
    (hdim : 0 < Module.finrank ℂ setup.H_S)
    (hcapS : (Module.finrank ℂ setup.H_S : ℝ) ≤ bekensteinMaxStates R E) :
    setup.system_entropy ≤ bekensteinBound R E := by
  rw [setup.hsystem_entropy]
  refine (vonNeumannEntropy_le_log_finrank setup.ρ_S hdim).trans ?_
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hdim)]
  exact hcapS

theorem minSufficientFraction_ge_inv_card
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ1 : δ < 1)
    (hsys : 0 < setup.system_entropy)
    (hI_empty : fragmentMutualInfo setup ∅ = 0)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy) :
    1 / (N : ℝ) ≤ minSufficientFraction setup δ := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hempty_not : ¬(fragmentMutualInfo setup ∅ ≥
      (1 - δ) * setup.system_entropy) := by
    rw [hI_empty]; push_neg; exact mul_pos (by linarith) hsys
  obtain ⟨F₀, hF₀⟩ := hne
  unfold minSufficientFraction
  apply le_csInf
  ·
    exact ⟨(F₀.card : ℝ) / N, F₀, hF₀, rfl⟩
  ·
    rintro y ⟨G, hG_thresh, hyeq⟩
    rw [← hyeq]
    apply div_le_div_of_nonneg_right _ hN_pos.le
    rw [Nat.one_le_cast, Nat.one_le_iff_ne_zero, Finset.card_ne_zero]
    rw [Finset.nonempty_iff_ne_empty]
    intro hGempty
    rw [hGempty] at hG_thresh
    exact hempty_not hG_thresh

theorem minSufficientFraction_pos
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ1 : δ < 1) (hsys : 0 < setup.system_entropy)
    (hI_empty : fragmentMutualInfo setup ∅ = 0)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy) :
    0 < minSufficientFraction setup δ :=
  lt_of_lt_of_le (div_pos one_pos (Nat.cast_pos.mpr hN))
    (minSufficientFraction_ge_inv_card hN setup δ hδ1 hsys hI_empty hne)

theorem redundancy_le_card_env
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ1 : δ < 1) (hsys : 0 < setup.system_entropy)
    (hI_empty : fragmentMutualInfo setup ∅ = 0)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy) :
    redundancy setup δ ≤ (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h := one_div_le_one_div_of_le (div_pos one_pos hN_pos)
    (minSufficientFraction_ge_inv_card hN setup δ hδ1 hsys hI_empty hne)
  unfold redundancy
  calc 1 / minSufficientFraction setup δ
      ≤ 1 / (1 / (N : ℝ)) := h
    _ = (N : ℝ) := one_div_one_div _

theorem sufficient_fragment_card_lower_bound
    {N : ℕ} (setup : QDarwinismSetup N) (δ : ℝ) (L : ℝ)
    (hAL : ∀ F : Finset (Fin N),
      setup.system_entropy - setup.S_fragment F ≤ setup.S_system_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    {F : Finset (Fin N)}
    (hF : fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy) :
    (1 - δ) * setup.system_entropy ≤ 2 * ((F.card : ℝ) * L) := by
  have h1 := hAL F
  have h2 := hcap F
  unfold fragmentMutualInfo at hF
  linarith

theorem redundancy_le_of_capacity
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ1 : δ < 1)
    (hsys : 0 < setup.system_entropy)
    (L : ℝ) (hL : 0 < L)
    (hAL : ∀ F : Finset (Fin N),
      setup.system_entropy - setup.S_fragment F ≤ setup.S_system_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy) :
    redundancy setup δ * ((1 - δ) * setup.system_entropy) ≤
      2 * (N : ℝ) * L := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD : 0 < (1 - δ) * setup.system_entropy := mul_pos (by linarith) hsys
  have hNL : (0 : ℝ) < 2 * (N : ℝ) * L := by positivity
  have hlb : (1 - δ) * setup.system_entropy / (2 * (N : ℝ) * L) ≤
      minSufficientFraction setup δ := by
    obtain ⟨F₀, hF₀⟩ := hne
    unfold minSufficientFraction
    apply le_csInf
    · exact ⟨(F₀.card : ℝ) / N, F₀, hF₀, rfl⟩
    · rintro y ⟨G, hG_thresh, hyeq⟩
      rw [← hyeq]
      rw [div_le_div_iff₀ hNL hN_pos]
      have hG := sufficient_fragment_card_lower_bound setup δ L hAL hcap hG_thresh
      calc (1 - δ) * setup.system_entropy * (N : ℝ)
          ≤ 2 * ((G.card : ℝ) * L) * (N : ℝ) :=
            mul_le_mul_of_nonneg_right hG hN_pos.le
        _ = (G.card : ℝ) * (2 * (N : ℝ) * L) := by ring
  have hred : redundancy setup δ ≤
      2 * (N : ℝ) * L / ((1 - δ) * setup.system_entropy) := by
    unfold redundancy
    have h := one_div_le_one_div_of_le (div_pos hD hNL) hlb
    rwa [one_div_div] at h
  calc redundancy setup δ * ((1 - δ) * setup.system_entropy)
      ≤ (2 * (N : ℝ) * L / ((1 - δ) * setup.system_entropy)) *
          ((1 - δ) * setup.system_entropy) :=
        mul_le_mul_of_nonneg_right hred hD.le
    _ = 2 * (N : ℝ) * L := div_mul_cancel₀ _ (ne_of_gt hD)

theorem objectivity_geometrically_bounded
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ1 : δ < 1) (hsys : 0 < setup.system_entropy)
    (L : ℝ) (hL : 0 < L)
    (hAL : ∀ F : Finset (Fin N),
      setup.system_entropy - setup.S_fragment F ≤ setup.S_system_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy)
    (R E : ℝ)
    (hBek : (N : ℝ) * L ≤ bekensteinBound R E) :
    redundancy setup δ * ((1 - δ) * setup.system_entropy) ≤
      2 * bekensteinBound R E := by
  have h := redundancy_le_of_capacity hN setup δ hδ1 hsys L hL hAL hcap hne
  linarith

theorem objectivity_finite_in_bounded_region
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ1 : δ < 1) (hsys : 0 < setup.system_entropy)
    (L : ℝ) (hL : 0 < L)
    (hAL : ∀ F : Finset (Fin N),
      setup.system_entropy - setup.S_fragment F ≤ setup.S_system_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy)
    (R E : ℝ)
    (hBek : (N : ℝ) * L ≤ bekensteinBound R E) :
    redundancy setup δ ≤
      4 * Real.pi * R * E / ((1 - δ) * setup.system_entropy) := by
  have hD : 0 < (1 - δ) * setup.system_entropy := mul_pos (by linarith) hsys
  rw [le_div_iff₀ hD]
  have h := objectivity_geometrically_bounded hN setup δ hδ1 hsys L hL
    hAL hcap hne R E hBek
  have hunfold : 2 * bekensteinBound R E = 4 * Real.pi * R * E := by
    unfold bekensteinBound; ring
  linarith

noncomputable def mixedQubit : DensityOperator (EuclideanSpace ℂ (Fin 2)) where
  op := (((2⁻¹ : ℝ) : ℂ)) • LinearMap.id
  hermitian := fun φ ψ => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  pos := fun ψ => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]
    show 0 ≤ RCLike.re ((RCLike.ofReal (K := ℂ) (2⁻¹ : ℝ)) * inner ℂ ψ ψ)
    rw [RCLike.re_ofReal_mul]
    exact mul_nonneg (by norm_num) inner_self_nonneg
  trace_one := by
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [finrank_euclideanSpace_fin]
    push_cast
    norm_num

theorem mixedQubit_not_pure : ¬ mixedQubit.IsPure := by
  intro h
  have htr := congrArg (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 2))) h
  simp only [mixedQubit, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.id_comp, smul_smul, map_smul, LinearMap.trace_id,
    smul_eq_mul] at htr
  rw [finrank_euclideanSpace_fin] at htr
  push_cast at htr
  norm_num at htr

theorem mixedQubit_entropy_pos : 0 < vonNeumannEntropy mixedQubit := by
  rcases lt_or_eq_of_le (vonNeumannEntropy_nonneg mixedQubit) with h | h
  · exact h
  · exact absurd ((vonNeumannEntropy_zero_iff_pure mixedQubit).mp h.symm)
      mixedQubit_not_pure

noncomputable def broadcastQubitSetup : QDarwinismSetup 2 where
  H_S := EuclideanSpace ℂ (Fin 2)
  H_E := fun _ => EuclideanSpace ℂ (Fin 2)
  ρ_S := mixedQubit
  system_entropy := vonNeumannEntropy mixedQubit
  hsystem_entropy := rfl
  S_fragment := fun F =>
    if F = ∅ then 0 else vonNeumannEntropy mixedQubit
  S_system_fragment := fun F =>
    if F = Finset.univ then 0 else vonNeumannEntropy mixedQubit
  S_fragment_nonneg := fun F => by
    split
    · exact le_rfl
    · exact vonNeumannEntropy_nonneg mixedQubit
  S_system_fragment_nonneg := fun F => by
    split
    · exact le_rfl
    · exact vonNeumannEntropy_nonneg mixedQubit
  subadditivity := fun F => by
    have h0 := vonNeumannEntropy_nonneg mixedQubit
    split <;> split <;> linarith

theorem broadcastQubit_plateau :
    fragmentMutualInfo broadcastQubitSetup {0} =
      broadcastQubitSetup.system_entropy := by
  unfold fragmentMutualInfo broadcastQubitSetup
  norm_num [Finset.eq_univ_iff_forall]

theorem broadcastQubit_I_empty :
    fragmentMutualInfo broadcastQubitSetup ∅ = 0 := by
  unfold fragmentMutualInfo broadcastQubitSetup
  norm_num [Finset.eq_univ_iff_forall]

noncomputable def broadcastQubitPure : PureGlobalState broadcastQubitSetup where
  S_global_zero := by
    show (if (Finset.univ : Finset (Fin 2)) = Finset.univ then (0 : ℝ)
      else vonNeumannEntropy mixedQubit) = 0
    rw [if_pos rfl]
  fragment_complement := fun F => by
    show (if F = ∅ then (0 : ℝ) else vonNeumannEntropy mixedQubit) =
      (if Fᶜ = Finset.univ then (0 : ℝ) else vonNeumannEntropy mixedQubit)
    simp only [Finset.compl_eq_univ_iff]
  system_fragment_complement := fun F => by
    show (if F = Finset.univ then (0 : ℝ) else vonNeumannEntropy mixedQubit) =
      (if Fᶜ = ∅ then (0 : ℝ) else vonNeumannEntropy mixedQubit)
    simp only [Finset.compl_eq_empty_iff]

theorem broadcastQubit_full_env_ceiling :
    fragmentMutualInfo broadcastQubitSetup Finset.univ =
      2 * broadcastQubitSetup.system_entropy := by
  have h := complementary_redundancy broadcastQubitSetup Finset.univ
    broadcastQubitPure
  rw [Finset.compl_univ, broadcastQubit_I_empty] at h
  linarith

theorem broadcastQubit_mutualInfo_of_ne (F : Finset (Fin 2)) (hFe : F ≠ ∅)
    (hFu : F ≠ Finset.univ) :
    fragmentMutualInfo broadcastQubitSetup F =
      broadcastQubitSetup.system_entropy := by
  show vonNeumannEntropy mixedQubit +
      (if F = ∅ then 0 else vonNeumannEntropy mixedQubit) -
      (if F = Finset.univ then 0 else vonNeumannEntropy mixedQubit) =
    vonNeumannEntropy mixedQubit
  rw [if_neg hFe, if_neg hFu]
  ring

theorem broadcastQubit_minSufficientFraction :
    minSufficientFraction broadcastQubitSetup (1/2) = 1/2 := by
  have hS : 0 < vonNeumannEntropy mixedQubit := mixedQubit_entropy_pos
  have hmem : fragmentMutualInfo broadcastQubitSetup {0} ≥
      (1 - 1/2) * broadcastQubitSetup.system_entropy := by
    rw [broadcastQubit_plateau]
    show vonNeumannEntropy mixedQubit ≥
      (1 - 1/2) * vonNeumannEntropy mixedQubit
    linarith
  unfold minSufficientFraction
  apply le_antisymm
  ·
    apply csInf_le
    · refine ⟨0, ?_⟩
      rintro y ⟨F, hF, rfl⟩
      positivity
    · exact ⟨{0}, hmem, by norm_num⟩
  ·
    apply le_csInf
    · exact ⟨(({0} : Finset (Fin 2)).card : ℝ) / 2, {0}, hmem, rfl⟩
    · rintro y ⟨F, hF, rfl⟩
      have hFe : F ≠ ∅ := by
        rintro rfl
        rw [broadcastQubit_I_empty] at hF
        have hrw : (1 - 1/2 : ℝ) * broadcastQubitSetup.system_entropy =
            (1/2) * vonNeumannEntropy mixedQubit := by
          show (1 - 1/2 : ℝ) * vonNeumannEntropy mixedQubit = _
          ring
        rw [hrw] at hF
        nlinarith
      have hone : (1 : ℝ) ≤ (F.card : ℝ) := by
        have h1 : 1 ≤ F.card :=
          Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFe)
        exact_mod_cast h1
      show (1 : ℝ) / 2 ≤ (F.card : ℝ) / (2 : ℕ)
      push_cast
      linarith

theorem broadcastQubit_redundancy :
    redundancy broadcastQubitSetup (1/2) = 2 := by
  unfold redundancy
  rw [broadcastQubit_minSufficientFraction]
  norm_num

theorem broadcastQubit_objectivity_bound :
    redundancy broadcastQubitSetup (1/2) *
      ((1 - 1/2) * broadcastQubitSetup.system_entropy) ≤
      2 * (2 : ℝ) * vonNeumannEntropy mixedQubit := by
  have hS : 0 < vonNeumannEntropy mixedQubit := mixedQubit_entropy_pos
  refine redundancy_le_of_capacity (by norm_num) broadcastQubitSetup (1/2)
    (by norm_num) hS (vonNeumannEntropy mixedQubit) hS ?_ ?_ ?_
  ·
    intro F
    show vonNeumannEntropy mixedQubit -
        (if F = ∅ then 0 else vonNeumannEntropy mixedQubit) ≤
        (if F = Finset.univ then 0 else vonNeumannEntropy mixedQubit)
    by_cases hFe : F = ∅
    · subst hFe
      rw [if_pos rfl,
        if_neg (by decide : ¬(∅ : Finset (Fin 2)) = Finset.univ)]
      linarith
    · by_cases hFu : F = Finset.univ
      · subst hFu
        rw [if_neg (by decide : ¬(Finset.univ : Finset (Fin 2)) = ∅),
          if_pos rfl]
        linarith
      · rw [if_neg hFe, if_neg hFu]
        linarith
  ·
    intro F
    show (if F = ∅ then 0 else vonNeumannEntropy mixedQubit) ≤
        (F.card : ℝ) * vonNeumannEntropy mixedQubit
    by_cases hFe : F = ∅
    · subst hFe
      rw [if_pos rfl]
      exact mul_nonneg (Nat.cast_nonneg _) (vonNeumannEntropy_nonneg mixedQubit)
    · have hcard : 1 ≤ F.card :=
        Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hFe)
      have hcardR : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast hcard
      rw [if_neg hFe]
      nlinarith
  ·
    refine ⟨{0}, ?_⟩
    rw [broadcastQubit_plateau]
    show broadcastQubitSetup.system_entropy ≥
      (1 - 1/2) * broadcastQubitSetup.system_entropy
    have : (0:ℝ) < broadcastQubitSetup.system_entropy := mixedQubit_entropy_pos
    linarith

example : broadcastQubitSetup.system_entropy ≤ bekensteinBound 1 1 := by
  refine system_entropy_le_bekenstein broadcastQubitSetup 1 1 ?_ ?_
  · show 0 < Module.finrank ℂ (EuclideanSpace ℂ (Fin 2))
    rw [finrank_euclideanSpace_fin]; norm_num
  · show (Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) : ℝ) ≤
      bekensteinMaxStates 1 1
    rw [finrank_euclideanSpace_fin]
    unfold bekensteinMaxStates bekensteinBound
    have h1 : (2 : ℝ) * Real.pi * 1 * 1 + 1 ≤ Real.exp (2 * Real.pi * 1 * 1) :=
      Real.add_one_le_exp _
    have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    push_cast
    linarith

theorem broadcastQubit_singleton_meets_half (k : Fin 2) :
    fragmentMutualInfo broadcastQubitSetup {k} ≥
      (1 - 1/2) * broadcastQubitSetup.system_entropy := by
  have hne_univ : ({k} : Finset (Fin 2)) ≠ Finset.univ := by
    intro h
    have hcard := congrArg Finset.card h
    simp [Finset.card_univ] at hcard
  rw [broadcastQubit_mutualInfo_of_ne {k} (Finset.singleton_ne_empty k)
    hne_univ]
  have hS : 0 < vonNeumannEntropy mixedQubit := mixedQubit_entropy_pos
  change vonNeumannEntropy mixedQubit ≥
    (1 - 1/2) * vonNeumannEntropy mixedQubit
  linarith

def broadcastQubit_strongQD :
    StrongQuantumDarwinism broadcastQubitSetup (fun k => {k}) (1/2) (1/2) where
  high_mutual_info := broadcastQubit_singleton_meets_half
  low_discord := broadcastQubit_singleton_meets_half

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.system_entropy_le_bekenstein
assert_no_sorry QuantumDarwinism.minSufficientFraction_ge_inv_card
assert_no_sorry QuantumDarwinism.minSufficientFraction_pos
assert_no_sorry QuantumDarwinism.redundancy_le_card_env
assert_no_sorry QuantumDarwinism.sufficient_fragment_card_lower_bound
assert_no_sorry QuantumDarwinism.redundancy_le_of_capacity
assert_no_sorry QuantumDarwinism.objectivity_geometrically_bounded
assert_no_sorry QuantumDarwinism.objectivity_finite_in_bounded_region
assert_no_sorry QuantumDarwinism.mixedQubit_not_pure
assert_no_sorry QuantumDarwinism.mixedQubit_entropy_pos
assert_no_sorry QuantumDarwinism.broadcastQubit_objectivity_bound
assert_no_sorry QuantumDarwinism.broadcastQubit_plateau
assert_no_sorry QuantumDarwinism.broadcastQubit_I_empty
assert_no_sorry QuantumDarwinism.broadcastQubit_full_env_ceiling
assert_no_sorry QuantumDarwinism.broadcastQubit_mutualInfo_of_ne
assert_no_sorry QuantumDarwinism.broadcastQubit_minSufficientFraction
assert_no_sorry QuantumDarwinism.broadcastQubit_redundancy
assert_no_sorry QuantumDarwinism.broadcastQubit_singleton_meets_half
assert_no_sorry QuantumDarwinism.broadcastQubit_strongQD
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel system_entropy_le_bekenstein
assert_pure_kernel redundancy_le_of_capacity
assert_pure_kernel objectivity_geometrically_bounded
assert_pure_kernel objectivity_finite_in_bounded_region
assert_pure_kernel broadcastQubit_objectivity_bound
assert_pure_kernel broadcastQubit_minSufficientFraction
assert_pure_kernel broadcastQubit_redundancy
assert_pure_kernel broadcastQubit_strongQD
end PhysProof.QuantumDarwinism
