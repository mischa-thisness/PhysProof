import PhysProof.Foundations.QuantumDarwinism.ObjectivityBound
import PhysProof.Util.AssertPureKernel

/-! QD Sharp Constant — The factor 2 in the Objectivity Bound is sharp, and it is exactly the quantum/classical divide. -/

namespace PhysProof

namespace QuantumDarwinism

theorem redundancy_le_of_capacity_classical
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hsys : 0 < setup.system_entropy)
    (L : ℝ) (hL : 0 < L)
    (hcapS : setup.system_entropy ≤ (N : ℝ) * L)
    (hHolevo : ∀ F : Finset (Fin N), F ≠ Finset.univ →
      fragmentMutualInfo setup F ≤ setup.S_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy) :
    redundancy setup δ * ((1 - δ) * setup.system_entropy) ≤ (N : ℝ) * L := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hD : 0 < (1 - δ) * setup.system_entropy := mul_pos (by linarith) hsys
  have hNL : (0 : ℝ) < (N : ℝ) * L := by positivity
  have hlb : (1 - δ) * setup.system_entropy / ((N : ℝ) * L) ≤
      minSufficientFraction setup δ := by
    obtain ⟨F₀, hF₀⟩ := hne
    unfold minSufficientFraction
    apply le_csInf
    · exact ⟨(F₀.card : ℝ) / N, F₀, hF₀, rfl⟩
    · rintro y ⟨G, hG_thresh, hyeq⟩
      rw [← hyeq]
      rw [div_le_div_iff₀ hNL hN_pos]
      by_cases hGu : G = Finset.univ
      ·
        subst hGu
        have hcard : ((Finset.univ : Finset (Fin N)).card : ℝ) = (N : ℝ) := by
          simp
        rw [hcard]
        have h1 : (1 - δ) * setup.system_entropy ≤ (N : ℝ) * L :=
          le_trans (by nlinarith) hcapS
        nlinarith
      ·
        have hchain : (1 - δ) * setup.system_entropy ≤ (G.card : ℝ) * L :=
          le_trans (le_trans hG_thresh (hHolevo G hGu)) (hcap G)
        calc (1 - δ) * setup.system_entropy * (N : ℝ)
            ≤ (G.card : ℝ) * L * (N : ℝ) :=
              mul_le_mul_of_nonneg_right hchain hN_pos.le
          _ = (G.card : ℝ) * ((N : ℝ) * L) := by ring
  have hred : redundancy setup δ ≤
      (N : ℝ) * L / ((1 - δ) * setup.system_entropy) := by
    unfold redundancy
    have h := one_div_le_one_div_of_le (div_pos hD hNL) hlb
    rwa [one_div_div] at h
  calc redundancy setup δ * ((1 - δ) * setup.system_entropy)
      ≤ ((N : ℝ) * L / ((1 - δ) * setup.system_entropy)) *
          ((1 - δ) * setup.system_entropy) :=
        mul_le_mul_of_nonneg_right hred hD.le
    _ = (N : ℝ) * L := div_mul_cancel₀ _ (ne_of_gt hD)

theorem objectivity_geometrically_bounded_classical
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hsys : 0 < setup.system_entropy)
    (L : ℝ) (hL : 0 < L)
    (hcapS : setup.system_entropy ≤ (N : ℝ) * L)
    (hHolevo : ∀ F : Finset (Fin N), F ≠ Finset.univ →
      fragmentMutualInfo setup F ≤ setup.S_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy)
    (R E : ℝ)
    (hBek : (N : ℝ) * L ≤ bekensteinBound R E) :
    redundancy setup δ * ((1 - δ) * setup.system_entropy) ≤
      bekensteinBound R E :=
  le_trans (redundancy_le_of_capacity_classical hN setup δ hδ0 hδ1 hsys
    L hL hcapS hHolevo hcap hne) hBek

theorem objectivity_finite_in_bounded_region_classical
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N) (δ : ℝ)
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hsys : 0 < setup.system_entropy)
    (L : ℝ) (hL : 0 < L)
    (hcapS : setup.system_entropy ≤ (N : ℝ) * L)
    (hHolevo : ∀ F : Finset (Fin N), F ≠ Finset.univ →
      fragmentMutualInfo setup F ≤ setup.S_fragment F)
    (hcap : ∀ F : Finset (Fin N), setup.S_fragment F ≤ (F.card : ℝ) * L)
    (hne : ∃ F : Finset (Fin N),
      fragmentMutualInfo setup F ≥ (1 - δ) * setup.system_entropy)
    (R E : ℝ)
    (hBek : (N : ℝ) * L ≤ bekensteinBound R E) :
    redundancy setup δ ≤
      2 * Real.pi * R * E / ((1 - δ) * setup.system_entropy) := by
  have hD : 0 < (1 - δ) * setup.system_entropy :=
    mul_pos (by linarith) hsys
  rw [le_div_iff₀ hD]
  have h := objectivity_geometrically_bounded_classical hN setup δ hδ0 hδ1
    hsys L hL hcapS hHolevo hcap hne R E hBek
  have hunfold : bekensteinBound R E = 2 * Real.pi * R * E := by
    unfold bekensteinBound
    ring
  linarith

theorem broadcastQubit_holevo :
    ∀ F : Finset (Fin 2), F ≠ Finset.univ →
      fragmentMutualInfo broadcastQubitSetup F ≤
        broadcastQubitSetup.S_fragment F := by
  intro F hFu
  unfold fragmentMutualInfo broadcastQubitSetup
  simp only [if_neg hFu]
  by_cases hFe : F = ∅ <;> simp [hFe]

theorem broadcastQubit_classical_bound :
    redundancy broadcastQubitSetup (1/2) *
      ((1 - 1/2) * broadcastQubitSetup.system_entropy) ≤
      (2 : ℝ) * vonNeumannEntropy mixedQubit := by
  have hS : 0 < vonNeumannEntropy mixedQubit := mixedQubit_entropy_pos
  have hcapS : broadcastQubitSetup.system_entropy ≤
      ((2 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit := by
    show vonNeumannEntropy mixedQubit ≤
      ((2 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit
    push_cast
    linarith
  have h := redundancy_le_of_capacity_classical (N := 2) (by norm_num)
    broadcastQubitSetup (1/2) (by norm_num) (by norm_num)
    hS (vonNeumannEntropy mixedQubit) hS
    hcapS
    broadcastQubit_holevo
    ?_ ?_
  · calc redundancy broadcastQubitSetup (1/2) *
        ((1 - 1/2) * broadcastQubitSetup.system_entropy)
        ≤ ((2 : ℕ) : ℝ) * vonNeumannEntropy mixedQubit := h
      _ = (2 : ℝ) * vonNeumannEntropy mixedQubit := by norm_num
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
    have : (0:ℝ) < broadcastQubitSetup.system_entropy := mixedQubit_entropy_pos
    show broadcastQubitSetup.system_entropy ≥
      (1 - 1/2) * broadcastQubitSetup.system_entropy
    linarith

noncomputable def mixedTwoQubit :
    DensityOperator (EuclideanSpace ℂ (Fin 4)) where
  op := (((4⁻¹ : ℝ) : ℂ)) • LinearMap.id
  hermitian := fun φ ψ => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_left,
      inner_smul_right, Complex.conj_ofReal]
  pos := fun ψ => by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right]
    show 0 ≤ RCLike.re ((RCLike.ofReal (K := ℂ) (4⁻¹ : ℝ)) * inner ℂ ψ ψ)
    rw [RCLike.re_ofReal_mul]
    exact mul_nonneg (by norm_num) inner_self_nonneg
  trace_one := by
    rw [map_smul, LinearMap.trace_id, smul_eq_mul]
    rw [finrank_euclideanSpace_fin]
    push_cast
    norm_num

theorem mixedTwoQubit_not_pure : ¬ mixedTwoQubit.IsPure := by
  intro h
  have htr := congrArg (LinearMap.trace ℂ (EuclideanSpace ℂ (Fin 4))) h
  simp only [mixedTwoQubit, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.id_comp, smul_smul, map_smul, LinearMap.trace_id,
    smul_eq_mul] at htr
  rw [finrank_euclideanSpace_fin] at htr
  push_cast at htr
  norm_num at htr

theorem mixedTwoQubit_entropy_pos : 0 < vonNeumannEntropy mixedTwoQubit := by
  rcases lt_or_eq_of_le (vonNeumannEntropy_nonneg mixedTwoQubit) with h | h
  · exact h
  · exact absurd ((vonNeumannEntropy_zero_iff_pure mixedTwoQubit).mp h.symm)
      mixedTwoQubit_not_pure

noncomputable def bellPairSetup : QDarwinismSetup 2 where
  H_S := EuclideanSpace ℂ (Fin 4)
  H_E := fun _ => EuclideanSpace ℂ (Fin 2)
  ρ_S := mixedTwoQubit
  system_entropy := vonNeumannEntropy mixedTwoQubit
  hsystem_entropy := rfl
  S_fragment := fun F =>
    (F.card : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2)
  S_system_fragment := fun F =>
    ((2 : ℝ) - (F.card : ℝ)) * (vonNeumannEntropy mixedTwoQubit / 2)
  S_fragment_nonneg := fun F =>
    mul_nonneg (Nat.cast_nonneg _)
      (by linarith [vonNeumannEntropy_nonneg mixedTwoQubit])
  S_system_fragment_nonneg := fun F => by
    have hle : F.card ≤ 2 := by
      simpa using Finset.card_le_univ F
    have hleR : (F.card : ℝ) ≤ 2 := by exact_mod_cast hle
    have := vonNeumannEntropy_nonneg mixedTwoQubit
    nlinarith
  subadditivity := fun F => by
    have hcH : (0:ℝ) ≤ (F.card : ℝ) * vonNeumannEntropy mixedTwoQubit :=
      mul_nonneg (Nat.cast_nonneg _) (vonNeumannEntropy_nonneg _)
    nlinarith [vonNeumannEntropy_nonneg mixedTwoQubit]

theorem bellPair_mutualInfo (F : Finset (Fin 2)) :
    fragmentMutualInfo bellPairSetup F =
      (F.card : ℝ) * vonNeumannEntropy mixedTwoQubit := by
  unfold fragmentMutualInfo bellPairSetup
  ring

noncomputable def bellPairPure : PureGlobalState bellPairSetup where
  S_global_zero := by
    show ((2 : ℝ) - ((Finset.univ : Finset (Fin 2)).card : ℝ)) * _ = 0
    simp
  fragment_complement := fun F => by
    have hle : F.card ≤ 2 := by simpa using Finset.card_le_univ F
    have hcompl : ((Fᶜ.card : ℕ) : ℝ) = 2 - (F.card : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]
      norm_num
    show (F.card : ℝ) * _ = ((2 : ℝ) - (Fᶜ.card : ℝ)) * _
    rw [hcompl]
    ring
  system_fragment_complement := fun F => by
    have hle : F.card ≤ 2 := by simpa using Finset.card_le_univ F
    have hcompl : ((Fᶜ.card : ℕ) : ℝ) = 2 - (F.card : ℝ) := by
      rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub hle]
      norm_num
    show ((2 : ℝ) - (F.card : ℝ)) * _ = (Fᶜ.card : ℝ) * _
    rw [hcompl]

theorem bellPair_minSufficientFraction :
    minSufficientFraction bellPairSetup 0 = 1 / 2 := by
  have hH : 0 < vonNeumannEntropy mixedTwoQubit := mixedTwoQubit_entropy_pos
  have hmem : fragmentMutualInfo bellPairSetup {0} ≥
      (1 - 0) * bellPairSetup.system_entropy := by
    rw [bellPair_mutualInfo]
    show (({0} : Finset (Fin 2)).card : ℝ) * vonNeumannEntropy mixedTwoQubit ≥
      (1 - 0) * vonNeumannEntropy mixedTwoQubit
    norm_num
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
      rw [bellPair_mutualInfo] at hF
      have hone : (1 : ℝ) ≤ (F.card : ℝ) := by
        by_contra hlt
        push_neg at hlt
        have hz : (F.card : ℝ) = 0 := by
          have : F.card = 0 := by
            by_contra hnz
            have : 1 ≤ F.card := Nat.one_le_iff_ne_zero.mpr hnz
            have : (1 : ℝ) ≤ (F.card : ℝ) := by exact_mod_cast this
            linarith
          exact_mod_cast this
        rw [hz] at hF
        show False
        have : (1 - 0 : ℝ) * bellPairSetup.system_entropy =
            vonNeumannEntropy mixedTwoQubit := by
          show (1 - 0 : ℝ) * vonNeumannEntropy mixedTwoQubit = _
          ring
        rw [this] at hF
        nlinarith
      show (1 : ℝ) / 2 ≤ (F.card : ℝ) / (2 : ℕ)
      push_cast
      linarith

theorem bellPair_redundancy : redundancy bellPairSetup 0 = 2 := by
  unfold redundancy
  rw [bellPair_minSufficientFraction]
  norm_num

theorem bellPair_objectivity_bound :
    redundancy bellPairSetup 0 *
      ((1 - 0) * bellPairSetup.system_entropy) ≤
      2 * (2 : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2) := by
  have hH : 0 < vonNeumannEntropy mixedTwoQubit := mixedTwoQubit_entropy_pos
  refine redundancy_le_of_capacity (by norm_num) bellPairSetup 0
    (by norm_num) hH (vonNeumannEntropy mixedTwoQubit / 2) (by positivity)
    ?_ ?_ ?_
  ·
    intro F
    show vonNeumannEntropy mixedTwoQubit -
        (F.card : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2) ≤
        ((2 : ℝ) - (F.card : ℝ)) * (vonNeumannEntropy mixedTwoQubit / 2)
    exact le_of_eq (by ring)
  ·
    intro F
    show (F.card : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2) ≤
        (F.card : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2)
    exact le_rfl
  ·
    refine ⟨{0}, ?_⟩
    rw [bellPair_mutualInfo]
    show (({0} : Finset (Fin 2)).card : ℝ) * vonNeumannEntropy mixedTwoQubit ≥
      (1 - 0) * bellPairSetup.system_entropy
    show (({0} : Finset (Fin 2)).card : ℝ) * vonNeumannEntropy mixedTwoQubit ≥
      (1 - 0) * vonNeumannEntropy mixedTwoQubit
    norm_num

theorem bellPair_saturates_capacity :
    redundancy bellPairSetup 0 *
      ((1 - 0) * bellPairSetup.system_entropy) =
      2 * (2 : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2) := by
  rw [bellPair_redundancy]
  show (2 : ℝ) * ((1 - 0) * vonNeumannEntropy mixedTwoQubit) = _
  ring

theorem capacity_constant_lt_two_fails (c : ℝ) (hc : c < 2) :
    ¬ (redundancy bellPairSetup 0 *
        ((1 - 0) * bellPairSetup.system_entropy) ≤
        c * (2 : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2)) := by
  have hH : 0 < vonNeumannEntropy mixedTwoQubit := mixedTwoQubit_entropy_pos
  rw [bellPair_saturates_capacity]
  intro h
  nlinarith

theorem bellPair_not_classical :
    ¬ (∀ F : Finset (Fin 2), F ≠ Finset.univ →
        fragmentMutualInfo bellPairSetup F ≤ bellPairSetup.S_fragment F) := by
  intro h
  have hH : 0 < vonNeumannEntropy mixedTwoQubit := mixedTwoQubit_entropy_pos
  have h0 := h {0} (by decide)
  rw [bellPair_mutualInfo] at h0
  have hS0 : bellPairSetup.S_fragment {0} =
      (({0} : Finset (Fin 2)).card : ℝ) *
        (vonNeumannEntropy mixedTwoQubit / 2) := rfl
  rw [hS0] at h0
  have hcard : ((({0} : Finset (Fin 2)).card : ℕ) : ℝ) = 1 := by norm_num
  rw [hcard] at h0
  nlinarith

example : redundancy bellPairSetup 0 *
    ((1 - 0) * bellPairSetup.system_entropy) ≤
    2 * (2 : ℝ) * (vonNeumannEntropy mixedTwoQubit / 2) :=
  le_of_eq bellPair_saturates_capacity

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.redundancy_le_of_capacity_classical
assert_no_sorry QuantumDarwinism.objectivity_geometrically_bounded_classical
assert_no_sorry QuantumDarwinism.objectivity_finite_in_bounded_region_classical
assert_no_sorry QuantumDarwinism.broadcastQubit_holevo
assert_no_sorry QuantumDarwinism.broadcastQubit_classical_bound
assert_no_sorry QuantumDarwinism.mixedTwoQubit_not_pure
assert_no_sorry QuantumDarwinism.mixedTwoQubit_entropy_pos
assert_no_sorry QuantumDarwinism.bellPair_mutualInfo
assert_no_sorry QuantumDarwinism.bellPair_minSufficientFraction
assert_no_sorry QuantumDarwinism.bellPair_redundancy
assert_no_sorry QuantumDarwinism.bellPair_objectivity_bound
assert_no_sorry QuantumDarwinism.bellPair_saturates_capacity
assert_no_sorry QuantumDarwinism.capacity_constant_lt_two_fails
assert_no_sorry QuantumDarwinism.bellPair_not_classical
end PhysProof

namespace PhysProof.QuantumDarwinism
assert_pure_kernel redundancy_le_of_capacity_classical
assert_pure_kernel objectivity_geometrically_bounded_classical
assert_pure_kernel objectivity_finite_in_bounded_region_classical
assert_pure_kernel broadcastQubit_classical_bound
assert_pure_kernel bellPair_saturates_capacity
assert_pure_kernel capacity_constant_lt_two_fails
assert_pure_kernel bellPair_not_classical
end PhysProof.QuantumDarwinism
