import PhysProof.Foundations.QuantumDarwinism.DensityOperator
import PhysProof.Foundations.QuantumDarwinism.Einselection
import Mathlib.Util.AssertNoSorry
import PhysProof.Linter

/-! QD Redundancy — The quantitative backbone of quantum Darwinism — why we perceive a single objective classical world despite quantum superpositions. -/

set_option linter.style.longLine false

namespace PhysProof

namespace QuantumDarwinism

@[nolint checkUnivs]
structure QDarwinismSetup (N : ℕ) where
  H_S : Type*
  (H_E : Fin N → Type*)
  [instS : NormedAddCommGroup H_S]
  [innerS : InnerProductSpace ℂ H_S]
  [finDimS : FiniteDimensional ℂ H_S]
  [instE : ∀ k, NormedAddCommGroup (H_E k)]
  [innerE : ∀ k, InnerProductSpace ℂ (H_E k)]
  [finDimE : ∀ k, FiniteDimensional ℂ (H_E k)]
  ρ_S : @DensityOperator H_S instS innerS finDimS
  system_entropy : ℝ
  hsystem_entropy : system_entropy =
    @vonNeumannEntropy H_S instS innerS finDimS ρ_S
  S_fragment : Finset (Fin N) → ℝ
  S_system_fragment : Finset (Fin N) → ℝ
  S_fragment_nonneg : ∀ F, 0 ≤ S_fragment F
  S_system_fragment_nonneg : ∀ F, 0 ≤ S_system_fragment F
  subadditivity : ∀ F,
    S_system_fragment F ≤ system_entropy + S_fragment F

attribute [instance] QDarwinismSetup.instS QDarwinismSetup.innerS
  QDarwinismSetup.finDimS QDarwinismSetup.instE QDarwinismSetup.innerE
  QDarwinismSetup.finDimE

def fragmentMutualInfo {N : ℕ}
    (setup : QDarwinismSetup N) (F : Finset (Fin N)) : ℝ :=
  setup.system_entropy + setup.S_fragment F - setup.S_system_fragment F

theorem fragmentMutualInfo_nonneg {N : ℕ}
    (setup : QDarwinismSetup N) (F : Finset (Fin N)) :
    0 ≤ fragmentMutualInfo setup F := by
  unfold fragmentMutualInfo
  linarith [setup.subadditivity F]

noncomputable def minSufficientFraction {N : ℕ}
    (setup : QDarwinismSetup N) (δ : ℝ) : ℝ :=
  sInf { (F.card : ℝ) / N |
    (F : Finset (Fin N)) (_ : fragmentMutualInfo setup F ≥
      (1 - δ) * setup.system_entropy) }

noncomputable def redundancy {N : ℕ}
    (setup : QDarwinismSetup N) (δ : ℝ) : ℝ :=
  1 / minSufficientFraction setup δ

def HasQuantumDarwinism {N : ℕ}
    (setup : QDarwinismSetup N) (δ : ℝ) (R₀ : ℝ) : Prop :=
  redundancy setup δ ≥ R₀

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

theorem redundancy_scales_linearly
    {N : ℕ} (hN : 0 < N)
    (setup : QDarwinismSetup N)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ < 1)
    (η : ℝ) (hη_pos : 0 < η)
    (hη : ∀ (F : Finset (Fin N)),
      fragmentMutualInfo setup F ≥ F.card * η)
    (hNη : (N : ℝ) * η ≥ setup.system_entropy)
    (hsys : 0 < setup.system_entropy)
    (hI_empty : fragmentMutualInfo setup ∅ = 0) :
    redundancy setup δ ≥
      (N : ℝ) * η / ((1 - δ) * setup.system_entropy + η) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  obtain ⟨x, hx_def⟩ : ∃ x : ℝ, x = (1 - δ) * setup.system_entropy / η :=
    ⟨_, rfl⟩
  have hx_pos : 0 < x := by
    rw [hx_def]
    exact div_pos (mul_pos (by linarith) hsys) hη_pos
  have hxη : x * η = (1 - δ) * setup.system_entropy := by
    rw [hx_def]
    exact div_mul_cancel₀ _ (ne_of_gt hη_pos)
  have hk_posR : (0 : ℝ) < (⌈x⌉₊ : ℝ) :=
    Nat.cast_pos.mpr (Nat.ceil_pos.mpr hx_pos)
  have hx_le_N : x ≤ (N : ℝ) := by
    rw [hx_def, div_le_iff₀ hη_pos]
    calc (1 - δ) * setup.system_entropy
        ≤ 1 * setup.system_entropy := by
          apply mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hsys)
      _ = setup.system_entropy := one_mul _
      _ ≤ (N : ℝ) * η := hNη
  have hk_le_N : ⌈x⌉₊ ≤ N := Nat.ceil_le.mpr hx_le_N
  obtain ⟨F, -, hFcard⟩ := Finset.exists_subset_card_eq
    (show ⌈x⌉₊ ≤ (Finset.univ : Finset (Fin N)).card by
      simpa [Finset.card_univ, Fintype.card_fin] using hk_le_N)
  have hF_threshold : fragmentMutualInfo setup F ≥
      (1 - δ) * setup.system_entropy := by
    have h1 := hη F
    rw [hFcard] at h1
    have hxk : x * η ≤ (⌈x⌉₊ : ℝ) * η :=
      mul_le_mul_of_nonneg_right (Nat.le_ceil x) (le_of_lt hη_pos)
    linarith
  have huniv_threshold : fragmentMutualInfo setup Finset.univ ≥
      (1 - δ) * setup.system_entropy := by
    have h1 := hη Finset.univ
    simp [Finset.card_univ, Fintype.card_fin] at h1
    calc (1 - δ) * setup.system_entropy
        ≤ 1 * setup.system_entropy := by
          apply mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hsys)
      _ = setup.system_entropy := one_mul _
      _ ≤ (N : ℝ) * η := hNη
      _ ≤ fragmentMutualInfo setup Finset.univ := h1
  have hmsf_le : minSufficientFraction setup δ ≤ (⌈x⌉₊ : ℝ) / N := by
    unfold minSufficientFraction
    apply csInf_le
    ·
      use 0; intro y ⟨G, _, hyeq⟩; rw [← hyeq]
      exact div_nonneg (by positivity) (le_of_lt hN_pos)
    ·
      exact ⟨F, hF_threshold, by rw [hFcard]⟩
  have hmsf_pos : 0 < minSufficientFraction setup δ :=
    minSufficientFraction_pos hN setup δ (by linarith) hsys hI_empty ⟨_, huniv_threshold⟩
  have hred_k : (N : ℝ) / (⌈x⌉₊ : ℝ) ≤ redundancy setup δ := by
    unfold redundancy
    have h := one_div_le_one_div_of_le hmsf_pos hmsf_le
    rwa [one_div_div] at h
  have hD_pos : 0 < (1 - δ) * setup.system_entropy + η :=
    add_pos (mul_pos (by linarith) hsys) hη_pos
  have hbound : (N : ℝ) * η / ((1 - δ) * setup.system_entropy + η)
      ≤ (N : ℝ) / (⌈x⌉₊ : ℝ) := by
    rw [div_le_div_iff₀ hD_pos hk_posR]
    have hceil : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (le_of_lt hx_pos)
    have hkη_le : (⌈x⌉₊ : ℝ) * η ≤ (1 - δ) * setup.system_entropy + η := by
      calc (⌈x⌉₊ : ℝ) * η
          ≤ (x + 1) * η :=
            mul_le_mul_of_nonneg_right (le_of_lt hceil) (le_of_lt hη_pos)
        _ = x * η + η := by ring
        _ = (1 - δ) * setup.system_entropy + η := by rw [hxη]
    calc (N : ℝ) * η * (⌈x⌉₊ : ℝ)
        = (N : ℝ) * ((⌈x⌉₊ : ℝ) * η) := by ring
      _ ≤ (N : ℝ) * ((1 - δ) * setup.system_entropy + η) :=
          mul_le_mul_of_nonneg_left hkη_le (le_of_lt hN_pos)
  exact le_trans hbound hred_k

theorem generic_quantum_darwinism
    {N : ℕ} (hN : 2 ≤ N)
    (setup : QDarwinismSetup N)
    (_hdim : ∀ k, (Module.finrank ℂ (setup.H_E k)) ≥
      (Module.finrank ℂ setup.H_S) ^ 2)
    (hsys : 0 < setup.system_entropy)
    (hI_empty : fragmentMutualInfo setup ∅ = 0)
    (hplateau : ∀ (F : Finset (Fin N)), F.Nonempty →
      fragmentMutualInfo setup F ≥ (1/2) * setup.system_entropy) :
    ∃ (R₀ : ℝ), R₀ ≥ 2 ∧
      HasQuantumDarwinism setup (1/2) R₀ := by
  have hN_pos : 0 < N := by omega
  have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos_R
  have hNR_ge_two : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  refine ⟨(N : ℝ), hNR_ge_two, ?_⟩
  show redundancy setup (1/2) ≥ (N : ℝ)
  let i₀ : Fin N := ⟨0, hN_pos⟩
  let F₀ : Finset (Fin N) := {i₀}
  have hF₀_nonempty : F₀.Nonempty := Finset.singleton_nonempty _
  have hF₀_card : F₀.card = 1 := Finset.card_singleton _
  have hF₀_thresh : fragmentMutualInfo setup F₀ ≥ (1 - 1/2) * setup.system_entropy := by
    have h := hplateau F₀ hF₀_nonempty
    have : (1 - 1/2 : ℝ) * setup.system_entropy = (1/2 : ℝ) * setup.system_entropy := by
      ring
    linarith
  have hmsf_le : minSufficientFraction setup (1/2) ≤ (1 : ℝ) / N := by
    unfold minSufficientFraction
    apply csInf_le
    ·
      refine ⟨0, ?_⟩
      rintro x ⟨F, _, hxeq⟩
      rw [← hxeq]
      exact div_nonneg (Nat.cast_nonneg _) hN_pos_R.le
    ·
      refine ⟨F₀, hF₀_thresh, ?_⟩
      rw [hF₀_card, Nat.cast_one]
  have hmsf_pos : 0 < minSufficientFraction setup (1/2) :=
    minSufficientFraction_pos hN_pos setup (1/2) (by norm_num) hsys hI_empty ⟨F₀, hF₀_thresh⟩
  show redundancy setup (1/2) ≥ (N : ℝ)
  unfold redundancy
  rw [ge_iff_le, le_div_iff₀ hmsf_pos]
  calc (N : ℝ) * minSufficientFraction setup (1/2)
      ≤ (N : ℝ) * ((1 : ℝ) / N) := by
          exact mul_le_mul_of_nonneg_left hmsf_le hN_pos_R.le
    _ = 1 := by field_simp

structure PureGlobalState {N : ℕ} (setup : QDarwinismSetup N) where
  S_global_zero : setup.S_system_fragment Finset.univ = 0
  fragment_complement : ∀ (F : Finset (Fin N)),
    setup.S_fragment F = setup.S_system_fragment Fᶜ
  system_fragment_complement : ∀ (F : Finset (Fin N)),
    setup.S_system_fragment F = setup.S_fragment Fᶜ

theorem complementary_redundancy
    {N : ℕ} (setup : QDarwinismSetup N)
    (F : Finset (Fin N))
    (hpure : PureGlobalState setup)
    : fragmentMutualInfo setup F + fragmentMutualInfo setup Fᶜ =
        2 * setup.system_entropy := by
  unfold fragmentMutualInfo
  rw [hpure.fragment_complement F, hpure.system_fragment_complement F]
  ring

end QuantumDarwinism

end PhysProof

namespace PhysProof
assert_no_sorry QuantumDarwinism.complementary_redundancy
assert_no_sorry QuantumDarwinism.redundancy_scales_linearly
assert_no_sorry QuantumDarwinism.generic_quantum_darwinism
end PhysProof
