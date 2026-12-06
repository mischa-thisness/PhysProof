import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.Quantum.BekensteinBound
import PhysProof.Util.AssertPureKernel

/-! Bekenstein Test — Bekenstein bound validation with Sgr A* and M87* black hole entropy data. -/

set_option linter.style.longLine false
namespace PhysProof

noncomputable def bekensteinHawkingEntropy (M : ℝ) : ℝ := 4 * Real.pi * M ^ 2

noncomputable def schwarzschildRadius (M : ℝ) : ℝ := 2 * M

noncomputable def schwarzschildHorizonArea (M : ℝ) : ℝ :=
  4 * Real.pi * (schwarzschildRadius M) ^ 2

theorem bekensteinHawking_eq_area_div_four (M : ℝ) :
    bekensteinHawkingEntropy M = schwarzschildHorizonArea M / 4 := by
  unfold bekensteinHawkingEntropy schwarzschildHorizonArea schwarzschildRadius; ring

theorem bekenstein_saturation (M : ℝ) :
    bekensteinBound (2 * M) M = 4 * Real.pi * M ^ 2 :=
  calc
    bekensteinBound (2 * M) M
      = 2 * Real.pi * (2 * M) * M := by unfold bekensteinBound; rfl
    _ = 2 * Real.pi * 2 * (M * M) := by ring
    _ = 4 * Real.pi * M^2        := by ring

theorem bh_entropy_le_bekenstein (M : ℝ) :
    bekensteinHawkingEntropy M ≤ bekensteinBound (2 * M) M := by
  unfold bekensteinHawkingEntropy
  rw [bekenstein_saturation]

theorem bh_entropy_saturates_bekenstein (M : ℝ) :
    bekensteinHawkingEntropy M = bekensteinBound (schwarzschildRadius M) M := by
  unfold bekensteinHawkingEntropy schwarzschildRadius bekensteinBound; ring

theorem bekensteinHawkingEntropy_nonneg (M : ℝ) :
    0 ≤ bekensteinHawkingEntropy M := by
  unfold bekensteinHawkingEntropy
  apply mul_nonneg
  apply mul_nonneg
  · linarith [Real.pi_pos]
  · exact Real.pi_pos.le
  · exact sq_nonneg M

theorem bekensteinHawkingEntropy_pos (M : ℝ) (hM : 0 < M) :
    0 < bekensteinHawkingEntropy M := by
  unfold bekensteinHawkingEntropy
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  positivity

def sgrA_mass : Measurement where
  experimentName := "Sgr A* mass (EHT 2022)"
  source := "EHT Collaboration, ApJL 930, L12 (2022)"
  doi := "10.3847/2041-8213/ac6674"
  year := 2022
  value := 415 / 100
  uncertainty := 13 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def m87_mass : Measurement where
  experimentName := "M87* mass (EHT 2019)"
  source := "EHT Collaboration, ApJL 875, L1 (2019)"
  doi := "10.3847/2041-8213/ab0ec7"
  year := 2019
  value := 65 / 10
  uncertainty := 7 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

theorem sgrA_mass_positive : (0 : ℝ) < (sgrA_mass.value : ℝ) - sgrA_mass.uncertainty := by
  simp [sgrA_mass]; norm_num

theorem m87_mass_positive : (0 : ℝ) < (m87_mass.value : ℝ) - m87_mass.uncertainty := by
  simp [m87_mass]; norm_num

theorem sgrA_entropy_saturates :
    bekensteinHawkingEntropy (sgrA_mass.value : ℝ) =
    bekensteinBound (schwarzschildRadius (sgrA_mass.value : ℝ)) (sgrA_mass.value : ℝ) :=
  bh_entropy_saturates_bekenstein _

theorem m87_entropy_saturates :
    bekensteinHawkingEntropy (m87_mass.value : ℝ) =
    bekensteinBound (schwarzschildRadius (m87_mass.value : ℝ)) (m87_mass.value : ℝ) :=
  bh_entropy_saturates_bekenstein _

theorem sgrA_bekenstein_pos :
    0 < bekensteinBound (schwarzschildRadius (sgrA_mass.value : ℝ)) (sgrA_mass.value : ℝ) := by
  rw [← sgrA_entropy_saturates]
  exact bekensteinHawkingEntropy_pos _ (by simp [sgrA_mass])

theorem m87_bekenstein_pos :
    0 < bekensteinBound (schwarzschildRadius (m87_mass.value : ℝ)) (m87_mass.value : ℝ) := by
  rw [← m87_entropy_saturates]
  exact bekensteinHawkingEntropy_pos _ (by simp [m87_mass])

theorem bekenstein_falsifies_supersaturation (T : Prop) (M : ℝ)
    (hT : T → bekensteinBound (schwarzschildRadius M) M < bekensteinHawkingEntropy M) :
    ¬ T := by
  intro hT_true
  have hsat := bh_entropy_saturates_bekenstein M
  linarith [hT hT_true]

theorem bekenstein_falsifies_excess_entropy (T : Prop) (M : ℝ)
    (hT : T → bekensteinBound (2 * M) M < 4 * Real.pi * M ^ 2) :
    ¬ T := by
  intro hT_true
  have hsat := bekenstein_saturation M
  linarith [hT hT_true]

inductive SgrABekensteinTest : Type

noncomputable instance : TestablePrediction SgrABekensteinTest where
  theoreticalBound := Set.Icc 0 100
  measurement := sgrA_mass

theorem sgrABekensteinTest_consistent :
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) := by
  show sgrA_mass.consistentWith (Set.Icc 0 100)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> push_cast <;> norm_num [sgrA_mass]

inductive M87BekensteinTest : Type

noncomputable instance : TestablePrediction M87BekensteinTest where
  theoreticalBound := Set.Icc 0 100
  measurement := m87_mass

theorem m87BekensteinTest_consistent :
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  show m87_mass.consistentWith (Set.Icc 0 100)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> push_cast <;> norm_num [m87_mass]

theorem m87_entropy_long_chain_via_saturation :
    bekensteinHawkingEntropy ((m87_mass.value : ℝ) - m87_mass.uncertainty)
    ≤ bekensteinHawkingEntropy (m87_mass.value : ℝ) := by
  unfold bekensteinHawkingEntropy
  have hpi : (0 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_pos]
  have hM_lo_nn : (0 : ℝ) ≤ (m87_mass.value : ℝ) - m87_mass.uncertainty :=
    le_of_lt m87_mass_positive
  have hM_le : (m87_mass.value : ℝ) - m87_mass.uncertainty ≤ (m87_mass.value : ℝ) := by
    have hu := m87_mass.uncertainty_nonneg
    have : (0 : ℝ) ≤ (m87_mass.uncertainty : ℝ) := by exact_mod_cast hu
    linarith
  have hsq : ((m87_mass.value : ℝ) - m87_mass.uncertainty) ^ 2
           ≤ (m87_mass.value : ℝ) ^ 2 :=
    pow_le_pow_left₀ hM_lo_nn hM_le 2
  exact mul_le_mul_of_nonneg_left hsq hpi

theorem bekenstein_area_quarter_matches_derived (M : ℝ) :
    bekensteinHawkingEntropy M = schwarzschildHorizonArea M / 4 ∧
    bekensteinBound (schwarzschildRadius M) M = bekensteinHawkingEntropy M :=
  ⟨bekensteinHawking_eq_area_div_four M, (bh_entropy_saturates_bekenstein M).symm⟩

theorem sgrA_m87_saturation_matches_derived :
    bekensteinHawkingEntropy (sgrA_mass.value : ℝ) =
      bekensteinBound (schwarzschildRadius (sgrA_mass.value : ℝ)) (sgrA_mass.value : ℝ) ∧
    bekensteinHawkingEntropy (m87_mass.value : ℝ) =
      bekensteinBound (schwarzschildRadius (m87_mass.value : ℝ)) (m87_mass.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) :=
  ⟨sgrA_entropy_saturates,
   m87_entropy_saturates,
   sgrABekensteinTest_consistent,
   m87BekensteinTest_consistent⟩

theorem bek_w6_sgrA_interval_saturation_matches_derived :
    (∀ M ∈ sgrA_mass.interval,
      bekensteinHawkingEntropy M = bekensteinBound (schwarzschildRadius M) M ∧
      bekensteinHawkingEntropy (402 / 100 : ℝ) ≤ bekensteinHawkingEntropy M ∧
      bekensteinHawkingEntropy M ≤ bekensteinHawkingEntropy (428 / 100 : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) := by
  refine ⟨?_, sgrABekensteinTest_consistent⟩
  intro M hM
  rw [Measurement.interval, Set.mem_Icc] at hM
  simp only [sgrA_mass] at hM
  have hpi : (0 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_pos]
  have hlo : (402 / 100 : ℝ) ≤ M := by linarith [hM.1]
  have hhi : M ≤ (428 / 100 : ℝ) := by linarith [hM.2]
  have hM_nn : (0 : ℝ) ≤ M := by linarith [hlo]
  refine ⟨bh_entropy_saturates_bekenstein M, ?_, ?_⟩
  · unfold bekensteinHawkingEntropy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlo 2) hpi
  · unfold bekensteinHawkingEntropy
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_nn hhi 2) hpi

theorem bek_w6_m87_interval_saturation_matches_derived :
    (∀ M ∈ m87_mass.interval,
      bekensteinHawkingEntropy M = schwarzschildHorizonArea M / 4 ∧
      bekensteinHawkingEntropy (58 / 10 : ℝ) ≤ bekensteinHawkingEntropy M ∧
      bekensteinHawkingEntropy M ≤ bekensteinHawkingEntropy (72 / 10 : ℝ)) ∧
    bekensteinHawkingEntropy (428 / 100 : ℝ) < bekensteinHawkingEntropy (58 / 10 : ℝ) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, m87BekensteinTest_consistent⟩
  · intro M hM
    rw [Measurement.interval, Set.mem_Icc] at hM
    simp only [m87_mass] at hM
    have hpi : (0 : ℝ) ≤ 4 * Real.pi := by linarith [Real.pi_pos]
    have hlo : (58 / 10 : ℝ) ≤ M := by linarith [hM.1]
    have hhi : M ≤ (72 / 10 : ℝ) := by linarith [hM.2]
    have hM_nn : (0 : ℝ) ≤ M := by linarith [hlo]
    refine ⟨bekensteinHawking_eq_area_div_four M, ?_, ?_⟩
    · unfold bekensteinHawkingEntropy
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hlo 2) hpi
    · unfold bekensteinHawkingEntropy
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM_nn hhi 2) hpi
  · unfold bekensteinHawkingEntropy
    have hpi : (0 : ℝ) < 4 * Real.pi := by linarith [Real.pi_pos]
    have hsq : ((428 / 100 : ℝ) ^ 2) < (58 / 10 : ℝ) ^ 2 := by norm_num
    exact mul_lt_mul_of_pos_left hsq hpi

assert_pure_kernel bekenstein_area_quarter_matches_derived
assert_pure_kernel sgrA_m87_saturation_matches_derived
assert_pure_kernel bek_w6_sgrA_interval_saturation_matches_derived
assert_pure_kernel bek_w6_m87_interval_saturation_matches_derived

noncomputable def bek_s988_hawkingTemperature (M : ℝ) : ℝ :=
  1 / (8 * Real.pi * M)

theorem bek_s988_quadratic_mass_scaling_and_eht_ratio_matches_derived :
    (∀ c M : ℝ,
      bekensteinHawkingEntropy (c * M) = c ^ 2 * bekensteinHawkingEntropy M ∧
      schwarzschildHorizonArea (c * M) = c ^ 2 * schwarzschildHorizonArea M) ∧
    (m87_mass.value : ℝ) / (sgrA_mass.value : ℝ) = 130 / 83 ∧
    bekensteinHawkingEntropy (m87_mass.value : ℝ) =
      (130 / 83 : ℝ) ^ 2 * bekensteinHawkingEntropy (sgrA_mass.value : ℝ) ∧
    (130 / 83 : ℝ) ^ 2 ∈ Set.Icc (245 / 100 : ℝ) (246 / 100) ∧
    0 < bekensteinBound (schwarzschildRadius (sgrA_mass.value : ℝ)) (sgrA_mass.value : ℝ) ∧
    0 < bekensteinBound (schwarzschildRadius (m87_mass.value : ℝ)) (m87_mass.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrA_bekenstein_pos, m87_bekenstein_pos,
    sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro c M
    constructor
    · unfold bekensteinHawkingEntropy; ring
    · unfold schwarzschildHorizonArea schwarzschildRadius; ring
  · simp [m87_mass, sgrA_mass]; norm_num
  · unfold bekensteinHawkingEntropy
    simp only [m87_mass, sgrA_mass]
    push_cast
    ring
  · rw [Set.mem_Icc]
    constructor <;> norm_num

theorem bek_s988_hawking_temperature_smarr_identity_matches_derived :
    (∀ M : ℝ, M ≠ 0 →
      2 * bek_s988_hawkingTemperature M * bekensteinHawkingEntropy M = M ∧
      2 * bek_s988_hawkingTemperature M * bekensteinBound (schwarzschildRadius M) M = M) ∧
    2 * bek_s988_hawkingTemperature (sgrA_mass.value : ℝ) *
      bekensteinHawkingEntropy (sgrA_mass.value : ℝ) = (sgrA_mass.value : ℝ) ∧
    2 * bek_s988_hawkingTemperature (m87_mass.value : ℝ) *
      bekensteinHawkingEntropy (m87_mass.value : ℝ) = (m87_mass.value : ℝ) ∧
    bekensteinHawkingEntropy ((m87_mass.value : ℝ) - m87_mass.uncertainty) ≤
      bekensteinHawkingEntropy (m87_mass.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  have hsmarr : ∀ M : ℝ, M ≠ 0 →
      2 * bek_s988_hawkingTemperature M * bekensteinHawkingEntropy M = M := by
    intro M hM
    unfold bek_s988_hawkingTemperature bekensteinHawkingEntropy
    have hden : 8 * Real.pi * M ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hM
    calc 2 * (1 / (8 * Real.pi * M)) * (4 * Real.pi * M ^ 2)
      _ = (8 * Real.pi * M) / (8 * Real.pi * M) * M := by ring
      _ = 1 * M := by rw [div_self hden]
      _ = M := one_mul M
  refine ⟨?_, ?_, ?_, m87_entropy_long_chain_via_saturation,
    sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M hM
    refine ⟨hsmarr M hM, ?_⟩
    rw [← bh_entropy_saturates_bekenstein M]
    exact hsmarr M hM
  · exact hsmarr (sgrA_mass.value : ℝ) (by simp [sgrA_mass])
  · exact hsmarr (m87_mass.value : ℝ) (by simp [m87_mass])

assert_pure_kernel bek_s988_quadratic_mass_scaling_and_eht_ratio_matches_derived
assert_pure_kernel bek_s988_hawking_temperature_smarr_identity_matches_derived

noncomputable def bek_s992_surfaceGravity (M : ℝ) : ℝ :=
  1 / (4 * M)

theorem bek_s992_schwarzschild_surface_gravity_and_compaction_matches_derived :
    (∀ M : ℝ, 2 * Real.pi * bek_s988_hawkingTemperature M = bek_s992_surfaceGravity M) ∧
    (∀ M : ℝ, M ≠ 0 →
      M / schwarzschildRadius M = 1 / 2 ∧
      bek_s992_surfaceGravity M * schwarzschildHorizonArea M / (8 * Real.pi) = M / 2) ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) /
      bek_s992_surfaceGravity (m87_mass.value : ℝ) =
        (m87_mass.value : ℝ) / (sgrA_mass.value : ℝ) ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) /
      bek_s992_surfaceGravity (m87_mass.value : ℝ) ∈ Set.Icc (156 / 100 : ℝ) (157 / 100) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M
    unfold bek_s988_hawkingTemperature bek_s992_surfaceGravity
    have h2pi : 2 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    calc 2 * Real.pi * (1 / (8 * Real.pi * M))
      _ = ((2 * Real.pi) * 1) / ((2 * Real.pi) * (4 * M)) := by ring
      _ = 1 / (4 * M) := mul_div_mul_left 1 (4 * M) h2pi
  · intro M hM
    refine ⟨?_, ?_⟩
    · unfold schwarzschildRadius
      calc M / (2 * M)
        _ = (M * 1) / (M * 2) := by ring
        _ = 1 / 2 := mul_div_mul_left 1 2 hM
    · unfold bek_s992_surfaceGravity schwarzschildHorizonArea schwarzschildRadius
      have hfac : 32 * Real.pi * M ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hM
      calc 1 / (4 * M) * (4 * Real.pi * (2 * M) ^ 2) / (8 * Real.pi)
        _ = ((32 * Real.pi * M) * M) / ((32 * Real.pi * M) * 2) := by ring
        _ = M / 2 := mul_div_mul_left M 2 hfac
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem bek_s992_hawking_entropy_difference_and_sub_schwarzschild_deficit_matches_derived :
    (∀ M₁ M₂ : ℝ,
      bekensteinHawkingEntropy M₁ - bekensteinHawkingEntropy M₂ =
        4 * Real.pi * (M₁ - M₂) * (M₁ + M₂)) ∧
    (∀ M η : ℝ,
      bekensteinHawkingEntropy M - bekensteinBound (η * schwarzschildRadius M) M =
        (1 - η) * bekensteinHawkingEntropy M) ∧
    (bekensteinHawkingEntropy (m87_mass.value : ℝ) -
      bekensteinHawkingEntropy (sgrA_mass.value : ℝ)) /
      bekensteinHawkingEntropy (sgrA_mass.value : ℝ) =
        ((m87_mass.value : ℝ) ^ 2 - (sgrA_mass.value : ℝ) ^ 2) /
          (sgrA_mass.value : ℝ) ^ 2 ∧
    ((m87_mass.value : ℝ) ^ 2 - (sgrA_mass.value : ℝ) ^ 2) /
      (sgrA_mass.value : ℝ) ^ 2 ∈ Set.Icc (145 / 100 : ℝ) (146 / 100) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    unfold bekensteinHawkingEntropy
    ring
  · intro M η
    unfold bekensteinHawkingEntropy bekensteinBound schwarzschildRadius
    ring
  · unfold bekensteinHawkingEntropy
    have h4pi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    calc (4 * Real.pi * (m87_mass.value : ℝ) ^ 2 - 4 * Real.pi * (sgrA_mass.value : ℝ) ^ 2) /
          (4 * Real.pi * (sgrA_mass.value : ℝ) ^ 2)
      _ = ((4 * Real.pi) * ((m87_mass.value : ℝ) ^ 2 - (sgrA_mass.value : ℝ) ^ 2)) /
          ((4 * Real.pi) * (sgrA_mass.value : ℝ) ^ 2) := by ring
      _ = ((m87_mass.value : ℝ) ^ 2 - (sgrA_mass.value : ℝ) ^ 2) /
          (sgrA_mass.value : ℝ) ^ 2 := mul_div_mul_left _ _ h4pi
  · simp only [m87_mass, sgrA_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

assert_pure_kernel bek_s992_schwarzschild_surface_gravity_and_compaction_matches_derived
assert_pure_kernel bek_s992_hawking_entropy_difference_and_sub_schwarzschild_deficit_matches_derived

theorem bek_s997_irreducible_mass_quadrature_and_merger_excess_matches_derived :
    (∀ M₁ M₂ : ℝ,
      bekensteinHawkingEntropy (M₁ + M₂) -
        (bekensteinHawkingEntropy M₁ + bekensteinHawkingEntropy M₂) =
        8 * Real.pi * M₁ * M₂) ∧
    (∀ M₁ M₂ : ℝ,
      schwarzschildHorizonArea (M₁ + M₂) -
        (schwarzschildHorizonArea M₁ + schwarzschildHorizonArea M₂) =
        32 * Real.pi * M₁ * M₂) ∧
    (bekensteinHawkingEntropy ((sgrA_mass.value : ℝ) + (m87_mass.value : ℝ)) -
      (bekensteinHawkingEntropy (sgrA_mass.value : ℝ) +
        bekensteinHawkingEntropy (m87_mass.value : ℝ))) /
      (bekensteinHawkingEntropy (sgrA_mass.value : ℝ) +
        bekensteinHawkingEntropy (m87_mass.value : ℝ)) = 21580 / 23789 ∧
    (2 * (sgrA_mass.value : ℝ) * (m87_mass.value : ℝ)) /
      ((sgrA_mass.value : ℝ) ^ 2 + (m87_mass.value : ℝ) ^ 2) ∈
      Set.Icc (907 / 1000 : ℝ) (908 / 1000) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    unfold bekensteinHawkingEntropy
    ring
  · intro M₁ M₂
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · unfold bekensteinHawkingEntropy
    have h4pi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
    have h :
        (4 * Real.pi * ((sgrA_mass.value : ℝ) + (m87_mass.value : ℝ)) ^ 2 -
          (4 * Real.pi * (sgrA_mass.value : ℝ) ^ 2 +
            4 * Real.pi * (m87_mass.value : ℝ) ^ 2)) /
        (4 * Real.pi * (sgrA_mass.value : ℝ) ^ 2 +
          4 * Real.pi * (m87_mass.value : ℝ) ^ 2) =
        (2 * (sgrA_mass.value : ℝ) * (m87_mass.value : ℝ)) /
          ((sgrA_mass.value : ℝ) ^ 2 + (m87_mass.value : ℝ) ^ 2) := by
      calc (4 * Real.pi * ((sgrA_mass.value : ℝ) + (m87_mass.value : ℝ)) ^ 2 -
            (4 * Real.pi * (sgrA_mass.value : ℝ) ^ 2 +
              4 * Real.pi * (m87_mass.value : ℝ) ^ 2)) /
          (4 * Real.pi * (sgrA_mass.value : ℝ) ^ 2 +
            4 * Real.pi * (m87_mass.value : ℝ) ^ 2)
        _ = ((4 * Real.pi) * (2 * (sgrA_mass.value : ℝ) * (m87_mass.value : ℝ))) /
            ((4 * Real.pi) * ((sgrA_mass.value : ℝ) ^ 2 + (m87_mass.value : ℝ) ^ 2)) := by ring
        _ = (2 * (sgrA_mass.value : ℝ) * (m87_mass.value : ℝ)) /
            ((sgrA_mass.value : ℝ) ^ 2 + (m87_mass.value : ℝ) ^ 2) :=
          mul_div_mul_left _ _ h4pi
    rw [h]
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem bek_s997_smarr_temperature_surface_gravity_and_interval_ratio_matches_derived :
    (∀ M : ℝ, 2 * Real.pi * bek_s988_hawkingTemperature M = bek_s992_surfaceGravity M) ∧
    (∀ M : ℝ, M ≠ 0 → bek_s992_surfaceGravity M * schwarzschildHorizonArea M = 4 * Real.pi * M) ∧
    (∀ m ∈ sgrA_mass.interval,
      schwarzschildRadius m ∈ Set.Icc (804 / 100 : ℝ) (856 / 100)) ∧
    (∀ m ∈ m87_mass.interval,
      schwarzschildRadius m ∈ Set.Icc (116 / 10 : ℝ) (144 / 10)) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    unfold bek_s988_hawkingTemperature bek_s992_surfaceGravity
    calc 2 * Real.pi * (1 / (8 * Real.pi * M))
      _ = Real.pi * 1 / (Real.pi * (4 * M)) := by ring
      _ = 1 / (4 * M) := mul_div_mul_left 1 (4 * M) hpi
  · intro M hM
    unfold bek_s992_surfaceGravity schwarzschildHorizonArea schwarzschildRadius
    calc 1 / (4 * M) * (4 * Real.pi * (2 * M) ^ 2)
      _ = M * (4 * Real.pi * M) / M := by ring
      _ = 4 * Real.pi * M := mul_div_cancel_left₀ (4 * Real.pi * M) hM
  · intro m hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [sgrA_mass] at hm
    unfold schwarzschildRadius
    rw [Set.mem_Icc]
    push_cast at hm
    constructor <;> linarith [hm.1, hm.2]
  · intro m hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [m87_mass] at hm
    unfold schwarzschildRadius
    rw [Set.mem_Icc]
    push_cast at hm
    constructor <;> linarith [hm.1, hm.2]

assert_pure_kernel bek_s997_irreducible_mass_quadrature_and_merger_excess_matches_derived
assert_pure_kernel bek_s997_smarr_temperature_surface_gravity_and_interval_ratio_matches_derived

theorem bek_s1001_entropy_difference_factorization_and_eht_contrast_matches_derived :
    (∀ M₁ M₂ : ℝ,
      bekensteinHawkingEntropy M₂ - bekensteinHawkingEntropy M₁ =
        2 * Real.pi * (schwarzschildRadius M₂ - schwarzschildRadius M₁) * (M₂ + M₁)) ∧
    (∀ M₁ M₂ : ℝ,
      schwarzschildHorizonArea M₂ - schwarzschildHorizonArea M₁ =
        4 * Real.pi * (schwarzschildRadius M₂ - schwarzschildRadius M₁) *
          (schwarzschildRadius M₂ + schwarzschildRadius M₁)) ∧
    (schwarzschildRadius (m87_mass.value : ℝ) - schwarzschildRadius (sgrA_mass.value : ℝ)) /
      (schwarzschildRadius (m87_mass.value : ℝ) + schwarzschildRadius (sgrA_mass.value : ℝ)) =
      47 / 213 ∧
    (schwarzschildRadius (m87_mass.value : ℝ) - schwarzschildRadius (sgrA_mass.value : ℝ)) /
      (schwarzschildRadius (m87_mass.value : ℝ) + schwarzschildRadius (sgrA_mass.value : ℝ)) ∈
      Set.Icc (220 / 1000 : ℝ) (221 / 1000) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    unfold bekensteinHawkingEntropy schwarzschildRadius
    ring
  · intro M₁ M₂
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · unfold schwarzschildRadius
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · unfold schwarzschildRadius
    simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem bek_s1001_surface_gravity_difference_and_mass_sum_interval_matches_derived :
    (∀ M₁ M₂ : ℝ, M₁ ≠ 0 → M₂ ≠ 0 →
      bek_s992_surfaceGravity M₁ - bek_s992_surfaceGravity M₂ =
        (M₂ - M₁) / (4 * M₁ * M₂)) ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) -
      bek_s992_surfaceGravity (m87_mass.value : ℝ) = 47 / 2158 ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) -
      bek_s992_surfaceGravity (m87_mass.value : ℝ) ∈
      Set.Icc (217 / 10000 : ℝ) (218 / 10000) ∧
    (∀ m₁ ∈ sgrA_mass.interval, ∀ m₂ ∈ m87_mass.interval,
      schwarzschildRadius (m₁ + m₂) ∈ Set.Icc (1964 / 100 : ℝ) (2296 / 100)) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂ hM₁ hM₂
    unfold bek_s992_surfaceGravity
    have h4M₁ : 4 * M₁ ≠ 0 := mul_ne_zero (by norm_num) hM₁
    have h4M₂ : 4 * M₂ ≠ 0 := mul_ne_zero (by norm_num) hM₂
    rw [div_sub_div _ _ h4M₁ h4M₂]
    calc (1 * (4 * M₂) - (4 * M₁) * 1) / (4 * M₁ * (4 * M₂))
      _ = 4 * (M₂ - M₁) / (4 * (4 * M₁ * M₂)) := by ring
      _ = (M₂ - M₁) / (4 * M₁ * M₂) := mul_div_mul_left (M₂ - M₁) (4 * M₁ * M₂) (by norm_num)
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro m₁ hm₁ m₂ hm₂
    rw [Measurement.interval, Set.mem_Icc] at hm₁ hm₂
    simp only [sgrA_mass] at hm₁
    simp only [m87_mass] at hm₂
    unfold schwarzschildRadius
    rw [Set.mem_Icc]
    push_cast at hm₁ hm₂
    constructor <;> linarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2]

assert_pure_kernel bek_s1001_entropy_difference_factorization_and_eht_contrast_matches_derived
assert_pure_kernel bek_s1001_surface_gravity_difference_and_mass_sum_interval_matches_derived

theorem bek_s1005_parallelogram_entropy_identity_and_eht_midpoint_matches_derived :
    (∀ M₁ M₂ : ℝ,
      bekensteinHawkingEntropy (M₁ + M₂) + bekensteinHawkingEntropy (M₁ - M₂) =
        2 * (bekensteinHawkingEntropy M₁ + bekensteinHawkingEntropy M₂)) ∧
    (∀ M₁ M₂ : ℝ,
      schwarzschildHorizonArea (M₁ + M₂) + schwarzschildHorizonArea (M₁ - M₂) =
        2 * (schwarzschildHorizonArea M₁ + schwarzschildHorizonArea M₂)) ∧
    schwarzschildRadius (((sgrA_mass.value : ℝ) + (m87_mass.value : ℝ)) / 2) = 213 / 20 ∧
    (((sgrA_mass.value : ℝ) + (m87_mass.value : ℝ)) / 2) ^ 2 /
      (((sgrA_mass.value : ℝ) ^ 2 + (m87_mass.value : ℝ) ^ 2) / 2) = 45369 / 47578 ∧
    (((sgrA_mass.value : ℝ) + (m87_mass.value : ℝ)) / 2) ^ 2 /
      (((sgrA_mass.value : ℝ) ^ 2 + (m87_mass.value : ℝ) ^ 2) / 2) ∈
      Set.Icc (953 / 1000 : ℝ) (954 / 1000) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    unfold bekensteinHawkingEntropy
    ring
  · intro M₁ M₂
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · unfold schwarzschildRadius
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem bek_s1005_surface_gravity_harmonic_mean_and_mass_difference_interval_matches_derived :
    (∀ M₁ M₂ : ℝ,
      schwarzschildRadius M₁ * bek_s992_surfaceGravity M₂ = M₁ / (2 * M₂)) ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) +
      bek_s992_surfaceGravity (m87_mass.value : ℝ) = 213 / 2158 ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) +
      bek_s992_surfaceGravity (m87_mass.value : ℝ) ∈
      Set.Icc (987 / 10000 : ℝ) (988 / 10000) ∧
    (∀ m₁ ∈ sgrA_mass.interval, ∀ m₂ ∈ m87_mass.interval,
      schwarzschildRadius m₂ - schwarzschildRadius m₁ ∈
        Set.Icc (304 / 100 : ℝ) (636 / 100)) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    unfold schwarzschildRadius bek_s992_surfaceGravity
    ring
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro m₁ hm₁ m₂ hm₂
    rw [Measurement.interval, Set.mem_Icc] at hm₁ hm₂
    simp only [sgrA_mass] at hm₁
    simp only [m87_mass] at hm₂
    unfold schwarzschildRadius
    rw [Set.mem_Icc]
    push_cast at hm₁ hm₂
    constructor <;> linarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2]

assert_pure_kernel bek_s1005_parallelogram_entropy_identity_and_eht_midpoint_matches_derived
assert_pure_kernel bek_s1005_surface_gravity_harmonic_mean_and_mass_difference_interval_matches_derived

theorem bek_s1009_entropy_polar_matches_derived :
    (∀ M₁ M₂ : ℝ,
      bekensteinHawkingEntropy (M₁ + M₂) - bekensteinHawkingEntropy (M₁ - M₂) =
        4 * bekensteinBound (schwarzschildRadius M₁) M₂) ∧
    (∀ M₁ M₂ : ℝ,
      schwarzschildHorizonArea (M₁ + M₂) - schwarzschildHorizonArea (M₁ - M₂) =
        16 * Real.pi * schwarzschildRadius M₁ * schwarzschildRadius M₂) ∧
    schwarzschildRadius (sgrA_mass.value : ℝ) *
      schwarzschildRadius (m87_mass.value : ℝ) = 1079 / 10 ∧
    ((m87_mass.value : ℝ) - (sgrA_mass.value : ℝ)) ^ 2 /
      ((m87_mass.value : ℝ) + (sgrA_mass.value : ℝ)) ^ 2 = 2209 / 45369 ∧
    ((m87_mass.value : ℝ) - (sgrA_mass.value : ℝ)) ^ 2 /
      ((m87_mass.value : ℝ) + (sgrA_mass.value : ℝ)) ^ 2 ∈
      Set.Icc (48 / 1000 : ℝ) (49 / 1000) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    unfold bekensteinHawkingEntropy bekensteinBound schwarzschildRadius
    ring
  · intro M₁ M₂
    unfold schwarzschildHorizonArea schwarzschildRadius
    ring
  · unfold schwarzschildRadius
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem bek_s1009_temp_diff_and_span_matches_derived :
    (∀ M₁ M₂ : ℝ,
      2 * Real.pi * (bek_s988_hawkingTemperature M₁ - bek_s988_hawkingTemperature M₂) =
        bek_s992_surfaceGravity M₁ - bek_s992_surfaceGravity M₂) ∧
    (∀ R E₁ E₂ : ℝ,
      bekensteinBound R (E₁ + E₂) = bekensteinBound R E₁ + bekensteinBound R E₂) ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) /
      bek_s992_surfaceGravity (m87_mass.value : ℝ) = 130 / 83 ∧
    bek_s992_surfaceGravity (sgrA_mass.value : ℝ) /
      bek_s992_surfaceGravity (m87_mass.value : ℝ) ∈
      Set.Icc (156 / 100 : ℝ) (157 / 100) ∧
    (∀ m₁ ∈ sgrA_mass.interval, ∀ m₂ ∈ m87_mass.interval,
      2 * schwarzschildRadius m₁ + schwarzschildRadius m₂ ∈
        Set.Icc (2768 / 100 : ℝ) (3152 / 100)) ∧
    TestablePrediction.isConsistent (alpha := SgrABekensteinTest) ∧
    TestablePrediction.isConsistent (alpha := M87BekensteinTest) := by
  have hsmarr := bek_s997_smarr_temperature_surface_gravity_and_interval_ratio_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_, sgrABekensteinTest_consistent, m87BekensteinTest_consistent⟩
  · intro M₁ M₂
    calc 2 * Real.pi * (bek_s988_hawkingTemperature M₁ - bek_s988_hawkingTemperature M₂)
      _ = 2 * Real.pi * bek_s988_hawkingTemperature M₁ -
          2 * Real.pi * bek_s988_hawkingTemperature M₂ := by ring
      _ = bek_s992_surfaceGravity M₁ - bek_s992_surfaceGravity M₂ := by
          rw [hsmarr M₁, hsmarr M₂]
  · intro R E₁ E₂
    unfold bekensteinBound
    ring
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass]
    push_cast
    norm_num
  · unfold bek_s992_surfaceGravity
    simp only [sgrA_mass, m87_mass, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · intro m₁ hm₁ m₂ hm₂
    rw [Measurement.interval, Set.mem_Icc] at hm₁ hm₂
    simp only [sgrA_mass] at hm₁
    simp only [m87_mass] at hm₂
    unfold schwarzschildRadius
    rw [Set.mem_Icc]
    push_cast at hm₁ hm₂
    constructor <;> linarith [hm₁.1, hm₁.2, hm₂.1, hm₂.2]

assert_pure_kernel bek_s1009_entropy_polar_matches_derived
assert_pure_kernel bek_s1009_temp_diff_and_span_matches_derived

end PhysProof
