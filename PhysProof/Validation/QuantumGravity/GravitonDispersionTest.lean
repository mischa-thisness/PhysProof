import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import PhysProof.Validation.QuantumGravity.BekensteinTest
import Mathlib.Util.AssertNoSorry

/-! Graviton Dispersion Test — Two further laboratory/observational channels onto quantum gravity. -/

set_option linter.style.longLine false

namespace PhysProof

noncomputable def gravitonDispersion (E m_g : ℝ) : ℝ := 1 - m_g ^ 2 / (2 * E ^ 2)

theorem gravitonDispersion_le_one (E m_g : ℝ) (hE : 0 < E) :
    gravitonDispersion E m_g ≤ 1 := by
  unfold gravitonDispersion
  have hden : 0 < 2 * E ^ 2 := by positivity
  have hfrac : 0 ≤ m_g ^ 2 / (2 * E ^ 2) := div_nonneg (sq_nonneg m_g) (le_of_lt hden)
  linarith

theorem gravitonDispersion_massless (E : ℝ) :
    gravitonDispersion E 0 = 1 := by
  unfold gravitonDispersion; simp

def graviton_mass_upper_limit : Measurement where
  experimentName := "Graviton mass 90% CL upper limit (LIGO-Virgo)"
  source := "Abbott et al. (LIGO-Virgo), PRD 103, 122002 (2021); Erratum PRD 112, 049902 (2025)"
  doi := "10.1103/PhysRevD.103.122002"
  year := 2021
  value := 65 / 100
  uncertainty := 65 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

theorem graviton_massless_consistent_with_bound :
    (0 : ℝ) ∈ graviton_mass_upper_limit.interval := by
  unfold Measurement.interval
  rw [Set.mem_Icc]
  constructor <;> norm_num [graviton_mass_upper_limit]

inductive GravitonMassTest : Type

noncomputable instance : TestablePrediction GravitonMassTest where
  theoreticalBound := Set.Icc 0 2
  measurement := graviton_mass_upper_limit

theorem gravitonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  change graviton_mass_upper_limit.consistentWith (Set.Icc 0 2)
  apply Measurement.consistentWith_Icc
  · norm_num [graviton_mass_upper_limit]
  · norm_num [graviton_mass_upper_limit]

theorem graviton_falsifier_superluminal (T : Prop) (E m_g : ℝ) (hE : 0 < E)
    (hT : T → gravitonDispersion E m_g > 1) :
    ¬ T := by
  intro ht
  have h := hT ht
  have hle := gravitonDispersion_le_one E m_g hE
  linarith

theorem gravitonDispersion_lt_one (E m_g : ℝ) (hE : 0 < E) (hm : m_g ≠ 0) :
    gravitonDispersion E m_g < 1 := by
  unfold gravitonDispersion
  have hden : 0 < 2 * E ^ 2 := by positivity
  have hnum : 0 < m_g ^ 2 :=
    lt_of_le_of_ne (sq_nonneg m_g) (Ne.symm (pow_ne_zero 2 hm))
  have hfrac : 0 < m_g ^ 2 / (2 * E ^ 2) := div_pos hnum hden
  linarith

theorem massive_graviton_at_lightspeed_falsified (T : Prop) (E m_g : ℝ)
    (hE : 0 < E)
    (hT : T → m_g ≠ 0 ∧ gravitonDispersion E m_g = 1) : ¬ T := by
  intro ht
  obtain ⟨hm, heq⟩ := hT ht
  exact absurd heq (ne_of_lt (gravitonDispersion_lt_one E m_g hE hm))

theorem graviton_massless_companion_to_speed_of_gravity :
    (speed_of_gravity.value : ℝ) = 1 :=
  gravity_speed_equals_c

def bec_analog_hawking_agreement_ratio : Measurement where
  experimentName := "BEC analog Hawking temperature agreement ratio (Steinhauer 2016) — ANALOG"
  source := "Steinhauer, Nature Physics 12, 959 (2016)"
  doi := "10.1038/nphys3863"
  year := 2016
  value := 1
  uncertainty := 4 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

inductive AnalogHawkingTest : Type

noncomputable instance : TestablePrediction AnalogHawkingTest where
  theoreticalBound := Set.Icc (3 / 10) 2
  measurement := bec_analog_hawking_agreement_ratio

theorem analogHawkingTest_consistent :
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  change bec_analog_hawking_agreement_ratio.consistentWith (Set.Icc (3 / 10) 2)
  apply Measurement.consistentWith_Icc
  · norm_num [bec_analog_hawking_agreement_ratio]
  · norm_num [bec_analog_hawking_agreement_ratio]

theorem analog_hawking_requires_bridge_to_spacetime
    {AnalogThermal SpacetimeHawking AnalogModelsSpacetime : Prop}
    (hBridge : AnalogModelsSpacetime → AnalogThermal → SpacetimeHawking)
    (hAnalog : AnalogThermal) (hModels : AnalogModelsSpacetime) :
    SpacetimeHawking :=
  hBridge hModels hAnalog

theorem analog_does_not_prove_spacetime_hawking
    {AnalogThermal SpacetimeHawking : Prop}
    (hGap : AnalogThermal ∧ ¬ SpacetimeHawking) :
    ¬ (AnalogThermal → SpacetimeHawking) :=
  fun hNaive => hGap.2 (hNaive hGap.1)

noncomputable def analogHawkingRatio (T_meas T_pred : ℝ) : ℝ :=
  T_meas / T_pred

theorem graviton_dispersion_bound_matches_derived :
    (0 : ℝ) ∈ graviton_mass_upper_limit.interval ∧
    (∀ E : ℝ, gravitonDispersion E 0 = (speed_of_gravity.value : ℝ)) ∧
    (∀ E m_g : ℝ, 0 < E → m_g ∈ graviton_mass_upper_limit.interval →
      1 - (13 / 10 : ℝ) ^ 2 / (2 * E ^ 2) ≤ gravitonDispersion E m_g ∧
      gravitonDispersion E m_g ≤ 1) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨graviton_massless_consistent_with_bound, ?_, ?_, gravitonMassTest_consistent⟩
  · intro E
    rw [gravitonDispersion_massless, graviton_massless_companion_to_speed_of_gravity]
  · intro E m_g hE hm
    refine ⟨?_, gravitonDispersion_le_one E m_g hE⟩
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [graviton_mass_upper_limit] at hm
    have hm_nn : (0 : ℝ) ≤ m_g := by linarith [hm.1]
    have hm_hi : m_g ≤ 13 / 10 := by linarith [hm.2]
    have hsq : m_g ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hm_nn hm_hi 2
    have hden : (0 : ℝ) < 2 * E ^ 2 := by positivity
    have hdiv : m_g ^ 2 / (2 * E ^ 2) ≤ (13 / 10 : ℝ) ^ 2 / (2 * E ^ 2) :=
      div_le_div_of_nonneg_right hsq hden.le
    unfold gravitonDispersion
    linarith

theorem analog_hawking_temperature_ratio_matches_derived :
    (∀ T_pred ∈ Set.Icc (26 / 100 : ℝ) (32 / 100),
      analogHawkingRatio (36 / 100) T_pred ∈ bec_analog_hawking_agreement_ratio.interval) ∧
    (∀ T_pred ∈ Set.Icc (25 / 100 : ℝ) (32 / 100),
      analogHawkingRatio (36 / 100) T_pred ∈ Set.Icc (3 / 10 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨?_, ?_, analogHawkingTest_consistent⟩
  · intro T_pred hT
    rw [Set.mem_Icc] at hT
    rw [Measurement.interval, Set.mem_Icc]
    simp only [bec_analog_hawking_agreement_ratio]
    unfold analogHawkingRatio
    have hpos : (0 : ℝ) < T_pred := by linarith [hT.1]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hT.2]
    · rw [div_le_iff₀ hpos]; linarith [hT.1]
  · intro T_pred hT
    rw [Set.mem_Icc] at hT ⊢
    unfold analogHawkingRatio
    have hpos : (0 : ℝ) < T_pred := by linarith [hT.1]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hT.2]
    · rw [div_le_iff₀ hpos]; linarith [hT.1]

noncomputable def gdisp_w6_velocityDefect (E m_g : ℝ) : ℝ :=
  1 - gravitonDispersion E m_g

theorem gdisp_w6_graviton_velocity_defect_matches_derived :
    (∀ E m_g : ℝ, gdisp_w6_velocityDefect E m_g = m_g ^ 2 / (2 * E ^ 2)) ∧
    (∀ E : ℝ, gdisp_w6_velocityDefect E 0 = 0) ∧
    (∀ E m_g : ℝ, (13 / 10 : ℝ) ≤ E → m_g ∈ graviton_mass_upper_limit.interval →
      gdisp_w6_velocityDefect E m_g ∈ Set.Icc (0 : ℝ) (1 / 2) ∧
      gravitonDispersion E m_g ∈ Set.Icc (1 / 2 : ℝ) 1) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, gravitonMassTest_consistent⟩
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · intro E
    unfold gdisp_w6_velocityDefect
    rw [gravitonDispersion_massless]
    ring
  · intro E m_g hE hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [graviton_mass_upper_limit] at hm
    have hm_nn : (0 : ℝ) ≤ m_g := by linarith [hm.1]
    have hm_hi : m_g ≤ 13 / 10 := by linarith [hm.2]
    have hE_pos : (0 : ℝ) < E := by linarith
    have hmsq : m_g ^ 2 ≤ (13 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hm_nn hm_hi 2
    have hEsq : (13 / 10 : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by norm_num) hE 2
    have hden : (0 : ℝ) < 2 * E ^ 2 := by positivity
    have hdef_nn : (0 : ℝ) ≤ m_g ^ 2 / (2 * E ^ 2) :=
      div_nonneg (sq_nonneg m_g) hden.le
    have hdef_hi : m_g ^ 2 / (2 * E ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith
    unfold gdisp_w6_velocityDefect gravitonDispersion
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem gdisp_w6_analog_hawking_inversion_matches_derived :
    (∀ T_meas T_pred : ℝ, 0 < T_pred →
      (analogHawkingRatio T_meas T_pred ∈ bec_analog_hawking_agreement_ratio.interval ↔
        T_meas ∈ Set.Icc ((3 / 5 : ℝ) * T_pred) ((7 / 5 : ℝ) * T_pred))) ∧
    analogHawkingRatio (36 / 100) (36 / 100) = (bec_analog_hawking_agreement_ratio.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨?_, ?_, analogHawkingTest_consistent⟩
  · intro T_meas T_pred hpos
    rw [Measurement.interval, Set.mem_Icc, Set.mem_Icc]
    simp only [bec_analog_hawking_agreement_ratio]
    unfold analogHawkingRatio
    constructor
    · rintro ⟨hlo, hhi⟩
      rw [le_div_iff₀ hpos] at hlo
      rw [div_le_iff₀ hpos] at hhi
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hlo, hhi⟩
      constructor
      · rw [le_div_iff₀ hpos]; linarith
      · rw [div_le_iff₀ hpos]; linarith
  · unfold analogHawkingRatio
    norm_num [bec_analog_hawking_agreement_ratio]

assert_pure_kernel graviton_dispersion_bound_matches_derived
assert_pure_kernel analog_hawking_temperature_ratio_matches_derived
assert_pure_kernel gdisp_w6_graviton_velocity_defect_matches_derived
assert_pure_kernel gdisp_w6_analog_hawking_inversion_matches_derived

theorem gdisp_s988_energy_monotonicity_and_quadruple_scaling_matches_derived :
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect (2 * E) m_g = (1 / 4) * gdisp_w6_velocityDefect E m_g ∧
      gdisp_w6_velocityDefect E (2 * m_g) = 4 * gdisp_w6_velocityDefect E m_g) ∧
    gdisp_w6_velocityDefect (13 / 10) (graviton_mass_upper_limit.value : ℝ) = 1 / 8 ∧
    gravitonDispersion (13 / 10) (graviton_mass_upper_limit.value : ℝ) = 7 / 8 ∧
    gravitonDispersion (13 / 10)
      ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) = 1 / 2 ∧
    (0 : ℝ) ∈ graviton_mass_upper_limit.interval ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, graviton_massless_consistent_with_bound, gravitonMassTest_consistent⟩
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    constructor <;> ring
  · unfold gdisp_w6_velocityDefect gravitonDispersion
    simp [graviton_mass_upper_limit]
    norm_num
  · unfold gravitonDispersion
    simp [graviton_mass_upper_limit]
    norm_num
  · unfold gravitonDispersion
    simp [graviton_mass_upper_limit]
    norm_num

theorem gdisp_s988_steinhauer_sonic_horizon_band_matches_derived :
    analogHawkingRatio (36 / 100) (32 / 100) = 9 / 8 ∧
    analogHawkingRatio (36 / 100) (25 / 100) = 36 / 25 ∧
    analogHawkingRatio (36 / 100) (32 / 100) ∈
      bec_analog_hawking_agreement_ratio.interval ∧
    analogHawkingRatio (36 / 100) (25 / 100) ∈
      TestablePrediction.theoreticalBound (alpha := AnalogHawkingTest) ∧
    (∀ T1 T2 : ℝ, 0 < T1 → T1 < T2 →
      analogHawkingRatio (36 / 100) T2 < analogHawkingRatio (36 / 100) T1) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨by unfold analogHawkingRatio; norm_num,
          by unfold analogHawkingRatio; norm_num,
          ?_, ?_, ?_, analogHawkingTest_consistent⟩
  · unfold analogHawkingRatio
    rw [Measurement.interval, Set.mem_Icc]
    simp [bec_analog_hawking_agreement_ratio]
    norm_num
  · change analogHawkingRatio (36 / 100) (25 / 100) ∈ Set.Icc (3 / 10 : ℝ) 2
    unfold analogHawkingRatio
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · intro T1 T2 hT1 hT12
    have hT2 : 0 < T2 := lt_trans hT1 hT12
    unfold analogHawkingRatio
    rw [div_lt_div_iff₀ hT2 hT1]
    linarith

assert_pure_kernel gdisp_s988_energy_monotonicity_and_quadruple_scaling_matches_derived
assert_pure_kernel gdisp_s988_steinhauer_sonic_horizon_band_matches_derived

theorem gdisp_s992_two_frequency_dispersion_difference_matches_derived :
    (∀ E₁ E₂ m_g : ℝ,
      gravitonDispersion E₂ m_g - gravitonDispersion E₁ m_g =
        (m_g ^ 2 / 2) * (1 / E₁ ^ 2 - 1 / E₂ ^ 2)) ∧
    (∀ E m_g : ℝ,
      gravitonDispersion (2 * E) m_g - gravitonDispersion E m_g =
        (3 / 8) * (m_g ^ 2 / E ^ 2)) ∧
    gravitonDispersion (13 / 5) (graviton_mass_upper_limit.value : ℝ) -
      gravitonDispersion (13 / 10) (graviton_mass_upper_limit.value : ℝ) =
        3 / 32 ∧
    gravitonDispersion (13 / 5)
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion (13 / 10)
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
        3 / 8 ∧
    gravitonDispersion (13 / 5) (graviton_mass_upper_limit.value : ℝ) -
      gravitonDispersion (13 / 10) (graviton_mass_upper_limit.value : ℝ) ∈
        Set.Icc (93 / 1000 : ℝ) (94 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, gravitonMassTest_consistent⟩
  · intro E₁ E₂ m_g
    unfold gravitonDispersion
    ring
  · intro E m_g
    unfold gravitonDispersion
    ring
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem gdisp_s992_steinhauer_harmonic_mean_and_reciprocal_duality_matches_derived :
    (∀ T₁ T₂ T_pred : ℝ,
      analogHawkingRatio (T₁ + T₂) T_pred =
        analogHawkingRatio T₁ T_pred + analogHawkingRatio T₂ T_pred) ∧
    analogHawkingRatio (36 / 100) ((32 / 100 + 25 / 100) / 2) = 24 / 19 ∧
    analogHawkingRatio (36 / 100) ((32 / 100 + 25 / 100) / 2) ∈
      bec_analog_hawking_agreement_ratio.interval ∧
    analogHawkingRatio (36 / 100) ((32 / 100 + 25 / 100) / 2) ∈
      Set.Icc (126 / 100 : ℝ) (127 / 100) ∧
    analogHawkingRatio (36 / 100) (32 / 100) <
      analogHawkingRatio (36 / 100) ((32 / 100 + 25 / 100) / 2) ∧
    analogHawkingRatio (36 / 100) ((32 / 100 + 25 / 100) / 2) <
      analogHawkingRatio (36 / 100) (25 / 100) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨fun T₁ T₂ T_pred => by unfold analogHawkingRatio; ring,
    by unfold analogHawkingRatio; norm_num, ?_, ?_,
    by unfold analogHawkingRatio; norm_num,
    by unfold analogHawkingRatio; norm_num,
    analogHawkingTest_consistent, gravitonMassTest_consistent⟩
  · unfold analogHawkingRatio
    rw [Measurement.interval, Set.mem_Icc]
    simp only [bec_analog_hawking_agreement_ratio]
    constructor <;> norm_num
  · unfold analogHawkingRatio
    rw [Set.mem_Icc]
    constructor <;> norm_num

assert_pure_kernel gdisp_s992_two_frequency_dispersion_difference_matches_derived
assert_pure_kernel gdisp_s992_steinhauer_harmonic_mean_and_reciprocal_duality_matches_derived

theorem gdisp_s997_scale_invariance_and_octave_defect_quadrupling_matches_derived :
    (∀ E m_g lam : ℝ, lam ≠ 0 →
      gravitonDispersion (lam * E) (lam * m_g) = gravitonDispersion E m_g) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect (E / 2) m_g = 4 * gdisp_w6_velocityDefect E m_g) ∧
    gravitonDispersion 100
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion 50
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      507 / 2000000 ∧
    (gravitonDispersion 100
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion 50
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty)) ∈
      Set.Icc (253 / 10 ^ 6 : ℝ) (254 / 10 ^ 6) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨?_, ?_, ?_, ?_, gravitonMassTest_consistent, analogHawkingTest_consistent⟩
  · intro E m_g lam hlam
    unfold gravitonDispersion
    have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
    have hdiv : (lam * m_g) ^ 2 / (2 * (lam * E) ^ 2) = m_g ^ 2 / (2 * E ^ 2) := by
      calc (lam * m_g) ^ 2 / (2 * (lam * E) ^ 2)
        _ = (lam ^ 2 * m_g ^ 2) / (lam ^ 2 * (2 * E ^ 2)) := by ring
        _ = m_g ^ 2 / (2 * E ^ 2) := mul_div_mul_left (m_g ^ 2) (2 * E ^ 2) hlam2
    rw [hdiv]
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem gdisp_s997_analog_hawking_prediction_spread_and_uncertainty_window_matches_derived :
    (∀ T_meas T₁ T₂ : ℝ, T₁ ≠ 0 → T₂ ≠ 0 →
      analogHawkingRatio T_meas T₁ - analogHawkingRatio T_meas T₂ =
        T_meas * (T₂ - T₁) / (T₁ * T₂)) ∧
    analogHawkingRatio (36 / 100) (25 / 100) -
      analogHawkingRatio (36 / 100) (32 / 100) = 63 / 200 ∧
    (analogHawkingRatio (36 / 100) (25 / 100) -
      analogHawkingRatio (36 / 100) (32 / 100)) ∈
      Set.Icc (31 / 100 : ℝ) (32 / 100) ∧
    (∀ T_meas ∈ Set.Icc (29 / 100 : ℝ) (43 / 100),
      analogHawkingRatio T_meas (32 / 100) ∈
        bec_analog_hawking_agreement_ratio.interval) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, by unfold analogHawkingRatio; norm_num, ?_, ?_,
    analogHawkingTest_consistent, gravitonMassTest_consistent⟩
  · intro T_meas T₁ T₂ hT₁ hT₂
    unfold analogHawkingRatio
    rw [div_sub_div _ _ hT₁ hT₂]
    ring
  · unfold analogHawkingRatio
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · intro T_meas hT
    rw [Set.mem_Icc] at hT
    unfold analogHawkingRatio
    rw [Measurement.interval, Set.mem_Icc]
    simp only [bec_analog_hawking_agreement_ratio]
    push_cast
    constructor <;> linarith [hT.1, hT.2]

assert_pure_kernel gdisp_s997_scale_invariance_and_octave_defect_quadrupling_matches_derived
assert_pure_kernel gdisp_s997_analog_hawking_prediction_spread_and_uncertainty_window_matches_derived

theorem gdisp_s1001_two_energy_dispersion_difference_and_decade_ratio_matches_derived :
    (∀ E₁ E₂ m_g : ℝ,
      gravitonDispersion E₂ m_g - gravitonDispersion E₁ m_g =
        gdisp_w6_velocityDefect E₁ m_g - gdisp_w6_velocityDefect E₂ m_g) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E m_g - gdisp_w6_velocityDefect (10 * E) m_g =
        (99 / 100) * gdisp_w6_velocityDefect E m_g) ∧
    gravitonDispersion 10 (graviton_mass_upper_limit.value : ℝ) -
      gravitonDispersion 1 (graviton_mass_upper_limit.value : ℝ) = 16731 / 80000 ∧
    (gravitonDispersion 10 (graviton_mass_upper_limit.value : ℝ) -
      gravitonDispersion 1 (graviton_mass_upper_limit.value : ℝ)) ∈
      Set.Icc (209 / 1000 : ℝ) (210 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨?_, ?_, ?_, ?_, gravitonMassTest_consistent, analogHawkingTest_consistent⟩
  · intro E₁ E₂ m_g
    unfold gdisp_w6_velocityDefect
    ring
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem gdisp_s1001_analog_hawking_linearity_and_midpoint_prediction_matches_derived :
    (∀ T₁ T₂ T_pred : ℝ,
      analogHawkingRatio (T₁ + T₂) T_pred =
        analogHawkingRatio T₁ T_pred + analogHawkingRatio T₂ T_pred) ∧
    (∀ c T_meas T_pred : ℝ,
      analogHawkingRatio (c * T_meas) T_pred =
        c * analogHawkingRatio T_meas T_pred) ∧
    analogHawkingRatio (36 / 100) (57 / 200) = 24 / 19 ∧
    analogHawkingRatio (36 / 100) (57 / 200) ∈
      Set.Icc (126 / 100 : ℝ) (127 / 100) ∧
    analogHawkingRatio (36 / 100) (57 / 200) ∈
      bec_analog_hawking_agreement_ratio.interval ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, by unfold analogHawkingRatio; norm_num, ?_, ?_,
    analogHawkingTest_consistent, gravitonMassTest_consistent⟩
  · intro T₁ T₂ T_pred
    unfold analogHawkingRatio
    ring
  · intro c T_meas T_pred
    unfold analogHawkingRatio
    ring
  · unfold analogHawkingRatio
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold analogHawkingRatio
    rw [Measurement.interval, Set.mem_Icc]
    simp only [bec_analog_hawking_agreement_ratio]
    constructor <;> push_cast <;> norm_num

assert_pure_kernel gdisp_s1001_two_energy_dispersion_difference_and_decade_ratio_matches_derived
assert_pure_kernel gdisp_s1001_analog_hawking_linearity_and_midpoint_prediction_matches_derived

theorem gdisp_s1005_mass_doubling_defect_quadrupling_and_fivefold_energy_matches_derived :
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E (2 * m_g) = 4 * gdisp_w6_velocityDefect E m_g) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E m_g - gdisp_w6_velocityDefect (5 * E) m_g =
        (24 / 25) * gdisp_w6_velocityDefect E m_g) ∧
    gdisp_w6_velocityDefect 5 (graviton_mass_upper_limit.value : ℝ) = 169 / 20000 ∧
    gravitonDispersion 5 (graviton_mass_upper_limit.value : ℝ) = 19831 / 20000 ∧
    gravitonDispersion 5 (graviton_mass_upper_limit.value : ℝ) ∈
      Set.Icc (991 / 1000 : ℝ) (992 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, gravitonMassTest_consistent, analogHawkingTest_consistent⟩
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · unfold gdisp_w6_velocityDefect gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem gdisp_s1005_analog_hawking_convex_combination_and_mass_interval_matches_derived :
    (∀ w T₁ T₂ T_pred : ℝ,
      analogHawkingRatio (w * T₁ + (1 - w) * T₂) T_pred =
        w * analogHawkingRatio T₁ T_pred + (1 - w) * analogHawkingRatio T₂ T_pred) ∧
    (analogHawkingRatio (36 / 100) (25 / 100) +
      analogHawkingRatio (36 / 100) (32 / 100)) / 2 = 513 / 400 ∧
    (analogHawkingRatio (36 / 100) (25 / 100) +
      analogHawkingRatio (36 / 100) (32 / 100)) / 2 ∈
      Set.Icc (128 / 100 : ℝ) (129 / 100) ∧
    (analogHawkingRatio (36 / 100) (25 / 100) +
      analogHawkingRatio (36 / 100) (32 / 100)) / 2 ∈
      bec_analog_hawking_agreement_ratio.interval ∧
    (∀ m_g ∈ graviton_mass_upper_limit.interval,
      2 * m_g ∈ Set.Icc (0 : ℝ) (13 / 5)) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, by unfold analogHawkingRatio; norm_num, ?_, ?_, ?_,
    analogHawkingTest_consistent, gravitonMassTest_consistent⟩
  · intro w T₁ T₂ T_pred
    unfold analogHawkingRatio
    ring
  · unfold analogHawkingRatio
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold analogHawkingRatio
    rw [Measurement.interval, Set.mem_Icc]
    simp only [bec_analog_hawking_agreement_ratio]
    constructor <;> push_cast <;> norm_num
  · intro m_g hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [graviton_mass_upper_limit] at hm
    rw [Set.mem_Icc]
    push_cast at hm
    constructor <;> linarith [hm.1, hm.2]

assert_pure_kernel gdisp_s1005_mass_doubling_defect_quadrupling_and_fivefold_energy_matches_derived
assert_pure_kernel gdisp_s1005_analog_hawking_convex_combination_and_mass_interval_matches_derived

theorem gdisp_s1009_mass_polar_and_4e_matches_derived :
    (∀ E m₁ m₂ : ℝ,
      gdisp_w6_velocityDefect E (m₁ + m₂) + gdisp_w6_velocityDefect E (m₁ - m₂) =
        2 * (gdisp_w6_velocityDefect E m₁ + gdisp_w6_velocityDefect E m₂)) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E m_g - gdisp_w6_velocityDefect (4 * E) m_g =
        (15 / 16) * gdisp_w6_velocityDefect E m_g) ∧
    gdisp_w6_velocityDefect 4 (graviton_mass_upper_limit.value : ℝ) = 169 / 12800 ∧
    gravitonDispersion 4 (graviton_mass_upper_limit.value : ℝ) = 12631 / 12800 ∧
    gravitonDispersion 4 (graviton_mass_upper_limit.value : ℝ) ∈
      Set.Icc (986 / 1000 : ℝ) (987 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, gravitonMassTest_consistent, analogHawkingTest_consistent⟩
  · intro E m₁ m₂
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    ring
  · unfold gdisp_w6_velocityDefect gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem gdisp_s1009_hawking_chain_matches_derived :
    (∀ T₁ T₂ T₃ : ℝ, T₂ ≠ 0 →
      analogHawkingRatio T₁ T₂ * analogHawkingRatio T₂ T₃ =
        analogHawkingRatio T₁ T₃) ∧
    (∀ T₁ T₂ T_pred : ℝ,
      analogHawkingRatio (T₂ - T₁) T_pred =
        analogHawkingRatio T₂ T_pred - analogHawkingRatio T₁ T_pred) ∧
    analogHawkingRatio (36 / 100) (25 / 100) /
      analogHawkingRatio (36 / 100) (32 / 100) = 32 / 25 ∧
    analogHawkingRatio (36 / 100) (25 / 100) /
      analogHawkingRatio (36 / 100) (32 / 100) ∈
      Set.Icc (127 / 100 : ℝ) (129 / 100) ∧
    (∀ r ∈ bec_analog_hawking_agreement_ratio.interval,
      (32 / 100 : ℝ) * r ∈ Set.Icc (192 / 1000 : ℝ) (448 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := AnalogHawkingTest) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, by unfold analogHawkingRatio; norm_num, ?_, ?_,
    analogHawkingTest_consistent, gravitonMassTest_consistent⟩
  · intro T₁ T₂ T₃ hT₂
    unfold analogHawkingRatio
    calc (T₁ / T₂) * (T₂ / T₃)
      _ = (T₂ * T₁) / (T₂ * T₃) := by ring
      _ = T₁ / T₃ := mul_div_mul_left T₁ T₃ hT₂
  · intro T₁ T₂ T_pred
    unfold analogHawkingRatio
    ring
  · unfold analogHawkingRatio
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [bec_analog_hawking_agreement_ratio] at hr
    rw [Set.mem_Icc]
    push_cast at hr
    constructor <;> linarith [hr.1, hr.2]

assert_pure_kernel gdisp_s1009_mass_polar_and_4e_matches_derived
assert_pure_kernel gdisp_s1009_hawking_chain_matches_derived

assert_no_sorry gravitonDispersion_le_one
assert_no_sorry gravitonDispersion_massless
assert_no_sorry gravitonMassTest_consistent
assert_no_sorry graviton_falsifier_superluminal
assert_no_sorry gravitonDispersion_lt_one
assert_no_sorry massive_graviton_at_lightspeed_falsified
assert_no_sorry analogHawkingTest_consistent
assert_no_sorry analog_hawking_requires_bridge_to_spacetime
assert_no_sorry analog_does_not_prove_spacetime_hawking

end PhysProof
