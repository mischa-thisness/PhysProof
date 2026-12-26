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
  experimentName := "Graviton mass, interval from 0 to the 90 % CL upper limit (10^-23 eV/c^2)"
  source := "Abbott et al. (LIGO-Virgo), PRD 103, 122002 (2021), corrected value from Erratum PRD 112, 049902 (2025); arXiv:2010.14529v3"
  doi := "10.1103/PhysRevD.103.122002"
  year := 2021
  value := 1545 / 1000
  uncertainty := 1545 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

theorem graviton_massless_consistent_with_bound :
    (0 : ℝ) ∈ graviton_mass_upper_limit.interval := by
  unfold Measurement.interval
  rw [Set.mem_Icc]
  constructor <;> norm_num [graviton_mass_upper_limit]

inductive GravitonMassTest : Type

noncomputable instance : TestablePrediction GravitonMassTest where
  theoreticalBound := Set.Icc 0 4
  measurement := graviton_mass_upper_limit

theorem gravitonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  change graviton_mass_upper_limit.consistentWith (Set.Icc 0 4)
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

theorem graviton_massless_companion_to_speed_of_gravity (E : ℝ) :
    gravitonDispersion E 0 ∈ speed_of_gravity.interval := by
  rw [gravitonDispersion_massless]
  exact light_speed_mem_speed_of_gravity_interval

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
    (∀ E : ℝ, gravitonDispersion E 0 ∈ speed_of_gravity.interval) ∧
    (∀ E m_g : ℝ, 0 < E → m_g ∈ graviton_mass_upper_limit.interval →
      1 - (309 / 100 : ℝ) ^ 2 / (2 * E ^ 2) ≤ gravitonDispersion E m_g ∧
      gravitonDispersion E m_g ≤ 1) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨graviton_massless_consistent_with_bound,
    graviton_massless_companion_to_speed_of_gravity, ?_, gravitonMassTest_consistent⟩
  · intro E m_g hE hm
    refine ⟨?_, gravitonDispersion_le_one E m_g hE⟩
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp only [graviton_mass_upper_limit] at hm
    have hm_nn : (0 : ℝ) ≤ m_g := by linarith [hm.1]
    have hm_hi : m_g ≤ 309 / 100 := by linarith [hm.2]
    have hsq : m_g ^ 2 ≤ (309 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hm_nn hm_hi 2
    have hden : (0 : ℝ) < 2 * E ^ 2 := by positivity
    have hdiv : m_g ^ 2 / (2 * E ^ 2) ≤ (309 / 100 : ℝ) ^ 2 / (2 * E ^ 2) :=
      div_le_div_of_nonneg_right hsq hden.le
    unfold gravitonDispersion
    linarith

theorem analog_hawking_temperature_ratio_matches_derived :
    ∀ T_pred ∈ Set.Icc (25 / 100 : ℝ) (32 / 100),
      analogHawkingRatio (36 / 100) T_pred ∈ Set.Icc (9 / 8 : ℝ) (36 / 25) := by
  intro T_pred hT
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
    (∀ E m_g : ℝ, (309 / 100 : ℝ) ≤ E → m_g ∈ graviton_mass_upper_limit.interval →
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
    have hm_hi : m_g ≤ 309 / 100 := by linarith [hm.2]
    have hE_pos : (0 : ℝ) < E := by linarith
    have hmsq : m_g ^ 2 ≤ (309 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hm_nn hm_hi 2
    have hEsq : (309 / 100 : ℝ) ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (by norm_num) hE 2
    have hden : (0 : ℝ) < 2 * E ^ 2 := by positivity
    have hdef_nn : (0 : ℝ) ≤ m_g ^ 2 / (2 * E ^ 2) :=
      div_nonneg (sq_nonneg m_g) hden.le
    have hdef_hi : m_g ^ 2 / (2 * E ^ 2) ≤ 1 / 2 := by
      rw [div_le_iff₀ hden]
      nlinarith
    unfold gdisp_w6_velocityDefect gravitonDispersion
    refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

assert_pure_kernel graviton_dispersion_bound_matches_derived
assert_pure_kernel analog_hawking_temperature_ratio_matches_derived
assert_pure_kernel gdisp_w6_graviton_velocity_defect_matches_derived

theorem gdisp_s988_energy_monotonicity_and_quadruple_scaling_matches_derived :
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect (2 * E) m_g = (1 / 4) * gdisp_w6_velocityDefect E m_g ∧
      gdisp_w6_velocityDefect E (2 * m_g) = 4 * gdisp_w6_velocityDefect E m_g) ∧
    gravitonDispersion (309 / 100)
      ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) = 1 / 2 ∧
    (0 : ℝ) ∈ graviton_mass_upper_limit.interval ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, graviton_massless_consistent_with_bound, gravitonMassTest_consistent⟩
  · intro E m_g
    unfold gdisp_w6_velocityDefect gravitonDispersion
    constructor <;> ring
  · unfold gravitonDispersion
    simp only [graviton_mass_upper_limit]
    push_cast
    norm_num

theorem gdisp_s988_steinhauer_sonic_horizon_band_matches_derived :
    analogHawkingRatio (36 / 100) (32 / 100) = 9 / 8 ∧
    analogHawkingRatio (36 / 100) (25 / 100) = 36 / 25 ∧
    (∀ T1 T2 : ℝ, 0 < T1 → T1 < T2 →
      analogHawkingRatio (36 / 100) T2 < analogHawkingRatio (36 / 100) T1) := by
  refine ⟨by unfold analogHawkingRatio; norm_num,
          by unfold analogHawkingRatio; norm_num, ?_⟩
  intro T1 T2 hT1 hT12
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
    gravitonDispersion (309 / 50)
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion (309 / 100)
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
        3 / 8 ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, gravitonMassTest_consistent⟩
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

assert_pure_kernel gdisp_s992_two_frequency_dispersion_difference_matches_derived

theorem gdisp_s997_scale_invariance_and_octave_defect_quadrupling_matches_derived :
    (∀ E m_g lam : ℝ, lam ≠ 0 →
      gravitonDispersion (lam * E) (lam * m_g) = gravitonDispersion E m_g) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect (E / 2) m_g = 4 * gdisp_w6_velocityDefect E m_g) ∧
    gravitonDispersion 100
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion 50
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      286443 / 200000000 ∧
    (gravitonDispersion 100
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion 50
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty)) ∈
      Set.Icc (1432 / 10 ^ 6 : ℝ) (1433 / 10 ^ 6) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, gravitonMassTest_consistent⟩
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

assert_pure_kernel gdisp_s997_scale_invariance_and_octave_defect_quadrupling_matches_derived

theorem gdisp_s1001_two_energy_dispersion_difference_and_decade_ratio_matches_derived :
    (∀ E₁ E₂ m_g : ℝ,
      gravitonDispersion E₂ m_g - gravitonDispersion E₁ m_g =
        gdisp_w6_velocityDefect E₁ m_g - gdisp_w6_velocityDefect E₂ m_g) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E m_g - gdisp_w6_velocityDefect (10 * E) m_g =
        (99 / 100) * gdisp_w6_velocityDefect E m_g) ∧
    gravitonDispersion 100
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion 10
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      9452619 / 200000000 ∧
    (gravitonDispersion 100
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) -
      gravitonDispersion 10
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty)) ∈
      Set.Icc (47 / 1000 : ℝ) (48 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, gravitonMassTest_consistent⟩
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

assert_pure_kernel gdisp_s1001_two_energy_dispersion_difference_and_decade_ratio_matches_derived

theorem gdisp_s1005_mass_doubling_defect_quadrupling_and_fivefold_energy_matches_derived :
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E (2 * m_g) = 4 * gdisp_w6_velocityDefect E m_g) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E m_g - gdisp_w6_velocityDefect (5 * E) m_g =
        (24 / 25) * gdisp_w6_velocityDefect E m_g) ∧
    gdisp_w6_velocityDefect 5
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      95481 / 500000 ∧
    gravitonDispersion 5
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      404519 / 500000 ∧
    gravitonDispersion 5
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) ∈
      Set.Icc (809 / 1000 : ℝ) (810 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, gravitonMassTest_consistent⟩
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

assert_pure_kernel gdisp_s1005_mass_doubling_defect_quadrupling_and_fivefold_energy_matches_derived

theorem gdisp_s1009_mass_polar_and_4e_matches_derived :
    (∀ E m₁ m₂ : ℝ,
      gdisp_w6_velocityDefect E (m₁ + m₂) + gdisp_w6_velocityDefect E (m₁ - m₂) =
        2 * (gdisp_w6_velocityDefect E m₁ + gdisp_w6_velocityDefect E m₂)) ∧
    (∀ E m_g : ℝ,
      gdisp_w6_velocityDefect E m_g - gdisp_w6_velocityDefect (4 * E) m_g =
        (15 / 16) * gdisp_w6_velocityDefect E m_g) ∧
    gdisp_w6_velocityDefect 4
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      95481 / 320000 ∧
    gravitonDispersion 4
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) =
      224519 / 320000 ∧
    gravitonDispersion 4
        ((graviton_mass_upper_limit.value : ℝ) + graviton_mass_upper_limit.uncertainty) ∈
      Set.Icc (701 / 1000 : ℝ) (702 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GravitonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, gravitonMassTest_consistent⟩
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

assert_pure_kernel gdisp_s1009_mass_polar_and_4e_matches_derived

assert_no_sorry gravitonDispersion_le_one
assert_no_sorry gravitonDispersion_massless
assert_no_sorry gravitonMassTest_consistent
assert_no_sorry graviton_falsifier_superluminal
assert_no_sorry gravitonDispersion_lt_one
assert_no_sorry massive_graviton_at_lightspeed_falsified
assert_no_sorry analog_hawking_requires_bridge_to_spacetime
assert_no_sorry analog_does_not_prove_spacetime_hawking

end PhysProof
