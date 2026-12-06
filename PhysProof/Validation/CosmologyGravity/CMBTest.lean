import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! CMB & Cosmological Validation — Planck satellite CMB temperature and cosmological constant measurements. -/

set_option linter.style.longLine false
namespace PhysProof

def cmb_temperature : Measurement where
  experimentName := "CMB temperature (Planck 2018)"
  source := "Fixsen, ApJ 707, 916 (2009); Planck Collaboration, A&A 641, A6 (2020)"
  doi := "10.1088/0004-637X/707/2/916"
  year := 2018
  value := 27255 / 10000
  uncertainty := 6 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hubble_planck : Measurement where
  experimentName := "Hubble constant H₀ (Planck 2018)"
  source := "Planck Collaboration, A&A 641, A6 (2020)"
  doi := "10.1051/0004-6361/201833910"
  year := 2018
  value := 6736 / 100
  uncertainty := 54 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hubble_shoes : Measurement where
  experimentName := "Hubble constant H₀ (SH0ES 2022)"
  source := "Riess et al., ApJ 934, L7 (2022)"
  doi := "10.3847/2041-8213/ac5c5b"
  year := 2022
  value := 7304 / 100
  uncertainty := 104 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def dark_energy_density : Measurement where
  experimentName := "Dark energy density Ω_Λ (Planck 2018)"
  source := "Planck Collaboration, A&A 641, A6 (2020)"
  doi := "10.1051/0004-6361/201833910"
  year := 2018
  value := 6847 / 10000
  uncertainty := 73 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem cmb_temperature_positive :
    (0 : ℝ) < (cmb_temperature.value : ℝ) := by
  simp [cmb_temperature]

theorem hubble_tension_central :
    (hubble_planck.value : ℝ) < hubble_shoes.value := by
  simp [hubble_planck, hubble_shoes]; norm_num

theorem dark_energy_dominates :
    (1/2 : ℝ) < (dark_energy_density.value : ℝ) := by
  simp [dark_energy_density]; norm_num

theorem hubble_tension_disjoint :
    hubble_planck.disjointFrom hubble_shoes := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [hubble_planck, hubble_shoes]; norm_num

theorem hubble_no_common_value :
    ¬∃ x : ℝ, x ∈ hubble_planck.interval ∧ x ∈ hubble_shoes.interval :=
  Measurement.no_common_value_of_disjoint _ _ hubble_tension_disjoint

theorem hubble_tension_ge_four_sigma :
    ((48 : ℝ)/10)^2 * ((hubble_planck.uncertainty : ℝ)^2 +
        (hubble_shoes.uncertainty : ℝ)^2) ≤
      ((hubble_shoes.value : ℝ) - (hubble_planck.value : ℝ))^2 ∧
    ((hubble_shoes.value : ℝ) - (hubble_planck.value : ℝ))^2 <
      ((49 : ℝ)/10)^2 * ((hubble_planck.uncertainty : ℝ)^2 +
        (hubble_shoes.uncertainty : ℝ)^2) := by
  constructor <;>
  · simp only [hubble_planck, hubble_shoes]
    push_cast
    norm_num

theorem steady_state_falsified (T : Prop)
    (hT : T → cmb_temperature.consistentWith (Set.Icc 0 (1/2))) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [cmb_temperature] at this; linarith

theorem compromise_h0_inconsistent_with_planck :
    ¬ (hubble_planck.consistentWith (Set.Icc 69 71)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [hubble_planck] at this; linarith

theorem compromise_h0_inconsistent_with_shoes :
    ¬ (hubble_shoes.consistentWith (Set.Icc 69 71)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [hubble_shoes] at this; linarith

theorem compromise_h0_outside_both_intervals :
    ∀ x : ℝ, x ∈ Set.Icc (69 : ℝ) 71 →
      x ∉ hubble_planck.interval ∧ x ∉ hubble_shoes.interval := by
  intro x hx
  rw [Set.mem_Icc] at hx
  constructor <;>
    (intro hmem
     simp [Measurement.interval, hubble_planck, hubble_shoes,
       Set.mem_Icc] at hmem
     linarith)

inductive CMBTemperatureTest : Type

noncomputable instance : TestablePrediction CMBTemperatureTest where
  theoreticalBound := Set.Icc 2 (35/10)
  measurement := cmb_temperature

theorem cmbTemperatureTest_consistent :
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) := by
  change cmb_temperature.consistentWith (Set.Icc 2 (35/10))
  apply Measurement.consistentWith_Icc
  · simp [cmb_temperature]; norm_num
  · simp [cmb_temperature]; norm_num

inductive HubblePlanckTest : Type

noncomputable instance : TestablePrediction HubblePlanckTest where
  theoreticalBound := Set.Icc 60 75
  measurement := hubble_planck

theorem hubblePlanckTest_consistent :
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) := by
  change hubble_planck.consistentWith (Set.Icc 60 75)
  apply Measurement.consistentWith_Icc
  · simp [hubble_planck]; norm_num
  · simp [hubble_planck]; norm_num

inductive DarkEnergyTest : Type

noncomputable instance : TestablePrediction DarkEnergyTest where
  theoreticalBound := Set.Icc (1/2) (4/5)
  measurement := dark_energy_density

theorem darkEnergyTest_consistent :
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  change dark_energy_density.consistentWith (Set.Icc (1/2) (4/5))
  apply Measurement.consistentWith_Icc
  · simp [dark_energy_density]; norm_num
  · simp [dark_energy_density]; norm_num

inductive HubbleShoesTest : Type

noncomputable instance : TestablePrediction HubbleShoesTest where
  theoreticalBound := Set.Icc 60 75
  measurement := hubble_shoes

theorem hubbleShoesTest_consistent :
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) := by
  change hubble_shoes.consistentWith (Set.Icc 60 75)
  apply Measurement.consistentWith_Icc
  · simp [hubble_shoes]; norm_num
  · simp [hubble_shoes]; norm_num

theorem cmb_long_chain_hubble_tension_with_dark_energy_anchor :
    (hubble_shoes.value : ℝ) -
      (hubble_shoes.uncertainty : ℝ) -
    ((hubble_planck.value : ℝ) +
      (hubble_planck.uncertainty : ℝ)) ≥ 4 ∧
    (dark_energy_density.value : ℝ) -
      (dark_energy_density.uncertainty : ℝ) > (1 / 2 : ℝ) ∧
    (cmb_temperature.value : ℝ) -
      (cmb_temperature.uncertainty : ℝ) > 0 := by
  refine ⟨?_, ?_, ?_⟩
  ·
    simp [hubble_planck, hubble_shoes]; norm_num
  ·
    simp [dark_energy_density]; norm_num
  ·
    simp [cmb_temperature]; norm_num

noncomputable def flatLCDMMatterDensity (omega_lambda : ℝ) : ℝ :=
  1 - omega_lambda

noncomputable def flatLCDMDeceleration (omega_lambda : ℝ) : ℝ :=
  1 / 2 - (3 / 2 : ℝ) * omega_lambda

noncomputable def cmbRedshiftTemperature (T0 z : ℝ) : ℝ :=
  T0 * (1 + z)

theorem cmb_flat_lcdm_deceleration_matches_derived :
    (∀ ω ∈ dark_energy_density.interval,
      flatLCDMMatterDensity ω ∈ Set.Icc (3080 / 10000 : ℝ) (3226 / 10000) ∧
      flatLCDMDeceleration ω ∈ Set.Icc (-538 / 1000 : ℝ) (-5161 / 10000) ∧
      flatLCDMDeceleration ω < -1 / 2) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨?_, darkEnergyTest_consistent⟩
  intro ω hω
  rw [Measurement.interval, Set.mem_Icc] at hω
  simp only [dark_energy_density] at hω
  unfold flatLCDMMatterDensity flatLCDMDeceleration
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.mem_Icc]; constructor <;> linarith [hω.1, hω.2]
  · rw [Set.mem_Icc]; constructor <;> linarith [hω.1, hω.2]
  · linarith [hω.1]

theorem cmb_recombination_and_hubble_tension_matches_derived :
    (∀ T0 ∈ cmb_temperature.interval,
      cmbRedshiftTemperature T0 0 = T0 ∧
      cmbRedshiftTemperature T0 1090 ∈ Set.Icc (29728659 / 10000 : ℝ) (29741751 / 10000)) ∧
    hubble_planck.disjointFrom hubble_shoes ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) := by
  refine ⟨?_, hubble_tension_disjoint, cmbTemperatureTest_consistent⟩
  intro T0 hT0
  rw [Measurement.interval, Set.mem_Icc] at hT0
  simp only [cmb_temperature] at hT0
  unfold cmbRedshiftTemperature
  refine ⟨by ring, ?_⟩
  rw [Set.mem_Icc]
  constructor <;> linarith [hT0.1, hT0.2]

noncomputable def cmb_w5_matterToDarkEnergyRatio (omega_lambda : ℝ) : ℝ :=
  (1 - omega_lambda) / omega_lambda

noncomputable def cmb_w5_reducedHubble (H0 : ℝ) : ℝ :=
  H0 / 100

theorem cmb_w5_matter_dark_energy_ratio_matches_derived :
    cmb_w5_matterToDarkEnergyRatio (2 / 3) = 1 / 2 ∧
    (∀ ω ∈ dark_energy_density.interval,
      cmb_w5_matterToDarkEnergyRatio ω ∈ Set.Icc (3080 / 6920 : ℝ) (3226 / 6774) ∧
      cmb_w5_matterToDarkEnergyRatio ω < 1 / 2) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨by unfold cmb_w5_matterToDarkEnergyRatio; norm_num, ?_, darkEnergyTest_consistent⟩
  intro ω hω
  rw [Measurement.interval, Set.mem_Icc] at hω
  simp only [dark_energy_density] at hω
  unfold cmb_w5_matterToDarkEnergyRatio
  have hω_pos : (0 : ℝ) < ω := by linarith [hω.1]
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hω_pos]; linarith [hω.2]
    · rw [div_le_iff₀ hω_pos]; linarith [hω.1]
  · rw [div_lt_iff₀ hω_pos]; linarith [hω.1]

theorem cmb_w5_reduced_hubble_intervals_matches_derived :
    (∀ H_p ∈ hubble_planck.interval,
      cmb_w5_reducedHubble H_p ∈ Set.Icc (6682 / 10000 : ℝ) (6790 / 10000)) ∧
    (∀ H_s ∈ hubble_shoes.interval,
      cmb_w5_reducedHubble H_s ∈ Set.Icc (7200 / 10000 : ℝ) (7408 / 10000)) ∧
    (∀ H_p ∈ hubble_planck.interval, ∀ H_s ∈ hubble_shoes.interval,
      41 / 1000 ≤ cmb_w5_reducedHubble H_s - cmb_w5_reducedHubble H_p) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) := by
  refine ⟨?_, ?_, ?_, hubblePlanckTest_consistent, hubbleShoesTest_consistent⟩
  · intro H_p hp
    rw [Measurement.interval, Set.mem_Icc] at hp
    simp only [hubble_planck] at hp
    unfold cmb_w5_reducedHubble
    rw [Set.mem_Icc]
    constructor <;> linarith [hp.1, hp.2]
  · intro H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hs
    simp only [hubble_shoes] at hs
    unfold cmb_w5_reducedHubble
    rw [Set.mem_Icc]
    constructor <;> linarith [hs.1, hs.2]
  · intro H_p hp H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hp hs
    simp only [hubble_planck] at hp
    simp only [hubble_shoes] at hs
    unfold cmb_w5_reducedHubble
    linarith [hp.2, hs.1]

noncomputable def cmb_s987_accelTransitionCubed (omega_lambda : ℝ) : ℝ :=
  2 * omega_lambda / (1 - omega_lambda)

noncomputable def cmb_s987_physicalDarkEnergy (omega_lambda H0 : ℝ) : ℝ :=
  omega_lambda * (cmb_w5_reducedHubble H0) ^ 2

theorem cmb_s987_acceleration_transition_matches_derived :
    flatLCDMDeceleration (1 / 3) = 0 ∧
    cmb_s987_accelTransitionCubed (1 / 3) = 1 ∧
    (∀ ω ∈ dark_energy_density.interval,
      cmb_s987_accelTransitionCubed ω ∈ Set.Icc (6774 / 1613 : ℝ) (346 / 77) ∧
      ((16 / 10 : ℝ) ^ 3 < cmb_s987_accelTransitionCubed ω ∧
       cmb_s987_accelTransitionCubed ω < (166 / 100 : ℝ) ^ 3)) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨by unfold flatLCDMDeceleration; norm_num,
          by unfold cmb_s987_accelTransitionCubed; norm_num,
          ?_, darkEnergyTest_consistent⟩
  intro ω hω
  rw [Measurement.interval, Set.mem_Icc] at hω
  simp only [dark_energy_density] at hω
  unfold cmb_s987_accelTransitionCubed
  have hden_pos : (0 : ℝ) < 1 - ω := by linarith [hω.2]
  have hlo : (6774 / 1613 : ℝ) ≤ 2 * ω / (1 - ω) := by
    rw [le_div_iff₀ hden_pos]; linarith [hω.1]
  have hhi : 2 * ω / (1 - ω) ≤ (346 / 77 : ℝ) := by
    rw [div_le_iff₀ hden_pos]; linarith [hω.2]
  refine ⟨⟨hlo, hhi⟩, ?_, ?_⟩ <;> linarith

theorem cmb_s987_physical_dark_energy_and_equality_temp_matches_derived :
    (∀ ω ∈ dark_energy_density.interval, ∀ H_p ∈ hubble_planck.interval,
      cmb_s987_physicalDarkEnergy ω H_p ∈ Set.Icc (302 / 1000 : ℝ) (320 / 1000)) ∧
    (∀ T0 ∈ cmb_temperature.interval,
      cmbRedshiftTemperature T0 3402 ∈ Set.Icc (92728347 / 10000 : ℝ) (92769183 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) := by
  refine ⟨?_, ?_, cmbTemperatureTest_consistent, hubblePlanckTest_consistent⟩
  · intro ω hω H_p hp
    rw [Measurement.interval, Set.mem_Icc] at hω hp
    simp only [dark_energy_density] at hω
    simp only [hubble_planck] at hp
    unfold cmb_s987_physicalDarkEnergy cmb_w5_reducedHubble
    have hsq_lo : (6682 / 10000 : ℝ) ^ 2 ≤ (H_p / 100) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hp.1]) 2
    have hsq_hi : (H_p / 100) ^ 2 ≤ (6790 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hp.1]) (by linarith [hp.2]) 2
    have hω_lo : (6774 / 10000 : ℝ) ≤ ω := by linarith [hω.1]
    have hω_hi : ω ≤ (6920 / 10000 : ℝ) := by linarith [hω.2]
    have hmul_lo : (6774 / 10000 : ℝ) * (6682 / 10000) ^ 2 ≤ ω * (H_p / 100) ^ 2 :=
      mul_le_mul hω_lo hsq_lo (by positivity) (by linarith [hω_lo])
    have hmul_hi : ω * (H_p / 100) ^ 2 ≤ (6920 / 10000 : ℝ) * (6790 / 10000) ^ 2 :=
      mul_le_mul hω_hi hsq_hi (by positivity) (by norm_num)
    rw [Set.mem_Icc]
    constructor <;> linarith
  · intro T0 hT0
    rw [Measurement.interval, Set.mem_Icc] at hT0
    simp only [cmb_temperature] at hT0
    unfold cmbRedshiftTemperature
    rw [Set.mem_Icc]
    constructor <;> linarith [hT0.1, hT0.2]

example : flatLCDMDeceleration (2 / 3) = -1 / 2 := by
  unfold flatLCDMDeceleration; norm_num

example : cmb_w5_matterToDarkEnergyRatio (2 / 3) = 1 / 2 :=
  cmb_w5_matter_dark_energy_ratio_matches_derived.1

noncomputable def cmb_s991_physicalMatterDensity (omega_lambda H0 : ℝ) : ℝ :=
  flatLCDMMatterDensity omega_lambda * (cmb_w5_reducedHubble H0) ^ 2

noncomputable def cmb_s991_hubbleCriticalDensityRatio (H_late H_early : ℝ) : ℝ :=
  (H_late / H_early) ^ 2

theorem cmb_s991_physical_matter_density_and_flatness_sum_matches_derived :
    (∀ omega_lambda H0 : ℝ,
      cmb_s991_physicalMatterDensity omega_lambda H0 +
        cmb_s987_physicalDarkEnergy omega_lambda H0 =
        (cmb_w5_reducedHubble H0) ^ 2) ∧
    (∀ omega_lambda : ℝ, omega_lambda ≠ 0 → 1 - omega_lambda ≠ 0 →
      cmb_s987_accelTransitionCubed omega_lambda *
        cmb_w5_matterToDarkEnergyRatio omega_lambda = 2) ∧
    (∀ ω ∈ dark_energy_density.interval, ∀ H_p ∈ hubble_planck.interval,
      cmb_s991_physicalMatterDensity ω H_p ∈ Set.Icc (137 / 1000 : ℝ) (149 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) := by
  refine ⟨?_, ?_, ?_, darkEnergyTest_consistent, hubblePlanckTest_consistent⟩
  · intro omega_lambda H0
    unfold cmb_s991_physicalMatterDensity cmb_s987_physicalDarkEnergy flatLCDMMatterDensity
    ring
  · intro omega_lambda h0 h1
    unfold cmb_s987_accelTransitionCubed cmb_w5_matterToDarkEnergyRatio
    field_simp [h0, h1]
  · intro ω hω H_p hp
    rw [Measurement.interval, Set.mem_Icc] at hω hp
    simp only [dark_energy_density] at hω
    simp only [hubble_planck] at hp
    unfold cmb_s991_physicalMatterDensity flatLCDMMatterDensity cmb_w5_reducedHubble
    have hsq_lo : (6682 / 10000 : ℝ) ^ 2 ≤ (H_p / 100) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [hp.1]) 2
    have hsq_hi : (H_p / 100) ^ 2 ≤ (6790 / 10000 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hp.1]) (by linarith [hp.2]) 2
    have hm_lo : (3080 / 10000 : ℝ) ≤ 1 - ω := by linarith [hω.2]
    have hm_hi : 1 - ω ≤ (3226 / 10000 : ℝ) := by linarith [hω.1]
    have hmul_lo : (3080 / 10000 : ℝ) * (6682 / 10000) ^ 2 ≤ (1 - ω) * (H_p / 100) ^ 2 :=
      mul_le_mul hm_lo hsq_lo (by positivity) (by linarith [hm_lo])
    have hmul_hi : (1 - ω) * (H_p / 100) ^ 2 ≤ (3226 / 10000 : ℝ) * (6790 / 10000) ^ 2 :=
      mul_le_mul hm_hi hsq_hi (by positivity) (by norm_num)
    rw [Set.mem_Icc]
    constructor <;> linarith

theorem cmb_s991_hubble_critical_density_ratio_and_reionization_temp_matches_derived :
    (∀ H_s H_p : ℝ,
      cmb_s991_hubbleCriticalDensityRatio
        (cmb_w5_reducedHubble H_s) (cmb_w5_reducedHubble H_p) =
        cmb_s991_hubbleCriticalDensityRatio H_s H_p) ∧
    (∀ H_p ∈ hubble_planck.interval, ∀ H_s ∈ hubble_shoes.interval,
      cmb_s991_hubbleCriticalDensityRatio H_s H_p ∈
        Set.Icc (112 / 100 : ℝ) (123 / 100)) ∧
    (∀ T0 ∈ cmb_temperature.interval,
      cmbRedshiftTemperature T0 (77 / 10) ∈
        Set.Icc (2370663 / 100000 : ℝ) (2371707 / 100000)) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) := by
  refine ⟨?_, ?_, ?_, cmbTemperatureTest_consistent, hubbleShoesTest_consistent⟩
  · intro H_s H_p
    unfold cmb_s991_hubbleCriticalDensityRatio cmb_w5_reducedHubble
    have hdiv : (H_s / 100) / (H_p / 100) = H_s / H_p := by ring
    rw [hdiv]
  · intro H_p hp H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hp hs
    simp only [hubble_planck] at hp
    simp only [hubble_shoes] at hs
    unfold cmb_s991_hubbleCriticalDensityRatio
    have hp_pos : (0 : ℝ) < H_p := by linarith [hp.1]
    have hrat_lo : (7200 / 6790 : ℝ) ≤ H_s / H_p := by
      rw [le_div_iff₀ hp_pos]; linarith [hs.1, hp.2]
    have hrat_hi : H_s / H_p ≤ (7408 / 6682 : ℝ) := by
      rw [div_le_iff₀ hp_pos]; linarith [hs.2, hp.1]
    have hsq_lo : (7200 / 6790 : ℝ) ^ 2 ≤ (H_s / H_p) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hrat_lo 2
    have hsq_hi : (H_s / H_p) ^ 2 ≤ (7408 / 6682 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [hrat_lo]) hrat_hi 2
    rw [Set.mem_Icc]
    constructor <;> linarith
  · intro T0 hT0
    rw [Measurement.interval, Set.mem_Icc] at hT0
    simp only [cmb_temperature] at hT0
    unfold cmbRedshiftTemperature
    rw [Set.mem_Icc]
    constructor <;> linarith [hT0.1, hT0.2]

noncomputable def cmb_s995_omegaLambdaFromDeceleration (q0 : ℝ) : ℝ :=
  (1 - 2 * q0) / 3

noncomputable def cmb_s995_decelerationFromRatio (r_mL : ℝ) : ℝ :=
  (r_mL - 2) / (2 * (1 + r_mL))

noncomputable def cmb_s995_scaleFactorFromRedshift (z : ℝ) : ℝ :=
  1 / (1 + z)

theorem cmb_s995_deceleration_inversion_and_ratio_parametrization_matches_derived :
    (∀ ω : ℝ, cmb_s995_omegaLambdaFromDeceleration (flatLCDMDeceleration ω) = ω) ∧
    (∀ q0 : ℝ, flatLCDMDeceleration (cmb_s995_omegaLambdaFromDeceleration q0) = q0) ∧
    (∀ ω : ℝ, ω ≠ 0 →
      cmb_s995_decelerationFromRatio (cmb_w5_matterToDarkEnergyRatio ω) =
        flatLCDMDeceleration ω) ∧
    (∀ q0 ∈ Set.Icc (-5380 / 10000 : ℝ) (-5161 / 10000),
      cmb_s995_omegaLambdaFromDeceleration q0 ∈ dark_energy_density.interval) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨?_, ?_, ?_, ?_, darkEnergyTest_consistent⟩
  · intro ω
    unfold cmb_s995_omegaLambdaFromDeceleration flatLCDMDeceleration
    ring
  · intro q0
    unfold flatLCDMDeceleration cmb_s995_omegaLambdaFromDeceleration
    ring
  · intro ω hω
    unfold cmb_s995_decelerationFromRatio cmb_w5_matterToDarkEnergyRatio flatLCDMDeceleration
    have hsum : 1 + (1 - ω) / ω = 1 / ω := by
      field_simp [hω]
      ring
    rw [hsum]
    field_simp [hω]
    ring
  · intro q0 hq0
    rw [Set.mem_Icc] at hq0
    rw [Measurement.interval, Set.mem_Icc]
    simp only [dark_energy_density]
    unfold cmb_s995_omegaLambdaFromDeceleration
    constructor <;> linarith [hq0.1, hq0.2]

theorem cmb_s995_scale_factor_temperature_invariance_and_hubble_fractional_shift_matches_derived :
    (∀ T0 z : ℝ, 1 + z ≠ 0 →
      cmbRedshiftTemperature T0 z * cmb_s995_scaleFactorFromRedshift z = T0) ∧
    cmb_s995_scaleFactorFromRedshift 1089 = 1 / 1090 ∧
    (∀ H_p ∈ hubble_planck.interval, ∀ H_s ∈ hubble_shoes.interval,
      (H_s - H_p) / H_p ∈ Set.Icc (410 / 6790 : ℝ) (726 / 6682)) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) := by
  refine ⟨?_, by unfold cmb_s995_scaleFactorFromRedshift; norm_num,
    ?_, cmbTemperatureTest_consistent, hubblePlanckTest_consistent⟩
  · intro T0 z hz
    unfold cmbRedshiftTemperature cmb_s995_scaleFactorFromRedshift
    field_simp [hz]
  · intro H_p hp H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hp hs
    simp only [hubble_planck] at hp
    simp only [hubble_shoes] at hs
    have hp_pos : (0 : ℝ) < H_p := by linarith [hp.1]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hp_pos]; linarith [hs.1, hp.2]
    · rw [div_le_iff₀ hp_pos]; linarith [hs.2, hp.1]

noncomputable def cmb_s999_omegaLambdaFromMatterRatio (r_mL : ℝ) : ℝ :=
  1 / (1 + r_mL)

noncomputable def cmb_s999_redshiftFromScaleFactor (a : ℝ) : ℝ :=
  1 / a - 1

theorem cmb_s999_matter_ratio_inversion_and_density_excess_matches_derived :
    (∀ ω : ℝ, ω ≠ 0 →
      cmb_s999_omegaLambdaFromMatterRatio (cmb_w5_matterToDarkEnergyRatio ω) = ω) ∧
    (∀ r_mL : ℝ, 1 + r_mL ≠ 0 →
      cmb_w5_matterToDarkEnergyRatio (cmb_s999_omegaLambdaFromMatterRatio r_mL) = r_mL) ∧
    (∀ ω H0 : ℝ,
      cmb_s987_physicalDarkEnergy ω H0 - cmb_s991_physicalMatterDensity ω H0 =
        (2 * ω - 1) * (cmb_w5_reducedHubble H0) ^ 2) ∧
    (∀ ω ∈ dark_energy_density.interval,
      ω - flatLCDMMatterDensity ω ∈ Set.Icc (3548 / 10000 : ℝ) (3840 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨?_, ?_, ?_, ?_, darkEnergyTest_consistent⟩
  · intro ω hω
    unfold cmb_s999_omegaLambdaFromMatterRatio cmb_w5_matterToDarkEnergyRatio
    have hsum : 1 + (1 - ω) / ω = 1 / ω := by
      field_simp [hω]
      ring
    rw [hsum, one_div_one_div]
  · intro r_mL hr
    unfold cmb_w5_matterToDarkEnergyRatio cmb_s999_omegaLambdaFromMatterRatio
    have hsub : 1 - 1 / (1 + r_mL) = r_mL / (1 + r_mL) := by
      field_simp [hr]
      ring
    rw [hsub]
    field_simp [hr]
  · intro ω H0
    unfold cmb_s987_physicalDarkEnergy cmb_s991_physicalMatterDensity flatLCDMMatterDensity
    ring
  · intro ω hω
    rw [Measurement.interval, Set.mem_Icc] at hω
    simp only [dark_energy_density] at hω
    unfold flatLCDMMatterDensity
    rw [Set.mem_Icc]
    constructor <;> linarith [hω.1, hω.2]

theorem cmb_s999_scale_factor_redshift_roundtrip_and_hubble_ratio_matches_derived :
    (∀ z : ℝ, 1 + z ≠ 0 →
      cmb_s999_redshiftFromScaleFactor (cmb_s995_scaleFactorFromRedshift z) = z) ∧
    (∀ a : ℝ, a ≠ 0 →
      cmb_s995_scaleFactorFromRedshift (cmb_s999_redshiftFromScaleFactor a) = a ∧
      ∀ T0 : ℝ, cmbRedshiftTemperature T0 (cmb_s999_redshiftFromScaleFactor a) = T0 / a) ∧
    (∀ H_p ∈ hubble_planck.interval, ∀ H_s ∈ hubble_shoes.interval,
      H_s / H_p ∈ Set.Icc (7200 / 6790 : ℝ) (7408 / 6682) ∧
      H_s - H_p ∈ Set.Icc (410 / 100 : ℝ) (726 / 100)) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) := by
  refine ⟨?_, ?_, ?_, hubblePlanckTest_consistent, hubbleShoesTest_consistent⟩
  · intro z hz
    unfold cmb_s999_redshiftFromScaleFactor cmb_s995_scaleFactorFromRedshift
    rw [one_div_one_div]
    ring
  · intro a ha
    unfold cmb_s995_scaleFactorFromRedshift cmb_s999_redshiftFromScaleFactor
      cmbRedshiftTemperature
    have hsum : 1 + (1 / a - 1) = 1 / a := by ring
    rw [hsum, one_div_one_div]
    refine ⟨rfl, fun T0 => by ring⟩
  · intro H_p hp H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hp hs
    simp only [hubble_planck] at hp
    simp only [hubble_shoes] at hs
    have hp_pos : (0 : ℝ) < H_p := by linarith [hp.1]
    refine ⟨?_, ⟨by linarith [hs.1, hp.2], by linarith [hs.2, hp.1]⟩⟩
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hp_pos]; linarith [hs.1, hp.2]
    · rw [div_le_iff₀ hp_pos]; linarith [hs.2, hp.1]

noncomputable def cmb_s1003_matterRatioFromDeceleration (q0 : ℝ) : ℝ :=
  (2 + 2 * q0) / (1 - 2 * q0)

noncomputable def cmb_s1003_redshiftFromTemperatures (T0 Tz : ℝ) : ℝ :=
  Tz / T0 - 1

theorem cmb_s1003_deceleration_matter_ratio_involution_and_omega_m_recovery_matches_derived :
    (∀ q0 : ℝ, 1 - 2 * q0 ≠ 0 →
      cmb_w5_matterToDarkEnergyRatio (cmb_s995_omegaLambdaFromDeceleration q0) =
        cmb_s1003_matterRatioFromDeceleration q0) ∧
    (∀ r_mL : ℝ, 1 + r_mL ≠ 0 →
      cmb_s1003_matterRatioFromDeceleration (cmb_s995_decelerationFromRatio r_mL) = r_mL) ∧
    (∀ q0 : ℝ, 1 - 2 * q0 ≠ 0 →
      cmb_s995_decelerationFromRatio (cmb_s1003_matterRatioFromDeceleration q0) = q0) ∧
    (∀ q0 ∈ Set.Icc (-5380 / 10000 : ℝ) (-5161 / 10000),
      flatLCDMMatterDensity (cmb_s995_omegaLambdaFromDeceleration q0) ∈
        Set.Icc (3080 / 10000 : ℝ) (3226 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨?_, ?_, ?_, ?_, darkEnergyTest_consistent⟩
  · intro q0 hq0
    unfold cmb_w5_matterToDarkEnergyRatio cmb_s995_omegaLambdaFromDeceleration
      cmb_s1003_matterRatioFromDeceleration
    field_simp [hq0]
    ring
  · intro r_mL hr
    unfold cmb_s1003_matterRatioFromDeceleration cmb_s995_decelerationFromRatio
    have hnum : 2 + 2 * ((r_mL - 2) / (2 * (1 + r_mL))) = 6 * r_mL / (2 * (1 + r_mL)) := by
      field_simp [hr]
      ring
    have hden : 1 - 2 * ((r_mL - 2) / (2 * (1 + r_mL))) = 6 / (2 * (1 + r_mL)) := by
      field_simp [hr]
      ring
    rw [hnum, hden]
    field_simp [hr]
  · intro q0 hq0
    unfold cmb_s995_decelerationFromRatio cmb_s1003_matterRatioFromDeceleration
    have hden : 2 * (1 + (2 + 2 * q0) / (1 - 2 * q0)) = 6 / (1 - 2 * q0) := by
      field_simp [hq0]
      ring
    have hsub : (2 + 2 * q0) / (1 - 2 * q0) - 2 = 6 * q0 / (1 - 2 * q0) := by
      field_simp [hq0]
      ring
    rw [hden, hsub]
    have hq0' : 1 - q0 * 2 ≠ 0 := by intro h; apply hq0; linarith
    field_simp [hq0, hq0']
  · intro q0 hq0
    rw [Set.mem_Icc] at hq0 ⊢
    unfold flatLCDMMatterDensity cmb_s995_omegaLambdaFromDeceleration
    constructor <;> linarith [hq0.1, hq0.2]

theorem cmb_s1003_temperature_redshift_inversion_and_hubble_inverse_ratio_matches_derived :
    (∀ T0 z : ℝ, T0 ≠ 0 →
      cmb_s1003_redshiftFromTemperatures T0 (cmbRedshiftTemperature T0 z) = z) ∧
    (∀ T0 Tz : ℝ, T0 ≠ 0 →
      cmbRedshiftTemperature T0 (cmb_s1003_redshiftFromTemperatures T0 Tz) = Tz) ∧
    (∀ T0 : ℝ, T0 ≠ 0 →
      cmb_s1003_redshiftFromTemperatures T0 (cmbRedshiftTemperature T0 1089) = 1089) ∧
    (∀ H_p ∈ hubble_planck.interval, ∀ H_s ∈ hubble_shoes.interval,
      H_p / H_s ∈ Set.Icc (6682 / 7408 : ℝ) (6790 / 7200) ∧
      (H_s - H_p) / H_s ∈ Set.Icc (410 / 7200 : ℝ) (726 / 7408)) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) := by
  have hinv1 : ∀ T0 z : ℝ, T0 ≠ 0 →
      cmb_s1003_redshiftFromTemperatures T0 (cmbRedshiftTemperature T0 z) = z := by
    intro T0 z hT0
    unfold cmb_s1003_redshiftFromTemperatures cmbRedshiftTemperature
    field_simp [hT0]
    ring
  refine ⟨hinv1, ?_, fun T0 hT0 => hinv1 T0 1089 hT0, ?_,
    cmbTemperatureTest_consistent, hubblePlanckTest_consistent, hubbleShoesTest_consistent⟩
  · intro T0 Tz hT0
    unfold cmbRedshiftTemperature cmb_s1003_redshiftFromTemperatures
    field_simp [hT0]
    ring
  · intro H_p hp H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hp hs
    simp only [hubble_planck] at hp
    simp only [hubble_shoes] at hs
    have hs_pos : (0 : ℝ) < H_s := by linarith [hs.1]
    have hs_ne : H_s ≠ 0 := ne_of_gt hs_pos
    have hlo : (6682 / 7408 : ℝ) ≤ H_p / H_s := by
      rw [le_div_iff₀ hs_pos]; linarith [hp.1, hs.2]
    have hhi : H_p / H_s ≤ (6790 / 7200 : ℝ) := by
      rw [div_le_iff₀ hs_pos]; linarith [hp.2, hs.1]
    have hsub : (H_s - H_p) / H_s = 1 - H_p / H_s := by
      field_simp [hs_ne]
    refine ⟨⟨hlo, hhi⟩, ?_⟩
    rw [hsub, Set.mem_Icc]
    constructor <;> linarith [hlo, hhi]

noncomputable def cmb_s1007_darkToMatterRatio (ω : ℝ) : ℝ :=
  ω / (1 - ω)

noncomputable def cmb_s1007_scaleFactorFromTemperatures (T0 Tz : ℝ) : ℝ :=
  T0 / Tz

theorem cmb_s1007_dark_to_matter_ratio_reciprocity_and_physical_density_quotient_matches_derived :
    (∀ ω : ℝ, ω ≠ 0 → 1 - ω ≠ 0 →
      cmb_s1007_darkToMatterRatio ω * cmb_w5_matterToDarkEnergyRatio ω = 1) ∧
    (∀ ω H0 : ℝ, 1 - ω ≠ 0 → H0 ≠ 0 →
      cmb_s987_physicalDarkEnergy ω H0 / cmb_s991_physicalMatterDensity ω H0 =
        cmb_s1007_darkToMatterRatio ω) ∧
    (∀ q0 : ℝ, 1 + q0 ≠ 0 →
      cmb_s1007_darkToMatterRatio (cmb_s995_omegaLambdaFromDeceleration q0) =
        (1 - 2 * q0) / (2 * (1 + q0))) ∧
    (∀ ω ∈ dark_energy_density.interval,
      cmb_s1007_darkToMatterRatio ω ∈ Set.Icc (3387 / 1613 : ℝ) (173 / 77)) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨?_, ?_, ?_, ?_, darkEnergyTest_consistent⟩
  · intro ω hω h1ω
    unfold cmb_s1007_darkToMatterRatio cmb_w5_matterToDarkEnergyRatio
    field_simp [hω, h1ω]
  · intro ω H0 h1ω hH0
    unfold cmb_s987_physicalDarkEnergy cmb_s991_physicalMatterDensity
      flatLCDMMatterDensity cmb_w5_reducedHubble cmb_s1007_darkToMatterRatio
    field_simp [h1ω, hH0]
  · intro q0 hq0
    unfold cmb_s1007_darkToMatterRatio cmb_s995_omegaLambdaFromDeceleration
    have hsub : 1 - (1 - 2 * q0) / 3 = 2 * (1 + q0) / 3 := by ring
    rw [hsub]
    field_simp [hq0]
  · intro ω hω
    rw [Measurement.interval, Set.mem_Icc] at hω
    simp only [dark_energy_density] at hω
    unfold cmb_s1007_darkToMatterRatio
    have hpos : (0 : ℝ) < 1 - ω := by linarith [hω.2]
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hpos]; linarith [hω.1]
    · rw [div_le_iff₀ hpos]; linarith [hω.2]

theorem cmb_s1007_temperature_scale_factor_composition_and_reduced_hubble_shift_matches_derived :
    (∀ T0 Tz : ℝ, T0 ≠ 0 → Tz ≠ 0 →
      cmb_s995_scaleFactorFromRedshift (cmb_s1003_redshiftFromTemperatures T0 Tz) =
        cmb_s1007_scaleFactorFromTemperatures T0 Tz) ∧
    (∀ T0 z : ℝ, T0 ≠ 0 → 1 + z ≠ 0 →
      cmb_s1007_scaleFactorFromTemperatures T0 (cmbRedshiftTemperature T0 z) =
        cmb_s995_scaleFactorFromRedshift z) ∧
    (∀ H_p ∈ hubble_planck.interval, ∀ H_s ∈ hubble_shoes.interval,
      cmb_w5_reducedHubble H_s - cmb_w5_reducedHubble H_p ∈
        Set.Icc (410 / 10000 : ℝ) (726 / 10000) ∧
      cmb_w5_reducedHubble H_s + cmb_w5_reducedHubble H_p ∈
        Set.Icc (13882 / 10000 : ℝ) (14198 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) ∧
    TestablePrediction.isConsistent (alpha := HubbleShoesTest) := by
  refine ⟨?_, ?_, ?_,
    cmbTemperatureTest_consistent, hubblePlanckTest_consistent, hubbleShoesTest_consistent⟩
  · intro T0 Tz hT0 hTz
    unfold cmb_s995_scaleFactorFromRedshift cmb_s1003_redshiftFromTemperatures
      cmb_s1007_scaleFactorFromTemperatures
    have hsum : 1 + (Tz / T0 - 1) = Tz / T0 := by ring
    rw [hsum, one_div_div]
  · intro T0 z hT0 hz
    unfold cmb_s1007_scaleFactorFromTemperatures cmbRedshiftTemperature
      cmb_s995_scaleFactorFromRedshift
    field_simp [hT0, hz]
  · intro H_p hp H_s hs
    rw [Measurement.interval, Set.mem_Icc] at hp hs
    simp only [hubble_planck] at hp
    simp only [hubble_shoes] at hs
    unfold cmb_w5_reducedHubble
    refine ⟨⟨by linarith [hs.1, hp.2], by linarith [hs.2, hp.1]⟩,
            ⟨by linarith [hs.1, hp.1], by linarith [hs.2, hp.2]⟩⟩

theorem cmb_s1011_dark_matter_sum_matches_derived :
    (∀ ω : ℝ, 1 - ω ≠ 0 →
      1 / (1 + cmb_s1007_darkToMatterRatio ω) = flatLCDMMatterDensity ω ∧
      cmb_s1007_darkToMatterRatio ω / (1 + cmb_s1007_darkToMatterRatio ω) = ω) ∧
    (∀ ω : ℝ, flatLCDMMatterDensity ω - flatLCDMDeceleration ω = (1 + ω) / 2) ∧
    (∀ ω ∈ dark_energy_density.interval,
      flatLCDMMatterDensity ω - flatLCDMDeceleration ω ∈
        Set.Icc (8387 / 10000 : ℝ) (8460 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := DarkEnergyTest) := by
  refine ⟨?_, fun ω => by unfold flatLCDMMatterDensity flatLCDMDeceleration; ring,
    ?_, darkEnergyTest_consistent⟩
  · intro ω h1ω
    unfold cmb_s1007_darkToMatterRatio flatLCDMMatterDensity
    have hsum : 1 + ω / (1 - ω) = 1 / (1 - ω) := by
      field_simp [h1ω]
      ring
    rw [hsum, one_div_one_div]
    refine ⟨rfl, ?_⟩
    field_simp [h1ω]
  · intro ω hω
    rw [Measurement.interval, Set.mem_Icc] at hω
    simp only [dark_energy_density] at hω
    unfold flatLCDMMatterDensity flatLCDMDeceleration
    rw [Set.mem_Icc]
    constructor <;> linarith [hω.1, hω.2]

theorem cmb_s1011_temp_scale_id_matches_derived :
    (∀ T0 Tz : ℝ, T0 ≠ 0 → Tz ≠ 0 →
      cmb_s999_redshiftFromScaleFactor (cmb_s1007_scaleFactorFromTemperatures T0 Tz) =
        cmb_s1003_redshiftFromTemperatures T0 Tz ∧
      cmb_s1007_scaleFactorFromTemperatures T0 Tz *
        cmb_s1007_scaleFactorFromTemperatures Tz T0 = 1) ∧
    (∀ T0 ∈ cmb_temperature.interval,
      cmbRedshiftTemperature T0 3402 - cmbRedshiftTemperature T0 1089 ∈
        Set.Icc (63026937 / 10000 : ℝ) (63054693 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := CMBTemperatureTest) ∧
    TestablePrediction.isConsistent (alpha := HubblePlanckTest) := by
  refine ⟨?_, ?_, cmbTemperatureTest_consistent, hubblePlanckTest_consistent⟩
  · intro T0 Tz hT0 hTz
    unfold cmb_s999_redshiftFromScaleFactor cmb_s1007_scaleFactorFromTemperatures
      cmb_s1003_redshiftFromTemperatures
    rw [one_div_div]
    refine ⟨rfl, ?_⟩
    field_simp [hT0, hTz]
  · intro T0 hT0
    rw [Measurement.interval, Set.mem_Icc] at hT0
    simp only [cmb_temperature] at hT0
    unfold cmbRedshiftTemperature
    rw [Set.mem_Icc]
    constructor <;> linarith [hT0.1, hT0.2]

assert_pure_kernel cmb_flat_lcdm_deceleration_matches_derived
assert_pure_kernel cmb_recombination_and_hubble_tension_matches_derived
assert_pure_kernel cmb_w5_matter_dark_energy_ratio_matches_derived
assert_pure_kernel cmb_w5_reduced_hubble_intervals_matches_derived
assert_pure_kernel cmb_s987_acceleration_transition_matches_derived
assert_pure_kernel cmb_s987_physical_dark_energy_and_equality_temp_matches_derived
assert_pure_kernel cmb_s991_physical_matter_density_and_flatness_sum_matches_derived
assert_pure_kernel cmb_s991_hubble_critical_density_ratio_and_reionization_temp_matches_derived
assert_pure_kernel cmb_s995_deceleration_inversion_and_ratio_parametrization_matches_derived
assert_pure_kernel cmb_s995_scale_factor_temperature_invariance_and_hubble_fractional_shift_matches_derived
assert_pure_kernel cmb_s999_matter_ratio_inversion_and_density_excess_matches_derived
assert_pure_kernel cmb_s999_scale_factor_redshift_roundtrip_and_hubble_ratio_matches_derived
assert_pure_kernel cmb_s1003_deceleration_matter_ratio_involution_and_omega_m_recovery_matches_derived
assert_pure_kernel cmb_s1003_temperature_redshift_inversion_and_hubble_inverse_ratio_matches_derived
assert_pure_kernel cmb_s1007_dark_to_matter_ratio_reciprocity_and_physical_density_quotient_matches_derived
assert_pure_kernel cmb_s1007_temperature_scale_factor_composition_and_reduced_hubble_shift_matches_derived
assert_pure_kernel cmb_s1011_dark_matter_sum_matches_derived
assert_pure_kernel cmb_s1011_temp_scale_id_matches_derived

end PhysProof
