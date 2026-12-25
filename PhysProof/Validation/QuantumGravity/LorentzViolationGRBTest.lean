import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import Mathlib.Util.AssertNoSorry

/-! Lorentz Violation GRB Test — Lorentz-invariance violation (LIV) is a generic low-energy signature of quantum gravity. The travel times in the lag examples are illustrative; the burst is much farther away. -/

set_option linter.style.longLine false

namespace PhysProof

noncomputable def livDispersion (E E_QG : ℝ) : ℝ := 1 - E / E_QG

theorem livDispersion_le_one (E E_QG : ℝ) (hE : 0 ≤ E) (hQ : 0 < E_QG) :
    livDispersion E E_QG ≤ 1 := by
  unfold livDispersion
  have hdiv : 0 ≤ E / E_QG := div_nonneg hE (le_of_lt hQ)
  linarith

theorem livDispersion_deviation (E E_QG : ℝ) :
    1 - livDispersion E E_QG = E / E_QG := by
  unfold livDispersion; ring

theorem livDispersion_recovers_at_zero_energy (E_QG : ℝ) :
    livDispersion 0 E_QG = 1 := by
  unfold livDispersion; simp

theorem livDispersion_deviation_antitone (E E_QG1 E_QG2 : ℝ)
    (hE : 0 ≤ E) (h1 : 0 < E_QG1) (h12 : E_QG1 ≤ E_QG2) :
    1 - livDispersion E E_QG2 ≤ 1 - livDispersion E E_QG1 := by
  rw [livDispersion_deviation, livDispersion_deviation]
  gcongr

def grb221009a_photon_energy : Measurement where
  experimentName := "GRB 221009A highest-energy afterglow photon (LHAASO KM2A)"
  source := "LHAASO Collaboration, Sci. Adv. 9, eadj2778 (2023)"
  doi := "10.1126/sciadv.adj2778"
  year := 2023
  value := 13
  uncertainty := 2
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def grb221009a_photon_energy_high : Measurement where
  experimentName := "GRB 221009A claimed ~251 TeV photon (contested)"
  source := "Carpet-2 Collaboration, ATel 15669 (2022), contested"
  doi := ""
  year := 2022
  value := 251
  uncertainty := 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def grb221009a_time_lag_bound : Measurement where
  experimentName := "GRB 221009A energy-dependent time-lag bound"
  source := "LHAASO Collaboration, Phys. Rev. Lett. 133, 071501 (2024)"
  doi := "10.1103/PhysRevLett.133.071501"
  year := 2024
  value := 0
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def eqg_lower_bound_linear : Measurement where
  experimentName := "Linear QG energy scale lower bound E_QG,1 in 10^18 GeV, subluminal, 95% CL (GRB 221009A)"
  source := "LHAASO Collaboration, Phys. Rev. Lett. 133, 071501 (2024)"
  doi := "10.1103/PhysRevLett.133.071501"
  year := 2024
  value := 100
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.energy

theorem eqg_bound_above_eight_planck_masses :
    8 * (122 / 10 : ℝ) ≤ (eqg_lower_bound_linear.value : ℝ) := by
  norm_num [eqg_lower_bound_linear]

theorem grb_photon_energies_positive :
    (0 : ℝ) < (grb221009a_photon_energy.value : ℝ) ∧
    (0 : ℝ) < (grb221009a_photon_energy_high.value : ℝ) := by
  constructor
  · norm_num [grb221009a_photon_energy]
  · norm_num [grb221009a_photon_energy_high]

theorem liv_deviation_at_grb_bound_exact :
    1 - livDispersion ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18) = 13 / 10 ^ 17 := by
  rw [livDispersion_deviation]
  norm_num [grb221009a_photon_energy, eqg_lower_bound_linear]

inductive EQGLowerBoundTest : Type

noncomputable instance : TestablePrediction EQGLowerBoundTest where
  theoreticalBound := Set.Icc 1 1000
  measurement := eqg_lower_bound_linear

theorem eqgLowerBoundTest_consistent :
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) := by
  change eqg_lower_bound_linear.consistentWith (Set.Icc 1 1000)
  apply Measurement.consistentWith_Icc
  · norm_num [eqg_lower_bound_linear]
  · norm_num [eqg_lower_bound_linear]

inductive GRBPhotonEnergyTest : Type

noncomputable instance : TestablePrediction GRBPhotonEnergyTest where
  theoreticalBound := Set.Icc 0.2 300
  measurement := grb221009a_photon_energy

theorem grbPhotonEnergyTest_consistent :
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) := by
  change grb221009a_photon_energy.consistentWith (Set.Icc 0.2 300)
  apply Measurement.consistentWith_Icc
  · norm_num [grb221009a_photon_energy]
  · norm_num [grb221009a_photon_energy]

inductive GRBPhotonEnergyHighTest : Type

noncomputable instance : TestablePrediction GRBPhotonEnergyHighTest where
  theoreticalBound := Set.Icc 10 400
  measurement := grb221009a_photon_energy_high

theorem grbPhotonEnergyHighTest_consistent :
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  change grb221009a_photon_energy_high.consistentWith (Set.Icc 10 400)
  apply Measurement.consistentWith_Icc
  · norm_num [grb221009a_photon_energy_high]
  · norm_num [grb221009a_photon_energy_high]

inductive GRBTimeLagBoundTest : Type

noncomputable instance : TestablePrediction GRBTimeLagBoundTest where
  theoreticalBound := Set.Icc (-2) 2
  measurement := grb221009a_time_lag_bound

theorem grbTimeLagBoundTest_consistent :
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  change grb221009a_time_lag_bound.consistentWith (Set.Icc (-2) 2)
  apply Measurement.consistentWith_Icc
  · norm_num [grb221009a_time_lag_bound]
  · norm_num [grb221009a_time_lag_bound]

theorem liv_falsifier_superluminal (T : Prop) (E E_QG : ℝ)
    (hE : 0 ≤ E) (hQ : 0 < E_QG)
    (hT : T → livDispersion E E_QG > 1) :
    ¬ T := by
  intro ht
  have h := hT ht
  have hle := livDispersion_le_one E E_QG hE hQ
  linarith

theorem liv_photon_sector_companion_to_gravity_sector :
    (speed_of_gravity.value : ℝ) = 1 :=
  gravity_speed_equals_c

noncomputable def livTimeDelay (E E_QG L_over_c : ℝ) : ℝ :=
  (1 - livDispersion E E_QG) * L_over_c

theorem liv_grb221009a_velocity_deficit_matches_derived :
    1 - livDispersion ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18) = 13 / 10 ^ 17 ∧
    (∀ E_TeV E_QG_18 : ℝ,
      E_TeV ∈ grb221009a_photon_energy.interval →
      (eqg_lower_bound_linear.value : ℝ) ≤ E_QG_18 →
      1 - livDispersion (E_TeV * 10 ^ 3) (E_QG_18 * 10 ^ 18) ∈
        Set.Icc (0 : ℝ) (3 / (2 * 10 ^ 16))) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) := by
  refine ⟨liv_deviation_at_grb_bound_exact, ?_,
    grbPhotonEnergyTest_consistent, eqgLowerBoundTest_consistent⟩
  intro E_TeV E_QG_18 hE hQ
  rw [Measurement.interval, Set.mem_Icc] at hE
  simp only [grb221009a_photon_energy] at hE
  simp only [eqg_lower_bound_linear] at hQ
  norm_num at hE hQ
  rw [livDispersion_deviation, Set.mem_Icc]
  have hQ_pos : (0 : ℝ) < E_QG_18 * 10 ^ 18 := by nlinarith
  have hE_nn : (0 : ℝ) ≤ E_TeV * 10 ^ 3 := by nlinarith
  refine ⟨div_nonneg hE_nn hQ_pos.le, ?_⟩
  rw [div_le_iff₀ hQ_pos]
  nlinarith

theorem liv_grb221009a_time_delay_matches_derived :
    (∀ E_QG L_over_c : ℝ, livTimeDelay 0 E_QG L_over_c = 0) ∧
    (∀ E_TeV E_QG_18 L_over_c : ℝ,
      E_TeV ∈ grb221009a_photon_energy.interval →
      (eqg_lower_bound_linear.value : ℝ) ≤ E_QG_18 →
      L_over_c ∈ Set.Icc (0 : ℝ) (8 * 10 ^ 14) →
      livTimeDelay (E_TeV * 10 ^ 3) (E_QG_18 * 10 ^ 18) L_over_c ∈
        grb221009a_time_lag_bound.interval) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, grbTimeLagBoundTest_consistent⟩
  · intro E_QG L_over_c
    unfold livTimeDelay
    rw [livDispersion_recovers_at_zero_energy]
    ring
  · intro E_TeV E_QG_18 L_over_c hE hQ hL
    have hdef := (liv_grb221009a_velocity_deficit_matches_derived.2.1 E_TeV E_QG_18 hE hQ)
    rw [Set.mem_Icc] at hdef hL
    rw [Measurement.interval, Set.mem_Icc]
    simp only [grb221009a_time_lag_bound]
    have hnn : (0 : ℝ) ≤ livTimeDelay (E_TeV * 10 ^ 3) (E_QG_18 * 10 ^ 18) L_over_c :=
      mul_nonneg hdef.1 hL.1
    have hup : livTimeDelay (E_TeV * 10 ^ 3) (E_QG_18 * 10 ^ 18) L_over_c ≤ 1 := by
      calc livTimeDelay (E_TeV * 10 ^ 3) (E_QG_18 * 10 ^ 18) L_over_c
        _ ≤ (3 / (2 * 10 ^ 16 : ℝ)) * (8 * 10 ^ 14) := mul_le_mul hdef.2 hL.2 hL.1 (by norm_num)
        _ ≤ 1 := by norm_num
    have hlo : ((0 : ℚ) : ℝ) - ((1 : ℚ) : ℝ) = -1 := by norm_num
    have hhi : ((0 : ℚ) : ℝ) + ((1 : ℚ) : ℝ) = 1 := by norm_num
    exact ⟨by linarith, by linarith⟩

noncomputable def lv_grb_w5_eqgLowerBoundFromLag (E delta_t L_over_c : ℝ) : ℝ :=
  E * L_over_c / delta_t

noncomputable def lv_grb_w5_highEnergyVelocityDeficit (E_TeV E_QG_18 : ℝ) : ℝ :=
  1 - livDispersion (E_TeV * 10 ^ 3) (E_QG_18 * 10 ^ 18)

theorem lv_grb_w5_eqg_inversion_below_published_limit :
    lv_grb_w5_eqgLowerBoundFromLag
        ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        (grb221009a_time_lag_bound.uncertainty : ℝ) (10 ^ 15) = 13 * 10 ^ 18 ∧
    (15 * 10 ^ 18 : ℝ) < (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18 ∧
    (∀ E_TeV ∈ grb221009a_photon_energy.interval,
      lv_grb_w5_eqgLowerBoundFromLag (E_TeV * 10 ^ 3)
        (grb221009a_time_lag_bound.uncertainty : ℝ) (10 ^ 15) ∈
        Set.Icc (11 * 10 ^ 18 : ℝ) (15 * 10 ^ 18)) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · unfold lv_grb_w5_eqgLowerBoundFromLag
    simp [grb221009a_photon_energy, grb221009a_time_lag_bound]
    norm_num
  · simp [eqg_lower_bound_linear]
    norm_num
  · intro E_TeV hE
    rw [Measurement.interval, Set.mem_Icc] at hE
    simp only [grb221009a_photon_energy] at hE
    unfold lv_grb_w5_eqgLowerBoundFromLag
    simp only [grb221009a_time_lag_bound]
    rw [Set.mem_Icc]
    push_cast at hE ⊢
    constructor <;> linarith [hE.1, hE.2]

theorem lv_grb_w5_high_energy_velocity_deficit_matches_derived :
    lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy_high.value : ℝ)
        (eqg_lower_bound_linear.value : ℝ) = 251 / 10 ^ 17 ∧
    (∀ E_TeV E_QG_18 : ℝ,
      E_TeV ∈ grb221009a_photon_energy_high.interval →
      (eqg_lower_bound_linear.value : ℝ) ≤ E_QG_18 →
      lv_grb_w5_highEnergyVelocityDeficit E_TeV E_QG_18 ∈
        Set.Icc (0 : ℝ) (261 / 10 ^ 17)) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) := by
  refine ⟨?_, ?_, grbPhotonEnergyHighTest_consistent, eqgLowerBoundTest_consistent⟩
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    norm_num
  · intro E_TeV E_QG_18 hE hQ
    rw [Measurement.interval, Set.mem_Icc] at hE
    simp only [grb221009a_photon_energy_high] at hE
    simp only [eqg_lower_bound_linear] at hQ
    norm_num at hE hQ
    unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation, Set.mem_Icc]
    have hQ_pos : (0 : ℝ) < E_QG_18 * 10 ^ 18 := by nlinarith
    have hE_nn : (0 : ℝ) ≤ E_TeV * 10 ^ 3 := by nlinarith
    refine ⟨div_nonneg hE_nn hQ_pos.le, ?_⟩
    rw [div_le_iff₀ hQ_pos]
    nlinarith

example : lv_grb_w5_eqgLowerBoundFromLag (13 * 10 ^ 3) 1 (10 ^ 15) = 13 * 10 ^ 18 := by
  unfold lv_grb_w5_eqgLowerBoundFromLag; norm_num

assert_pure_kernel liv_grb221009a_velocity_deficit_matches_derived
assert_pure_kernel liv_grb221009a_time_delay_matches_derived
assert_pure_kernel lv_grb_w5_eqg_inversion_below_published_limit
assert_pure_kernel lv_grb_w5_high_energy_velocity_deficit_matches_derived

noncomputable def lv_grb_s988_differentialTimeDelay (E_hi E_lo E_QG L_over_c : ℝ) : ℝ :=
  livTimeDelay E_hi E_QG L_over_c - livTimeDelay E_lo E_QG L_over_c

theorem lv_grb_s988_differential_channel_lag_matches_derived :
    (∀ E_hi E_lo E_QG L_over_c : ℝ,
      lv_grb_s988_differentialTimeDelay E_hi E_lo E_QG L_over_c =
        ((E_hi - E_lo) / E_QG) * L_over_c) ∧
    lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy_high.value : ℝ)
        (eqg_lower_bound_linear.value : ℝ) -
      lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy.value : ℝ)
        (eqg_lower_bound_linear.value : ℝ) = 119 / (5 * 10 ^ 16) ∧
    (∀ E_lo ∈ grb221009a_photon_energy.interval,
      ∀ E_hi ∈ grb221009a_photon_energy_high.interval,
        lv_grb_w5_highEnergyVelocityDeficit E_lo (eqg_lower_bound_linear.value : ℝ) <
        lv_grb_w5_highEnergyVelocityDeficit E_hi (eqg_lower_bound_linear.value : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  refine ⟨?_, ?_, ?_, grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent⟩
  · intro E_hi E_lo E_QG L_over_c
    unfold lv_grb_s988_differentialTimeDelay livTimeDelay livDispersion
    ring
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation, livDispersion_deviation]
    simp [grb221009a_photon_energy_high, grb221009a_photon_energy, eqg_lower_bound_linear]
    norm_num
  · intro E_lo hlo E_hi hhi
    rw [Measurement.interval, Set.mem_Icc] at hlo hhi
    simp only [grb221009a_photon_energy] at hlo
    simp only [grb221009a_photon_energy_high] at hhi
    unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [eqg_lower_bound_linear]
    push_cast at hlo hhi ⊢
    linarith [hlo.2, hhi.1]

theorem lv_grb_s988_tenfold_scale_comparison_matches_derived :
    (∀ E E_QG L_over_c : ℝ,
      livTimeDelay E (10 * E_QG) L_over_c = (1 / 10) * livTimeDelay E E_QG L_over_c) ∧
    lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy.value : ℝ)
        (10 * (eqg_lower_bound_linear.value : ℝ)) = 13 / 10 ^ 18 ∧
    lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy_high.value : ℝ)
        (10 * (eqg_lower_bound_linear.value : ℝ)) = 251 / 10 ^ 18 ∧
    (10 * (eqg_lower_bound_linear.value : ℝ)) ∈
      TestablePrediction.theoreticalBound (alpha := EQGLowerBoundTest) ∧
    (∀ E_TeV ∈ grb221009a_photon_energy_high.interval,
      ∀ L_over_c ∈ Set.Icc (0 : ℝ) (4 * 10 ^ 14),
        livTimeDelay (E_TeV * 10 ^ 3)
          (10 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18) L_over_c ∈
          grb221009a_time_lag_bound.interval) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · intro E E_QG L_over_c
    unfold livTimeDelay livDispersion
    ring
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp [grb221009a_photon_energy, eqg_lower_bound_linear]
    norm_num
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    norm_num
  · change (10 * (eqg_lower_bound_linear.value : ℝ)) ∈ Set.Icc (1 : ℝ) 1000
    rw [Set.mem_Icc]
    simp [eqg_lower_bound_linear]
    norm_num
  · intro E_TeV hE L_over_c hL
    rw [Measurement.interval, Set.mem_Icc] at hE
    rw [Set.mem_Icc] at hL
    simp only [grb221009a_photon_energy_high] at hE
    rw [Measurement.interval, Set.mem_Icc]
    simp only [grb221009a_time_lag_bound, eqg_lower_bound_linear]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    push_cast at hE ⊢
    constructor <;> nlinarith [hE.1, hE.2, hL.1, hL.2]

assert_pure_kernel lv_grb_s988_differential_channel_lag_matches_derived
assert_pure_kernel lv_grb_s988_tenfold_scale_comparison_matches_derived

theorem lv_grb_s992_differential_delay_cocycle_and_energy_ratio_matches_derived :
    (∀ E₁ E₂ E₃ E_QG L_over_c : ℝ,
      lv_grb_s988_differentialTimeDelay E₃ E₂ E_QG L_over_c +
        lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG L_over_c =
      lv_grb_s988_differentialTimeDelay E₃ E₁ E_QG L_over_c) ∧
    (∀ E₁ E₂ E_QG L_over_c : ℝ,
      lv_grb_s988_differentialTimeDelay E₁ E₂ E_QG L_over_c =
        -lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG L_over_c) ∧
    lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy_high.value : ℝ)
        (eqg_lower_bound_linear.value : ℝ) /
      lv_grb_w5_highEnergyVelocityDeficit
        (grb221009a_photon_energy.value : ℝ)
        (eqg_lower_bound_linear.value : ℝ) =
      (grb221009a_photon_energy_high.value : ℝ) /
        (grb221009a_photon_energy.value : ℝ) ∧
    (grb221009a_photon_energy_high.value : ℝ) /
      (grb221009a_photon_energy.value : ℝ) ∈ Set.Icc (1930 / 100 : ℝ) (1931 / 100) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  refine ⟨?_, ?_, ?_, ?_, grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent⟩
  · intro E₁ E₂ E₃ E_QG L_over_c
    unfold lv_grb_s988_differentialTimeDelay
    ring
  · intro E₁ E₂ E_QG L_over_c
    unfold lv_grb_s988_differentialTimeDelay
    ring
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, grb221009a_photon_energy, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    simp only [grb221009a_photon_energy_high, grb221009a_photon_energy]
    constructor <;> push_cast <;> norm_num

theorem lv_grb_s992_eqg_lower_edge_short_baseline_lag_matches_derived :
    lv_grb_w5_highEnergyVelocityDeficit
        ((grb221009a_photon_energy.value : ℝ) + grb221009a_photon_energy.uncertainty)
        (eqg_lower_bound_linear.value : ℝ) =
      3 / (2 * 10 ^ 16) ∧
    lv_grb_w5_highEnergyVelocityDeficit
        ((grb221009a_photon_energy_high.value : ℝ) + grb221009a_photon_energy_high.uncertainty)
        (eqg_lower_bound_linear.value : ℝ) =
      261 / 10 ^ 17 ∧
    livTimeDelay ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 251 / 500 ∧
    livTimeDelay ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ grb221009a_time_lag_bound.interval ∧
    lv_grb_s988_differentialTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ Set.Icc (47 / 100 : ℝ) (48 / 100) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy, eqg_lower_bound_linear]
    push_cast
    norm_num
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear, grb221009a_time_lag_bound]
    constructor <;> push_cast <;> norm_num
  · rw [Set.mem_Icc]
    unfold lv_grb_s988_differentialTimeDelay livTimeDelay
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, grb221009a_photon_energy, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num

assert_pure_kernel lv_grb_s992_differential_delay_cocycle_and_energy_ratio_matches_derived
assert_pure_kernel lv_grb_s992_eqg_lower_edge_short_baseline_lag_matches_derived

theorem lv_grb_s997_baseline_linearity_and_eqg_lower_corner_lag_matches_derived :
    (∀ E E_QG L₁ L₂ : ℝ,
      livTimeDelay E E_QG (L₁ + L₂) =
        livTimeDelay E E_QG L₁ + livTimeDelay E E_QG L₂) ∧
    (∀ E₂ E₁ E_QG L₁ L₂ : ℝ,
      lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG (L₁ + L₂) =
        lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG L₁ +
          lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG L₂) ∧
    livTimeDelay
        (((grb221009a_photon_energy_high.value : ℝ) + grb221009a_photon_energy_high.uncertainty) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 261 / 500 ∧
    livTimeDelay
        (((grb221009a_photon_energy_high.value : ℝ) + grb221009a_photon_energy_high.uncertainty) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ Set.Icc (521 / 1000 : ℝ) (523 / 1000) ∧
    livTimeDelay
        (((grb221009a_photon_energy_high.value : ℝ) + grb221009a_photon_energy_high.uncertainty) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ grb221009a_time_lag_bound.interval ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · intro E E_QG L₁ L₂
    unfold livTimeDelay
    ring
  · intro E₂ E₁ E_QG L₁ L₂
    unfold lv_grb_s988_differentialTimeDelay livTimeDelay
    ring
  · unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear, grb221009a_time_lag_bound]
    constructor <;> push_cast <;> norm_num

theorem lv_grb_s997_energy_uncertainty_band_differential_lag_matches_derived :
    (∀ E₂ E₁ E_QG : ℝ,
      lv_grb_w5_highEnergyVelocityDeficit E₂ E_QG -
        lv_grb_w5_highEnergyVelocityDeficit E₁ E_QG =
      lv_grb_w5_highEnergyVelocityDeficit (E₂ - E₁) E_QG) ∧
    (grb221009a_photon_energy_high.value : ℝ) -
      (grb221009a_photon_energy.value : ℝ) = 238 ∧
    (∀ E₁ ∈ grb221009a_photon_energy.interval,
      ∀ E₂ ∈ grb221009a_photon_energy_high.interval,
        E₂ - E₁ ∈ Set.Icc (226 : ℝ) 250 ∧
        lv_grb_s988_differentialTimeDelay
          (E₂ * 10 ^ 3) (E₁ * 10 ^ 3)
          ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
          (2 * 10 ^ 14) ∈ Set.Icc (452 / 1000 : ℝ) (500 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  refine ⟨?_, ?_, ?_, grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent⟩
  · intro E₂ E₁ E_QG
    unfold lv_grb_w5_highEnergyVelocityDeficit livDispersion
    ring
  · simp only [grb221009a_photon_energy_high, grb221009a_photon_energy]
    push_cast
    norm_num
  · intro E₁ hE₁ E₂ hE₂
    rw [Measurement.interval, Set.mem_Icc] at hE₁ hE₂
    simp only [grb221009a_photon_energy] at hE₁
    simp only [grb221009a_photon_energy_high] at hE₂
    push_cast at hE₁ hE₂
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [hE₁.1, hE₁.2, hE₂.1, hE₂.2]
    · rw [Set.mem_Icc]
      unfold lv_grb_s988_differentialTimeDelay livTimeDelay
      rw [livDispersion_deviation, livDispersion_deviation]
      simp only [eqg_lower_bound_linear]
      push_cast
      constructor <;> linarith [hE₁.1, hE₁.2, hE₂.1, hE₂.2]

assert_pure_kernel lv_grb_s997_baseline_linearity_and_eqg_lower_corner_lag_matches_derived
assert_pure_kernel lv_grb_s997_energy_uncertainty_band_differential_lag_matches_derived

theorem lv_grb_s1001_dispersion_average_and_midpoint_energy_lag_matches_derived :
    (∀ E₁ E₂ E_QG : ℝ,
      (livDispersion E₁ E_QG + livDispersion E₂ E_QG) / 2 =
        livDispersion ((E₁ + E₂) / 2) E_QG) ∧
    (∀ E₁ E₂ E_QG L_over_c : ℝ,
      (livTimeDelay E₁ E_QG L_over_c + livTimeDelay E₂ E_QG L_over_c) / 2 =
        livTimeDelay ((E₁ + E₂) / 2) E_QG L_over_c) ∧
    ((grb221009a_photon_energy.value : ℝ) +
      (grb221009a_photon_energy_high.value : ℝ)) / 2 = 132 ∧
    livTimeDelay
        ((((grb221009a_photon_energy.value : ℝ) +
          (grb221009a_photon_energy_high.value : ℝ)) / 2) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 33 / 125 ∧
    livTimeDelay
        ((((grb221009a_photon_energy.value : ℝ) +
          (grb221009a_photon_energy_high.value : ℝ)) / 2) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ Set.Icc (263 / 1000 : ℝ) (265 / 1000) ∧
    livTimeDelay
        ((((grb221009a_photon_energy.value : ℝ) +
          (grb221009a_photon_energy_high.value : ℝ)) / 2) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ grb221009a_time_lag_bound.interval ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent⟩
  · intro E₁ E₂ E_QG
    unfold livDispersion
    ring
  · intro E₁ E₂ E_QG L_over_c
    unfold livTimeDelay livDispersion
    ring
  · simp only [grb221009a_photon_energy, grb221009a_photon_energy_high]
    push_cast
    norm_num
  · unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy, grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy, grb221009a_photon_energy_high, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy, grb221009a_photon_energy_high,
               eqg_lower_bound_linear, grb221009a_time_lag_bound]
    constructor <;> push_cast <;> norm_num

theorem lv_grb_s1001_lower_edge_photon_energy_deficits_and_lag_sum_matches_derived :
    (∀ E₂ E₁ E_QG L_over_c : ℝ,
      livTimeDelay E₁ E_QG L_over_c +
        lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG L_over_c =
        livTimeDelay E₂ E_QG L_over_c) ∧
    lv_grb_w5_highEnergyVelocityDeficit
        ((grb221009a_photon_energy.value : ℝ) - grb221009a_photon_energy.uncertainty)
        (eqg_lower_bound_linear.value : ℝ) =
      11 / 10 ^ 17 ∧
    lv_grb_w5_highEnergyVelocityDeficit
        ((grb221009a_photon_energy_high.value : ℝ) - grb221009a_photon_energy_high.uncertainty)
        (eqg_lower_bound_linear.value : ℝ) =
      241 / 10 ^ 17 ∧
    lv_grb_w5_highEnergyVelocityDeficit
        ((grb221009a_photon_energy_high.value : ℝ) - grb221009a_photon_energy_high.uncertainty)
        (eqg_lower_bound_linear.value : ℝ) /
      lv_grb_w5_highEnergyVelocityDeficit
        ((grb221009a_photon_energy.value : ℝ) - grb221009a_photon_energy.uncertainty)
        (eqg_lower_bound_linear.value : ℝ) ∈
      Set.Icc (2190 / 100 : ℝ) (2191 / 100) ∧
    (∀ E₁ ∈ grb221009a_photon_energy.interval,
      ∀ E₂ ∈ grb221009a_photon_energy_high.interval,
        (E₁ + E₂) / 2 ∈ Set.Icc (126 : ℝ) 138) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · intro E₂ E₁ E_QG L_over_c
    unfold lv_grb_s988_differentialTimeDelay
    ring
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy, eqg_lower_bound_linear]
    push_cast
    norm_num
  · unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold lv_grb_w5_highEnergyVelocityDeficit
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, grb221009a_photon_energy, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · intro E₁ hE₁ E₂ hE₂
    rw [Measurement.interval, Set.mem_Icc] at hE₁ hE₂
    simp only [grb221009a_photon_energy] at hE₁
    simp only [grb221009a_photon_energy_high] at hE₂
    rw [Set.mem_Icc]
    push_cast at hE₁ hE₂
    constructor <;> linarith [hE₁.1, hE₁.2, hE₂.1, hE₂.2]

assert_pure_kernel lv_grb_s1001_dispersion_average_and_midpoint_energy_lag_matches_derived
assert_pure_kernel lv_grb_s1001_lower_edge_photon_energy_deficits_and_lag_sum_matches_derived

theorem lv_grb_s1005_convex_energy_interpolation_and_quarter_span_lag_matches_derived :
    (∀ w E₁ E₂ E_QG : ℝ,
      livDispersion (w * E₁ + (1 - w) * E₂) E_QG =
        w * livDispersion E₁ E_QG + (1 - w) * livDispersion E₂ E_QG) ∧
    (∀ w E₁ E₂ E_QG L_over_c : ℝ,
      livTimeDelay (w * E₁ + (1 - w) * E₂) E_QG L_over_c =
        w * livTimeDelay E₁ E_QG L_over_c +
          (1 - w) * livTimeDelay E₂ E_QG L_over_c) ∧
    (grb221009a_photon_energy.value : ℝ) +
      (grb221009a_photon_energy_high.value : ℝ) = 264 ∧
    livTimeDelay ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) +
      livTimeDelay ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 66 / 125 ∧
    (livTimeDelay ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) +
      livTimeDelay ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14)) ∈ Set.Icc (527 / 1000 : ℝ) (529 / 1000) ∧
    (livTimeDelay ((grb221009a_photon_energy.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) +
      livTimeDelay ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14)) ∈ grb221009a_time_lag_bound.interval ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent⟩
  · intro w E₁ E₂ E_QG
    unfold livDispersion
    ring
  · intro w E₁ E₂ E_QG L_over_c
    unfold livTimeDelay livDispersion
    ring
  · simp only [grb221009a_photon_energy, grb221009a_photon_energy_high]
    push_cast
    norm_num
  · unfold livTimeDelay
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [grb221009a_photon_energy, grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [grb221009a_photon_energy, grb221009a_photon_energy_high, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [grb221009a_photon_energy, grb221009a_photon_energy_high,
               eqg_lower_bound_linear, grb221009a_time_lag_bound]
    constructor <;> push_cast <;> norm_num

theorem lv_grb_s1005_eqg_doubled_scale_suppression_and_combined_energy_interval_matches_derived :
    (∀ E E_QG L_over_c : ℝ,
      livTimeDelay E (2 * E_QG) L_over_c = (1 / 2) * livTimeDelay E E_QG L_over_c) ∧
    livTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        (2 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 251 / 1000 ∧
    livTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        (2 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ Set.Icc (250 / 1000 : ℝ) (252 / 1000) ∧
    livTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        (2 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ grb221009a_time_lag_bound.interval ∧
    (∀ E₁ ∈ grb221009a_photon_energy.interval,
      ∀ E₂ ∈ grb221009a_photon_energy_high.interval,
        E₁ + E₂ ∈ Set.Icc (252 : ℝ) 276) ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · intro E E_QG L_over_c
    unfold livTimeDelay livDispersion
    ring
  · unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear, grb221009a_time_lag_bound]
    constructor <;> push_cast <;> norm_num
  · intro E₁ hE₁ E₂ hE₂
    rw [Measurement.interval, Set.mem_Icc] at hE₁ hE₂
    simp only [grb221009a_photon_energy] at hE₁
    simp only [grb221009a_photon_energy_high] at hE₂
    rw [Set.mem_Icc]
    push_cast at hE₁ hE₂
    constructor <;> linarith [hE₁.1, hE₁.2, hE₂.1, hE₂.2]

assert_pure_kernel lv_grb_s1005_convex_energy_interpolation_and_quarter_span_lag_matches_derived
assert_pure_kernel lv_grb_s1005_eqg_doubled_scale_suppression_and_combined_energy_interval_matches_derived

theorem lv_grb_s1009_five_eqg_scaling_matches_derived :
    (∀ E E_QG L_over_c : ℝ,
      livTimeDelay E (5 * E_QG) L_over_c = (1 / 5) * livTimeDelay E E_QG L_over_c) ∧
    (∀ E₂ E₁ E_QG L_over_c : ℝ,
      lv_grb_s988_differentialTimeDelay E₂ E₁ (5 * E_QG) L_over_c =
        (1 / 5) * lv_grb_s988_differentialTimeDelay E₂ E₁ E_QG L_over_c) ∧
    livTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        (5 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 251 / 2500 ∧
    livTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        (5 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ Set.Icc (100 / 1000 : ℝ) (101 / 1000) ∧
    livTimeDelay
        ((grb221009a_photon_energy_high.value : ℝ) * 10 ^ 3)
        (5 * (eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ grb221009a_time_lag_bound.interval ∧
    TestablePrediction.isConsistent (alpha := EQGLowerBoundTest) ∧
    TestablePrediction.isConsistent (alpha := GRBTimeLagBoundTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, eqgLowerBoundTest_consistent, grbTimeLagBoundTest_consistent⟩
  · intro E E_QG L_over_c
    unfold livTimeDelay livDispersion
    ring
  · intro E₂ E₁ E_QG L_over_c
    unfold lv_grb_s988_differentialTimeDelay livTimeDelay livDispersion
    ring
  · unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    unfold livTimeDelay
    rw [livDispersion_deviation]
    simp only [grb221009a_photon_energy_high, eqg_lower_bound_linear, grb221009a_time_lag_bound]
    constructor <;> push_cast <;> norm_num

theorem lv_grb_s1009_quartile_energy_matches_derived :
    (∀ w E₁ E₂ E₀ E_QG L_over_c : ℝ,
      lv_grb_s988_differentialTimeDelay (w * E₁ + (1 - w) * E₂) E₀ E_QG L_over_c =
        w * lv_grb_s988_differentialTimeDelay E₁ E₀ E_QG L_over_c +
          (1 - w) * lv_grb_s988_differentialTimeDelay E₂ E₀ E_QG L_over_c) ∧
    (3 * (grb221009a_photon_energy.value : ℝ) +
      (grb221009a_photon_energy_high.value : ℝ)) / 4 = 145 / 2 ∧
    ((grb221009a_photon_energy.value : ℝ) +
      3 * (grb221009a_photon_energy_high.value : ℝ)) / 4 = 383 / 2 ∧
    lv_grb_s988_differentialTimeDelay
        ((383 / 2 : ℝ) * 10 ^ 3)
        ((145 / 2 : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) = 119 / 500 ∧
    lv_grb_s988_differentialTimeDelay
        ((383 / 2 : ℝ) * 10 ^ 3)
        ((145 / 2 : ℝ) * 10 ^ 3)
        ((eqg_lower_bound_linear.value : ℝ) * 10 ^ 18)
        (2 * 10 ^ 14) ∈ Set.Icc (237 / 1000 : ℝ) (239 / 1000) ∧
    (∀ E₁ ∈ grb221009a_photon_energy.interval,
      ∀ E₂ ∈ grb221009a_photon_energy_high.interval,
        (E₂ - E₁) / 2 ∈ Set.Icc (113 : ℝ) 125) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyTest) ∧
    TestablePrediction.isConsistent (alpha := GRBPhotonEnergyHighTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    grbPhotonEnergyTest_consistent, grbPhotonEnergyHighTest_consistent⟩
  · intro w E₁ E₂ E₀ E_QG L_over_c
    unfold lv_grb_s988_differentialTimeDelay livTimeDelay livDispersion
    ring
  · simp only [grb221009a_photon_energy, grb221009a_photon_energy_high]
    push_cast
    norm_num
  · simp only [grb221009a_photon_energy, grb221009a_photon_energy_high]
    push_cast
    norm_num
  · unfold lv_grb_s988_differentialTimeDelay livTimeDelay
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [eqg_lower_bound_linear]
    push_cast
    norm_num
  · rw [Set.mem_Icc]
    unfold lv_grb_s988_differentialTimeDelay livTimeDelay
    rw [livDispersion_deviation, livDispersion_deviation]
    simp only [eqg_lower_bound_linear]
    constructor <;> push_cast <;> norm_num
  · intro E₁ hE₁ E₂ hE₂
    rw [Measurement.interval, Set.mem_Icc] at hE₁ hE₂
    simp only [grb221009a_photon_energy] at hE₁
    simp only [grb221009a_photon_energy_high] at hE₂
    rw [Set.mem_Icc]
    push_cast at hE₁ hE₂
    constructor <;> linarith [hE₁.1, hE₁.2, hE₂.1, hE₂.2]

assert_pure_kernel lv_grb_s1009_five_eqg_scaling_matches_derived
assert_pure_kernel lv_grb_s1009_quartile_energy_matches_derived

assert_no_sorry livDispersion_le_one
assert_no_sorry livDispersion_deviation
assert_no_sorry livDispersion_deviation_antitone
assert_no_sorry liv_deviation_at_grb_bound_exact
assert_no_sorry eqgLowerBoundTest_consistent
assert_no_sorry grbPhotonEnergyTest_consistent
assert_no_sorry grbPhotonEnergyHighTest_consistent
assert_no_sorry grbTimeLagBoundTest_consistent
assert_no_sorry liv_falsifier_superluminal

end PhysProof
