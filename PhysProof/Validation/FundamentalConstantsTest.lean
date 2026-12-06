import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.ParticlePhysics.AsymptoticFreedomTest
import PhysProof.Validation.ParticlePhysics.WBosonTest
import PhysProof.Physics.GUT.CouplingUnification

/-! CODATA 2022 Constants — CODATA 2022 fundamental constants with 3.1-sigma shift detection between adjustments. -/

set_option linter.style.longLine false
namespace PhysProof

def alpha_inverse_codata2022 : Measurement where
  experimentName := "Inverse fine structure constant (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 137035999177 / 1000000000
  uncertainty := 21 / 1000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha_inverse_codata2018 : Measurement where
  experimentName := "Inverse fine structure constant (CODATA 2018)"
  source := "Tiesinga et al., Rev. Mod. Phys. 93, 025010 (2021)"
  doi := "10.1103/RevModPhys.93.025010"
  year := 2021
  value := 137035999084 / 1000000000
  uncertainty := 21 / 1000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def sin2_theta_w : Measurement where
  experimentName := "Weak mixing angle sin^2(theta_W) MS-bar (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 23129 / 100000
  uncertainty := 4 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def proton_electron_mass_ratio : Measurement where
  experimentName := "Proton-to-electron mass ratio (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 1836152673426 / 1000000000
  uncertainty := 32 / 1000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def rydberg_constant : Measurement where
  experimentName := "Rydberg constant R_infinity (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 10973731568157 / 1000000
  uncertainty := 12 / 1000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gravitational_constant_scaled : Measurement where
  experimentName := "Gravitational constant G (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 667430 / 100000
  uncertainty := 15 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def proton_charge_radius : Measurement where
  experimentName := "Proton charge radius (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 84075 / 100000
  uncertainty := 64 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem alpha_inverse_2022_consistent :
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703/100) (13704/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [alpha_inverse_codata2022]; norm_num)
    (by simp [alpha_inverse_codata2022]; norm_num)

theorem alpha_inverse_2018_consistent :
    alpha_inverse_codata2018.consistentWith (Set.Icc (13703/100) (13704/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [alpha_inverse_codata2018]; norm_num)
    (by simp [alpha_inverse_codata2018]; norm_num)

theorem alpha_s_consistent :
    alpha_s_mz.consistentWith (Set.Icc (10/100) (13/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [alpha_s_mz]; norm_num)
    (by simp [alpha_s_mz]; norm_num)

theorem sin2_theta_w_consistent :
    sin2_theta_w.consistentWith (Set.Icc (22/100) (24/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [sin2_theta_w]; norm_num)
    (by simp [sin2_theta_w]; norm_num)

theorem mass_ratio_consistent :
    proton_electron_mass_ratio.consistentWith (Set.Icc 1836 1837) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [proton_electron_mass_ratio]; norm_num)
    (by simp [proton_electron_mass_ratio]; norm_num)

theorem rydberg_consistent :
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [rydberg_constant]; norm_num)
    (by simp [rydberg_constant]; norm_num)

theorem gravitational_constant_consistent :
    gravitational_constant_scaled.consistentWith (Set.Icc (667/100) (668/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [gravitational_constant_scaled]; norm_num)
    (by simp [gravitational_constant_scaled]; norm_num)

theorem proton_charge_radius_consistent :
    proton_charge_radius.consistentWith (Set.Icc (82/100) (88/100)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [proton_charge_radius]; norm_num)
    (by simp [proton_charge_radius]; norm_num)

theorem alpha_codata_shift_detected :
    alpha_inverse_codata2018.disjointFrom alpha_inverse_codata2022 :=
  Measurement.disjointFrom_of_upper_lt_lower alpha_inverse_codata2018
    alpha_inverse_codata2022
    (by simp [alpha_inverse_codata2018, alpha_inverse_codata2022]; norm_num)

theorem alpha_codata_shift_is_3_1_sigma :
    ((31 : ℝ)/10)^2 * ((alpha_inverse_codata2018.uncertainty : ℝ)^2 +
        (alpha_inverse_codata2022.uncertainty : ℝ)^2) ≤
      ((alpha_inverse_codata2022.value : ℝ) - (alpha_inverse_codata2018.value : ℝ))^2 ∧
    ((alpha_inverse_codata2022.value : ℝ) - (alpha_inverse_codata2018.value : ℝ))^2 <
      ((32 : ℝ)/10)^2 * ((alpha_inverse_codata2018.uncertainty : ℝ)^2 +
        (alpha_inverse_codata2022.uncertainty : ℝ)^2) := by
  constructor <;>
  · simp only [alpha_inverse_codata2018, alpha_inverse_codata2022]
    push_cast
    norm_num

theorem codata2022_long_chain_3_constant_1sigma_witness :
    (alpha_inverse_codata2022.value : ℝ) +
      (alpha_inverse_codata2022.uncertainty : ℝ) ≤ (137036 / 1000 : ℝ) ∧
    (proton_electron_mass_ratio.value : ℝ) +
      (proton_electron_mass_ratio.uncertainty : ℝ) ≤ (1836153 / 1000 : ℝ) ∧
    alpha_inverse_codata2018.disjointFrom alpha_inverse_codata2022 := by
  refine ⟨?_, ?_, alpha_codata_shift_detected⟩
  ·
    simp [alpha_inverse_codata2022]; norm_num
  ·
    simp [proton_electron_mass_ratio]; norm_num

noncomputable def rydbergEnergy_derived_eV : ℚ :=
  (electron_mass_mev.value * 1000000) / (alpha_inverse_codata2022.value) ^ 2 / 2

theorem rydbergEnergy_derived_consistent :
    (136056 : ℚ) / 10000 < rydbergEnergy_derived_eV ∧
      rydbergEnergy_derived_eV < (136058 : ℚ) / 10000 := by
  unfold rydbergEnergy_derived_eV
  simp only [alpha_inverse_codata2022, electron_mass_mev]
  norm_num

theorem proton_mass_chain_exact_gap :
    proton_electron_mass_ratio.value * electron_mass_mev.value
      - proton_mass_mev.value = -133787631803 / (5 * 10 ^ 19) := by
  simp only [proton_electron_mass_ratio, electron_mass_mev, proton_mass_mev]
  norm_num

theorem proton_mass_chain_within_sigma :
    |proton_electron_mass_ratio.value * electron_mass_mev.value
      - proton_mass_mev.value| < proton_mass_mev.uncertainty := by
  rw [proton_mass_chain_exact_gap]
  simp only [proton_mass_mev]
  rw [abs_lt]
  constructor <;> norm_num

theorem sin2_theta_w_msbar_above_onshell :
    sin_sq_thetaW_onshell < (sin2_theta_w.value : ℝ) - sin2_theta_w.uncertainty := by
  unfold sin_sq_thetaW_onshell
  simp only [w_boson_mass_cms, z_boson_mass_pdg, sin2_theta_w]
  push_cast
  norm_num

theorem gut_normalization_weinberg_matches_derived :
    weinbergAngle_running (alpha1_inv_mz.value : ℝ) (alpha2_inv_mz.value : ℝ) ∈
        Set.Icc ((2310 : ℝ)/10000) ((2315 : ℝ)/10000) ∧
      (sin2_theta_w.value : ℝ) ∈ Set.Icc ((2310 : ℝ)/10000) ((2315 : ℝ)/10000) := by
  constructor <;>
    simp [weinbergAngle_running, alpha1_inv_mz, alpha2_inv_mz, sin2_theta_w,
          Set.mem_Icc] <;>
    norm_num

theorem gut_normalization_swap_excluded :
    weinbergAngle_running (alpha2_inv_mz.value : ℝ) (alpha1_inv_mz.value : ℝ) ∉
      Set.Icc ((22 : ℝ)/100) ((24 : ℝ)/100) := by
  simp [weinbergAngle_running, alpha1_inv_mz, alpha2_inv_mz, Set.mem_Icc]
  norm_num

theorem measuredCouplings_inside_pdg_bands :
    measuredCouplings.α1_inv ∈ alpha1_inv_mz.interval ∧
    measuredCouplings.α2_inv ∈ alpha2_inv_mz.interval ∧
    measuredCouplings.α3_inv ∈ alpha3_inv_mz.interval := by
  refine ⟨?_, ?_, ?_⟩ <;>
    · rw [Measurement.interval, Set.mem_Icc]
      constructor <;>
        norm_num [measuredCouplings, alpha1_inv_mz, alpha2_inv_mz, alpha3_inv_mz]

theorem fund_const_rydberg_energy_matches_derived :
    ((136056 : ℚ) / 10000 < rydbergEnergy_derived_eV ∧
      rydbergEnergy_derived_eV < (136058 : ℚ) / 10000) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703/100) (13704/100)) ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) :=
  ⟨rydbergEnergy_derived_consistent,
   alpha_inverse_2022_consistent,
   rydberg_consistent⟩

assert_pure_kernel fund_const_rydberg_energy_matches_derived

theorem fund_const_proton_mass_chain_matches_derived :
    proton_electron_mass_ratio.value * electron_mass_mev.value
      - proton_mass_mev.value = -133787631803 / (5 * 10 ^ 19) ∧
    |proton_electron_mass_ratio.value * electron_mass_mev.value
      - proton_mass_mev.value| < proton_mass_mev.uncertainty ∧
    proton_electron_mass_ratio.consistentWith (Set.Icc 1836 1837) :=
  ⟨proton_mass_chain_exact_gap,
   proton_mass_chain_within_sigma,
   mass_ratio_consistent⟩

assert_pure_kernel fund_const_proton_mass_chain_matches_derived

example :
    |proton_electron_mass_ratio.value * electron_mass_mev.value
      - proton_mass_mev.value| < proton_mass_mev.uncertainty :=
  fund_const_proton_mass_chain_matches_derived.2.1

theorem fc_w7_weinberg_scheme_and_gut_limit_matches_derived :
    weinbergAngle_running (alpha1_inv_mz.value : ℝ) (alpha1_inv_mz.value : ℝ) = 3 / 8 ∧
    weinbergAngle_running (alpha1_inv_mz.value : ℝ) (alpha2_inv_mz.value : ℝ) ∈
      Set.Icc ((2310 : ℝ) / 10000) ((2315 : ℝ) / 10000) ∧
    sin_sq_thetaW_onshell < (sin2_theta_w.value : ℝ) - sin2_theta_w.uncertainty ∧
    weinbergAngle_running (alpha2_inv_mz.value : ℝ) (alpha1_inv_mz.value : ℝ) ∉
      Set.Icc ((22 : ℝ) / 100) ((24 : ℝ) / 100) ∧
    sin2_theta_w.consistentWith (Set.Icc (22 / 100) (24 / 100)) :=
  ⟨weinbergAngle_at_GUT (alpha1_inv_mz.value : ℝ) (by norm_num [alpha1_inv_mz]),
   gut_normalization_weinberg_matches_derived.1,
   sin2_theta_w_msbar_above_onshell,
   gut_normalization_swap_excluded,
   sin2_theta_w_consistent⟩

assert_pure_kernel fc_w7_weinberg_scheme_and_gut_limit_matches_derived

noncomputable def fc_w7_rydbergEnergy_2018_eV : ℚ :=
  (electron_mass_mev.value * 1000000) / (alpha_inverse_codata2018.value) ^ 2 / 2

theorem fc_w7_codata_epoch_rydberg_shift_matches_derived :
    ((136056 : ℚ) / 10000 < rydbergEnergy_derived_eV ∧
      rydbergEnergy_derived_eV < fc_w7_rydbergEnergy_2018_eV ∧
      fc_w7_rydbergEnergy_2018_eV < (136058 : ℚ) / 10000) ∧
    alpha_inverse_codata2018.disjointFrom alpha_inverse_codata2022 ∧
    (((31 : ℝ) / 10) ^ 2 * ((alpha_inverse_codata2018.uncertainty : ℝ) ^ 2 +
        (alpha_inverse_codata2022.uncertainty : ℝ) ^ 2) ≤
      ((alpha_inverse_codata2022.value : ℝ) - (alpha_inverse_codata2018.value : ℝ)) ^ 2 ∧
     ((alpha_inverse_codata2022.value : ℝ) - (alpha_inverse_codata2018.value : ℝ)) ^ 2 <
      ((32 : ℝ) / 10) ^ 2 * ((alpha_inverse_codata2018.uncertainty : ℝ) ^ 2 +
        (alpha_inverse_codata2022.uncertainty : ℝ) ^ 2)) ∧
    alpha_inverse_codata2018.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) := by
  refine ⟨?_, alpha_codata_shift_detected, alpha_codata_shift_is_3_1_sigma,
          alpha_inverse_2018_consistent, alpha_inverse_2022_consistent⟩
  unfold rydbergEnergy_derived_eV fc_w7_rydbergEnergy_2018_eV
  simp only [alpha_inverse_codata2022, alpha_inverse_codata2018, electron_mass_mev]
  norm_num

assert_pure_kernel fc_w7_codata_epoch_rydberg_shift_matches_derived

example :
    rydbergEnergy_derived_eV < fc_w7_rydbergEnergy_2018_eV :=
  fc_w7_codata_epoch_rydberg_shift_matches_derived.1.2.1

theorem fc_s990_proton_radius_and_gravity_precision_matches_derived :
    (proton_charge_radius.value - proton_charge_radius.uncertainty) - 82 / 100 =
      2011 / 100000 ∧
    88 / 100 - (proton_charge_radius.value + proton_charge_radius.uncertainty) =
      3861 / 100000 ∧
    (gravitational_constant_scaled.value - gravitational_constant_scaled.uncertainty) -
      667 / 100 = 415 / 100000 ∧
    gravitational_constant_scaled.uncertainty / gravitational_constant_scaled.value <
      proton_charge_radius.uncertainty / proton_charge_radius.value ∧
    proton_charge_radius.consistentWith (Set.Icc (82 / 100) (88 / 100)) ∧
    gravitational_constant_scaled.consistentWith (Set.Icc (667 / 100) (668 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, proton_charge_radius_consistent, gravitational_constant_consistent⟩
  · norm_num [proton_charge_radius]
  · norm_num [proton_charge_radius]
  · norm_num [gravitational_constant_scaled]
  · norm_num [gravitational_constant_scaled, proton_charge_radius]

assert_pure_kernel fc_s990_proton_radius_and_gravity_precision_matches_derived

theorem fc_s990_alpha_shift_gap_and_rydberg_invariance_matches_derived :
    rydbergEnergy_derived_eV * alpha_inverse_codata2022.value ^ 2 =
      fc_w7_rydbergEnergy_2018_eV * alpha_inverse_codata2018.value ^ 2 ∧
    rydbergEnergy_derived_eV * alpha_inverse_codata2022.value ^ 2 =
      (electron_mass_mev.value * 1000000) / 2 ∧
    (alpha_inverse_codata2022.value - alpha_inverse_codata2022.uncertainty) -
      (alpha_inverse_codata2018.value + alpha_inverse_codata2018.uncertainty) =
      51 / 1000000000 ∧
    alpha_inverse_codata2022.value - alpha_inverse_codata2018.value =
      93 / 1000000000 ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) := by
  refine ⟨?_, ?_, ?_, ?_, alpha_inverse_2022_consistent⟩
  · unfold rydbergEnergy_derived_eV fc_w7_rydbergEnergy_2018_eV
    simp only [alpha_inverse_codata2022, alpha_inverse_codata2018, electron_mass_mev]
    norm_num
  · unfold rydbergEnergy_derived_eV
    simp only [alpha_inverse_codata2022, electron_mass_mev]
    norm_num
  · norm_num [alpha_inverse_codata2022, alpha_inverse_codata2018]
  · norm_num [alpha_inverse_codata2022, alpha_inverse_codata2018]

assert_pure_kernel fc_s990_alpha_shift_gap_and_rydberg_invariance_matches_derived

theorem fc_s994_reduced_electron_rydberg_and_mass_ratio_disjointness_matches_derived :
    (1836 / 1837 : ℚ) <
      proton_electron_mass_ratio.value / (proton_electron_mass_ratio.value + 1) ∧
    proton_electron_mass_ratio.value / (proton_electron_mass_ratio.value + 1) <
      1837 / 1838 ∧
    (135982 / 10000 : ℚ) <
      rydbergEnergy_derived_eV *
        (proton_electron_mass_ratio.value / (proton_electron_mass_ratio.value + 1)) ∧
    rydbergEnergy_derived_eV *
        (proton_electron_mass_ratio.value / (proton_electron_mass_ratio.value + 1)) <
      135984 / 10000 ∧
    electron_mass_mev.disjointFrom proton_mass_mev ∧
    proton_electron_mass_ratio.consistentWith (Set.Icc 1836 1837) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) := by
  refine ⟨by norm_num [proton_electron_mass_ratio],
          by norm_num [proton_electron_mass_ratio],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev, proton_electron_mass_ratio],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev, proton_electron_mass_ratio],
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [electron_mass_mev, proton_mass_mev]; norm_num),
          mass_ratio_consistent,
          electron_mass_consistent,
          rydberg_consistent⟩

assert_pure_kernel fc_s994_reduced_electron_rydberg_and_mass_ratio_disjointness_matches_derived

theorem fc_s994_codata_alpha_harmonic_mean_and_rydberg_epoch_difference_matches_derived :
    fc_w7_rydbergEnergy_2018_eV - rydbergEnergy_derived_eV =
      ((electron_mass_mev.value * 1000000) / 2) *
        (1 / alpha_inverse_codata2018.value ^ 2 - 1 / alpha_inverse_codata2022.value ^ 2) ∧
    (18 / 10 ^ 9 : ℚ) < fc_w7_rydbergEnergy_2018_eV - rydbergEnergy_derived_eV ∧
    fc_w7_rydbergEnergy_2018_eV - rydbergEnergy_derived_eV < 19 / 10 ^ 9 ∧
    alpha_inverse_codata2018.value + alpha_inverse_codata2018.uncertainty <
      (alpha_inverse_codata2018.value + alpha_inverse_codata2022.value) / 2 ∧
    (alpha_inverse_codata2018.value + alpha_inverse_codata2022.value) / 2 <
      alpha_inverse_codata2022.value - alpha_inverse_codata2022.uncertainty ∧
    alpha_inverse_codata2018.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) := by
  refine ⟨by unfold fc_w7_rydbergEnergy_2018_eV rydbergEnergy_derived_eV; ring,
          by unfold fc_w7_rydbergEnergy_2018_eV rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022, electron_mass_mev],
          by unfold fc_w7_rydbergEnergy_2018_eV rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022, electron_mass_mev],
          by norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022],
          by norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022],
          alpha_inverse_2018_consistent,
          alpha_inverse_2022_consistent⟩

assert_pure_kernel fc_s994_codata_alpha_harmonic_mean_and_rydberg_epoch_difference_matches_derived

theorem fc_s998_hartree_atomic_energy_and_bohr_velocity_ratio_matches_derived :
    2 * rydbergEnergy_derived_eV =
      (electron_mass_mev.value * 1000000) / alpha_inverse_codata2022.value ^ 2 ∧
    (27211386 / 10 ^ 6 : ℚ) < 2 * rydbergEnergy_derived_eV ∧
    2 * rydbergEnergy_derived_eV < 27211387 / 10 ^ 6 ∧
    (27211386 / 10 ^ 6 : ℚ) < 2 * fc_w7_rydbergEnergy_2018_eV ∧
    2 * fc_w7_rydbergEnergy_2018_eV < 27211387 / 10 ^ 6 ∧
    (36 / 10 ^ 9 : ℚ) < 2 * fc_w7_rydbergEnergy_2018_eV - 2 * rydbergEnergy_derived_eV ∧
    2 * fc_w7_rydbergEnergy_2018_eV - 2 * rydbergEnergy_derived_eV < 38 / 10 ^ 9 ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) := by
  refine ⟨by unfold rydbergEnergy_derived_eV; ring,
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by unfold fc_w7_rydbergEnergy_2018_eV;
             norm_num [alpha_inverse_codata2018, electron_mass_mev],
          by unfold fc_w7_rydbergEnergy_2018_eV;
             norm_num [alpha_inverse_codata2018, electron_mass_mev],
          by unfold fc_w7_rydbergEnergy_2018_eV rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022, electron_mass_mev],
          by unfold fc_w7_rydbergEnergy_2018_eV rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022, electron_mass_mev],
          rydberg_consistent,
          alpha_inverse_2022_consistent,
          electron_mass_consistent⟩

assert_pure_kernel fc_s998_hartree_atomic_energy_and_bohr_velocity_ratio_matches_derived

theorem fc_s998_weak_to_em_coupling_ratio_and_codata_disjoint_hierarchy_matches_derived :
    alpha_inverse_codata2022.value * sin2_theta_w.value +
      alpha_inverse_codata2022.value * (1 - sin2_theta_w.value) =
      alpha_inverse_codata2022.value ∧
    (3169 / 100 : ℚ) < alpha_inverse_codata2022.value * sin2_theta_w.value ∧
    alpha_inverse_codata2022.value * sin2_theta_w.value < 3170 / 100 ∧
    (10534 / 100 : ℚ) < alpha_inverse_codata2022.value * (1 - sin2_theta_w.value) ∧
    alpha_inverse_codata2022.value * (1 - sin2_theta_w.value) < 10535 / 100 ∧
    proton_charge_radius.disjointFrom gravitational_constant_scaled ∧
    sin2_theta_w.consistentWith (Set.Icc (22 / 100) (24 / 100)) ∧
    gravitational_constant_scaled.consistentWith (Set.Icc (667 / 100) (668 / 100)) ∧
    proton_charge_radius.consistentWith (Set.Icc (82 / 100) (88 / 100)) := by
  refine ⟨by ring,
          by norm_num [alpha_inverse_codata2022, sin2_theta_w],
          by norm_num [alpha_inverse_codata2022, sin2_theta_w],
          by norm_num [alpha_inverse_codata2022, sin2_theta_w],
          by norm_num [alpha_inverse_codata2022, sin2_theta_w],
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [proton_charge_radius, gravitational_constant_scaled]; norm_num),
          sin2_theta_w_consistent,
          gravitational_constant_consistent,
          proton_charge_radius_consistent⟩

assert_pure_kernel fc_s998_weak_to_em_coupling_ratio_and_codata_disjoint_hierarchy_matches_derived

theorem fc_s1002_bohr_lyman_alpha_energy_and_reduced_mass_hydrogen_binding_matches_derived :
    (3 / 4 : ℚ) * rydbergEnergy_derived_eV =
      3 * electron_mass_mev.value * 10 ^ 6 / (8 * alpha_inverse_codata2022.value ^ 2) ∧
    (10204269 / 10 ^ 6 : ℚ) < (3 / 4 : ℚ) * rydbergEnergy_derived_eV ∧
    (3 / 4 : ℚ) * rydbergEnergy_derived_eV < 10204270 / 10 ^ 6 ∧
    (13598287 / 10 ^ 6 : ℚ) <
      rydbergEnergy_derived_eV *
        (proton_mass_mev.value / (proton_mass_mev.value + electron_mass_mev.value)) ∧
    rydbergEnergy_derived_eV *
      (proton_mass_mev.value / (proton_mass_mev.value + electron_mass_mev.value)) <
      13598288 / 10 ^ 6 ∧
    (7405 / 10 ^ 6 : ℚ) <
      rydbergEnergy_derived_eV -
        rydbergEnergy_derived_eV *
          (proton_mass_mev.value / (proton_mass_mev.value + electron_mass_mev.value)) ∧
    rydbergEnergy_derived_eV -
      rydbergEnergy_derived_eV *
        (proton_mass_mev.value / (proton_mass_mev.value + electron_mass_mev.value)) <
      7406 / 10 ^ 6 ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) ∧
    proton_mass_mev.consistentWith (Set.Icc 900 980) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) := by
  refine ⟨by unfold rydbergEnergy_derived_eV; ring,
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev, proton_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev, proton_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev, proton_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev, proton_mass_mev],
          rydberg_consistent,
          proton_mass_consistent,
          electron_mass_consistent⟩

assert_pure_kernel fc_s1002_bohr_lyman_alpha_energy_and_reduced_mass_hydrogen_binding_matches_derived

theorem fc_s1002_codata_window_slack_hierarchy_and_weinberg_tangent_bounds_matches_derived :
    (sin2_theta_w.value - sin2_theta_w.uncertainty) - 22 / 100 = 9 / 800 ∧
    24 / 100 - (sin2_theta_w.value + sin2_theta_w.uncertainty) = 867 / 100000 ∧
    (gravitational_constant_scaled.value - gravitational_constant_scaled.uncertainty) - 667 / 100 =
      83 / 20000 ∧
    668 / 100 - (gravitational_constant_scaled.value + gravitational_constant_scaled.uncertainty) =
      111 / 20000 ∧
    (proton_charge_radius.value - proton_charge_radius.uncertainty) - 82 / 100 = 2011 / 100000 ∧
    88 / 100 - (proton_charge_radius.value + proton_charge_radius.uncertainty) = 3861 / 100000 ∧
    sin2_theta_w.value / (1 - sin2_theta_w.value) = 23129 / 76871 ∧
    sin2_theta_w.consistentWith (Set.Icc (22 / 100) (24 / 100)) ∧
    gravitational_constant_scaled.consistentWith (Set.Icc (667 / 100) (668 / 100)) ∧
    proton_charge_radius.consistentWith (Set.Icc (82 / 100) (88 / 100)) := by
  refine ⟨by norm_num [sin2_theta_w],
          by norm_num [sin2_theta_w],
          by norm_num [gravitational_constant_scaled],
          by norm_num [gravitational_constant_scaled],
          by norm_num [proton_charge_radius],
          by norm_num [proton_charge_radius],
          by norm_num [sin2_theta_w],
          sin2_theta_w_consistent,
          gravitational_constant_consistent,
          proton_charge_radius_consistent⟩

assert_pure_kernel fc_s1002_codata_window_slack_hierarchy_and_weinberg_tangent_bounds_matches_derived

theorem fc_s1006_bohr_balmer_alpha_energy_and_codata_alpha_inv_shift_matches_derived :
    (5 / 36 : ℚ) * rydbergEnergy_derived_eV =
      5 * electron_mass_mev.value * 10 ^ 6 / (72 * alpha_inverse_codata2022.value ^ 2) ∧
    (1889679 / 10 ^ 6 : ℚ) < (5 / 36 : ℚ) * rydbergEnergy_derived_eV ∧
    (5 / 36 : ℚ) * rydbergEnergy_derived_eV < 1889680 / 10 ^ 6 ∧
    alpha_inverse_codata2022.value - alpha_inverse_codata2018.value = 93 / 10 ^ 9 ∧
    (alpha_inverse_codata2022.value - alpha_inverse_codata2018.value) /
      alpha_inverse_codata2022.uncertainty = 31 / 7 ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) := by
  refine ⟨by unfold rydbergEnergy_derived_eV; ring,
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by norm_num [alpha_inverse_codata2022, alpha_inverse_codata2018],
          by norm_num [alpha_inverse_codata2022, alpha_inverse_codata2018],
          rydberg_consistent,
          alpha_inverse_2022_consistent,
          electron_mass_consistent⟩

assert_pure_kernel fc_s1006_bohr_balmer_alpha_energy_and_codata_alpha_inv_shift_matches_derived

theorem fc_s1006_proton_electron_mass_ratio_slacks_and_rydberg_window_margins_matches_derived :
    (proton_electron_mass_ratio.value - proton_electron_mass_ratio.uncertainty) - 1836 =
      152673394 / 10 ^ 9 ∧
    1837 - (proton_electron_mass_ratio.value + proton_electron_mass_ratio.uncertainty) =
      847326542 / 10 ^ 9 ∧
    (rydberg_constant.value - rydberg_constant.uncertainty) - 10973731 =
      568145 / 10 ^ 6 ∧
    10973732 - (rydberg_constant.value + rydberg_constant.uncertainty) =
      431831 / 10 ^ 6 ∧
    ((rydberg_constant.value - rydberg_constant.uncertainty) - 10973731) +
      (10973732 - (rydberg_constant.value + rydberg_constant.uncertainty)) =
      999976 / 10 ^ 6 ∧
    proton_electron_mass_ratio.consistentWith (Set.Icc 1836 1837) ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) := by
  refine ⟨by norm_num [proton_electron_mass_ratio],
          by norm_num [proton_electron_mass_ratio],
          by norm_num [rydberg_constant],
          by norm_num [rydberg_constant],
          by norm_num [rydberg_constant],
          mass_ratio_consistent,
          rydberg_consistent⟩

assert_pure_kernel fc_s1006_proton_electron_mass_ratio_slacks_and_rydberg_window_margins_matches_derived

theorem fc_s1010_paschen_alpha_matches_derived :
    (7 / 144 : ℚ) * rydbergEnergy_derived_eV =
      7 * electron_mass_mev.value * 10 ^ 6 / (288 * alpha_inverse_codata2022.value ^ 2) ∧
    (661387 / 10 ^ 6 : ℚ) < (7 / 144 : ℚ) * rydbergEnergy_derived_eV ∧
    (7 / 144 : ℚ) * rydbergEnergy_derived_eV < 661388 / 10 ^ 6 ∧
    alpha_inverse_codata2018.uncertainty + alpha_inverse_codata2022.uncertainty =
      21 / 500000000 ∧
    rydberg_constant.consistentWith (Set.Icc 10973731 10973732) ∧
    alpha_inverse_codata2022.consistentWith (Set.Icc (13703 / 100) (13704 / 100)) ∧
    electron_mass_mev.consistentWith (Set.Icc (1 / 10) 1) := by
  refine ⟨by unfold rydbergEnergy_derived_eV; ring,
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by unfold rydbergEnergy_derived_eV;
             norm_num [alpha_inverse_codata2022, electron_mass_mev],
          by norm_num [alpha_inverse_codata2018, alpha_inverse_codata2022],
          rydberg_consistent,
          alpha_inverse_2022_consistent,
          electron_mass_consistent⟩

assert_pure_kernel fc_s1010_paschen_alpha_matches_derived

theorem fc_s1010_codata_slack_sums_matches_derived :
    ((sin2_theta_w.value - sin2_theta_w.uncertainty) - 22 / 100) +
      (24 / 100 - (sin2_theta_w.value + sin2_theta_w.uncertainty)) = 249 / 12500 ∧
    ((gravitational_constant_scaled.value - gravitational_constant_scaled.uncertainty) -
      667 / 100) +
      (668 / 100 -
        (gravitational_constant_scaled.value + gravitational_constant_scaled.uncertainty)) =
      97 / 10000 ∧
    ((proton_charge_radius.value - proton_charge_radius.uncertainty) - 82 / 100) +
      (88 / 100 - (proton_charge_radius.value + proton_charge_radius.uncertainty)) =
      367 / 6250 ∧
    (1 - sin2_theta_w.value) / sin2_theta_w.value = 76871 / 23129 ∧
    sin2_theta_w.consistentWith (Set.Icc (22 / 100) (24 / 100)) ∧
    gravitational_constant_scaled.consistentWith (Set.Icc (667 / 100) (668 / 100)) ∧
    proton_charge_radius.consistentWith (Set.Icc (82 / 100) (88 / 100)) := by
  refine ⟨by norm_num [sin2_theta_w],
          by norm_num [gravitational_constant_scaled],
          by norm_num [proton_charge_radius],
          by norm_num [sin2_theta_w],
          sin2_theta_w_consistent,
          gravitational_constant_consistent,
          proton_charge_radius_consistent⟩

assert_pure_kernel fc_s1010_codata_slack_sums_matches_derived

end PhysProof
