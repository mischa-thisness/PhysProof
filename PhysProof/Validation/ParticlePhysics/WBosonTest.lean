import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.ParticlePhysics.GUTTest
import PhysProof.Validation.ParticleZooTest
import PhysProof.Validation.EmpiricalDischarge

/-! W Boson Mass Validation — CMS W boson mass measurement — electroweak precision test. -/

set_option linter.style.longLine false
namespace PhysProof

def w_boson_mass_cms : Measurement where
  experimentName := "W boson mass (CMS 2024)"
  source := "CMS Collaboration, arXiv:2412.13872 (2024), submitted to Nature"
  doi := "10.48550/arXiv.2412.13872"
  year := 2024
  value := 803602 / 10000
  uncertainty := 99 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def z_boson_mass_pdg : Measurement where
  experimentName := "Z boson mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 911880 / 10000
  uncertainty := 20 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def w_boson_mass_cdf : Measurement where
  experimentName := "W boson mass (CDF II 2022)"
  source := "CDF Collaboration, Science 376, 170 (2022)"
  doi := "10.1126/science.abk1781"
  year := 2022
  value := 804335 / 10000
  uncertainty := 94 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem w_boson_mass_positive :
    (0 : ℝ) < (w_boson_mass_cms.value : ℝ) - w_boson_mass_cms.uncertainty := by
  simp [w_boson_mass_cms]; norm_num

theorem w_lighter_than_z :
    (w_boson_mass_cms.value : ℝ) < z_boson_mass_pdg.value := by
  simp [w_boson_mass_cms, z_boson_mass_pdg]; norm_num

theorem w_z_ratio_consistent :
    (w_boson_mass_cms.value : ℝ) / z_boson_mass_pdg.value ∈ Set.Icc (87/100 : ℝ) (89/100) := by
  simp [w_boson_mass_cms, z_boson_mass_pdg]
  constructor <;> norm_num

inductive WBosonMassTest : Type

noncomputable instance : TestablePrediction WBosonMassTest where
  theoreticalBound := Set.Icc (802/10) (805/10)
  measurement := w_boson_mass_cms

theorem wBosonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := WBosonMassTest) := by
  change w_boson_mass_cms.consistentWith (Set.Icc (802/10) (805/10))
  apply Measurement.consistentWith_Icc
  · simp [w_boson_mass_cms]; norm_num
  · simp [w_boson_mass_cms]; norm_num

theorem w_z_mass_disjoint :
    w_boson_mass_cms.disjointFrom z_boson_mass_pdg := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [w_boson_mass_cms, z_boson_mass_pdg]; norm_num

theorem cdf_anomaly_inconsistent :
    ¬ (w_boson_mass_cms.consistentWith (Set.Icc (8042/100) (8045/100))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [w_boson_mass_cms] at this; linarith

theorem cdf_w_mass_as_measurement_disjoint :
    w_boson_mass_cms.disjointFrom w_boson_mass_cdf := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [w_boson_mass_cms, w_boson_mass_cdf]; norm_num

theorem degenerate_wz_falsified (T : Prop)
    (hT : T → w_boson_mass_cms.consistentWith (Set.Icc 90 92)) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [w_boson_mass_cms] at this; linarith

inductive ZBosonMassTest : Type

noncomputable instance : TestablePrediction ZBosonMassTest where
  theoreticalBound := Set.Icc 91 (913/10)
  measurement := z_boson_mass_pdg

theorem zBosonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  change z_boson_mass_pdg.consistentWith (Set.Icc 91 (913/10))
  apply Measurement.consistentWith_Icc
  · simp [z_boson_mass_pdg]; norm_num
  · simp [z_boson_mass_pdg]; norm_num

theorem w_z_long_chain_electroweak_precision_with_cdf_tension :
    w_boson_mass_cms.disjointFrom z_boson_mass_pdg ∧
    (w_boson_mass_cms.value : ℝ) / (z_boson_mass_pdg.value : ℝ) ∈
      Set.Icc (87 / 100 : ℝ) (89 / 100) ∧
    ¬ w_boson_mass_cms.consistentWith (Set.Icc (8042/100 : ℝ) (8045/100)) :=
  ⟨w_z_mass_disjoint,
   w_z_ratio_consistent,
   cdf_anomaly_inconsistent⟩

noncomputable def sin_sq_thetaW_onshell : ℝ :=
  1 - ((w_boson_mass_cms.value : ℝ) / z_boson_mass_pdg.value) ^ 2

theorem sin_sq_thetaW_onshell_in_band :
    sin_sq_thetaW_onshell ∈ Set.Icc (22337/100000 : ℝ) (22339/100000) := by
  unfold sin_sq_thetaW_onshell
  simp only [w_boson_mass_cms, z_boson_mass_pdg]
  rw [Set.mem_Icc]
  constructor <;> push_cast <;> norm_num

theorem thetaW_scheme_gap_in_band :
    (weak_mixing_angle_pdg.value : ℝ) - sin_sq_thetaW_onshell ∈
      Set.Icc (7/1000 : ℝ) (9/1000) := by
  unfold sin_sq_thetaW_onshell
  simp only [w_boson_mass_cms, z_boson_mass_pdg, weak_mixing_angle_pdg]
  rw [Set.mem_Icc]
  constructor <;> push_cast <;> norm_num

theorem z_mass_cross_file_kernel_lock :
    z_boson_mass_pdg.value = z_boson_mass.value ∧
    z_boson_mass_pdg.uncertainty = z_boson_mass.uncertainty := by
  constructor <;> rfl

example :
    w_boson_mass_cdf.value - w_boson_mass_cdf.uncertainty = 804241/10000 ∧
    w_boson_mass_cdf.value + w_boson_mass_cdf.uncertainty = 804429/10000 := by
  unfold w_boson_mass_cdf; norm_num

def wMassSMFitCompatibleExcludesCDF (q : ℚ) : Prop :=
  (∀ m : ℚ, 804241/10000 ≤ m → m ≤ 804429/10000 → q + 3/100 < m) ∧
  (∀ p : ℚ, 80351/1000 ≤ p → p ≤ 80363/1000 → -(5/100) ≤ q - p ∧ q - p ≤ 5/100)

def cmsWMassDischarge : EmpiricalDischarge wMassSMFitCompatibleExcludesCDF where
  lo := 80339/1000
  hi := 80375/1000
  derivation := by
    intro q hlo hhi
    unfold wMassSMFitCompatibleExcludesCDF
    constructor
    · intro m hm1 _
      linarith
    · intro p hp1 hp2
      constructor
      · linarith
      · linarith
  refutable := ⟨804335/10000, by
    intro h
    unfold wMassSMFitCompatibleExcludesCDF at h
    have hc := h.1 (804335/10000) (by norm_num) (by norm_num)
    norm_num at hc⟩
  notTheWindow := ⟨8039/100, Or.inr (by norm_num), by
    unfold wMassSMFitCompatibleExcludesCDF
    constructor
    · intro m hm1 _
      linarith
    · intro p hp1 hp2
      constructor
      · linarith
      · linarith⟩
  datum := w_boson_mass_cms
  cited := by unfold w_boson_mass_cms; simp
  resolved := by unfold w_boson_mass_cms; norm_num
  evidence := by unfold Measurement.withinBandQ w_boson_mass_cms; norm_num
  slackFactor := 2
  discriminating := by unfold w_boson_mass_cms; norm_num

theorem cms_w_mass_sm_compatible_not_cdf :
    wMassSMFitCompatibleExcludesCDF w_boson_mass_cms.value :=
  cmsWMassDischarge.discharge

example : ∀ m : ℚ, 804241/10000 ≤ m → m ≤ 804429/10000 →
    w_boson_mass_cms.value + 3/100 < m :=
  cms_w_mass_sm_compatible_not_cdf.1

theorem wboson_onshell_weinberg_angle_matches_derived :
    sin_sq_thetaW_onshell ∈ Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) ∧
    (weak_mixing_angle_pdg.value : ℝ) - sin_sq_thetaW_onshell ∈
      Set.Icc (7 / 1000 : ℝ) (9 / 1000) ∧
    (w_boson_mass_cms.value : ℝ) / z_boson_mass_pdg.value ∈
      Set.Icc (87 / 100 : ℝ) (89 / 100) ∧
    z_boson_mass_pdg.value = z_boson_mass.value ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) :=
  ⟨sin_sq_thetaW_onshell_in_band,
   thetaW_scheme_gap_in_band,
   w_z_ratio_consistent,
   z_mass_cross_file_kernel_lock.1,
   wBosonMassTest_consistent,
   zBosonMassTest_consistent⟩

theorem wboson_sm_fit_discharge_matches_derived :
    wMassSMFitCompatibleExcludesCDF w_boson_mass_cms.value ∧
    w_boson_mass_cms.disjointFrom w_boson_mass_cdf ∧
    w_boson_mass_cms.disjointFrom z_boson_mass_pdg ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) :=
  ⟨cms_w_mass_sm_compatible_not_cdf,
   cdf_w_mass_as_measurement_disjoint,
   w_z_mass_disjoint,
   wBosonMassTest_consistent⟩

example : sin_sq_thetaW_onshell ∈ Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) :=
  wboson_onshell_weinberg_angle_matches_derived.1
example : w_boson_mass_cms.disjointFrom w_boson_mass_cdf :=
  wboson_sm_fit_discharge_matches_derived.2.1
assert_pure_kernel wboson_onshell_weinberg_angle_matches_derived
assert_pure_kernel wboson_sm_fit_discharge_matches_derived

noncomputable def wboson_w5_su2GaugeCouplingSq (m_W v : ℝ) : ℝ :=
  4 * m_W ^ 2 / v ^ 2

noncomputable def wboson_w5_custodialRho (m_W m_Z sin2_thetaW : ℝ) : ℝ :=
  m_W ^ 2 / (m_Z ^ 2 * (1 - sin2_thetaW))

theorem wboson_w5_su2_gauge_coupling_and_vev_matches_derived :
    wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value ∈
      Set.Icc (425 / 1000 : ℝ) (427 / 1000) ∧
    higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 ∧
    1 - sin_sq_thetaW_onshell =
      ((w_boson_mass_cms.value : ℝ) / z_boson_mass_pdg.value) ^ 2 ∧
    (0 : ℝ) < (w_boson_mass_cms.value : ℝ) - w_boson_mass_cms.uncertainty ∧
    (w_boson_mass_cms.value : ℝ) < z_boson_mass_pdg.value := by
  refine ⟨?_, higgsVev_derived_mem_band, ?_, w_boson_mass_positive, w_lighter_than_z⟩
  · unfold wboson_w5_su2GaugeCouplingSq
    simp only [w_boson_mass_cms, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold sin_sq_thetaW_onshell
    ring

theorem wboson_w5_custodial_rho_and_running_weinberg_matches_derived :
    wboson_w5_custodialRho w_boson_mass_cms.value z_boson_mass_pdg.value
      sin_sq_thetaW_onshell = 1 ∧
    wboson_w5_custodialRho w_boson_mass_cms.value z_boson_mass_pdg.value
      weak_mixing_angle_pdg.value ∈ Set.Icc (1010 / 1000 : ℝ) (1011 / 1000) ∧
    weinbergAngle_running 59.0 29.57 ∈
      Set.Icc (231 / 1000 : ℝ) (2315 / 10000) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_, ?_, weinbergAngle_running_MZ_band, weakMixingAngleTest_consistent,
    wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · unfold wboson_w5_custodialRho sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg]
    push_cast
    norm_num
  · unfold wboson_w5_custodialRho
    simp only [w_boson_mass_cms, z_boson_mass_pdg, weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

example : wboson_w5_custodialRho w_boson_mass_cms.value z_boson_mass_pdg.value
    sin_sq_thetaW_onshell = 1 :=
  wboson_w5_custodial_rho_and_running_weinberg_matches_derived.1
assert_pure_kernel wboson_w5_su2_gauge_coupling_and_vev_matches_derived
assert_pure_kernel wboson_w5_custodial_rho_and_running_weinberg_matches_derived

noncomputable def wboson_s988_u1HyperchargeCouplingSq (m_W m_Z v : ℝ) : ℝ :=
  4 * (m_Z ^ 2 - m_W ^ 2) / v ^ 2

noncomputable def wboson_s988_tanSqThetaW_onshell : ℝ :=
  sin_sq_thetaW_onshell / (1 - sin_sq_thetaW_onshell)

noncomputable def wboson_s988_sinSqThetaW (m_W m_Z : ℝ) : ℝ :=
  1 - (m_W / m_Z) ^ 2

theorem wboson_s988_u1_hypercharge_and_tan_theta_matches_derived :
    (∀ m_W m_Z v : ℝ,
      wboson_w5_su2GaugeCouplingSq m_W v +
        wboson_s988_u1HyperchargeCouplingSq m_W m_Z v = 4 * m_Z ^ 2 / v ^ 2) ∧
    wboson_s988_tanSqThetaW_onshell =
      ((z_boson_mass_pdg.value : ℝ) ^ 2 - (w_boson_mass_cms.value : ℝ) ^ 2) /
        (w_boson_mass_cms.value : ℝ) ^ 2 ∧
    wboson_s988_tanSqThetaW_onshell ∈ Set.Icc (2876 / 10000 : ℝ) (2877 / 10000) ∧
    wboson_s988_u1HyperchargeCouplingSq w_boson_mass_cms.value
      z_boson_mass_pdg.value higgs_vev.value ∈
      Set.Icc (1225 / 10000 : ℝ) (1227 / 10000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · intro m_W m_Z v
    unfold wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq
    ring
  · unfold wboson_s988_tanSqThetaW_onshell sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg]
    push_cast
    norm_num
  · unfold wboson_s988_tanSqThetaW_onshell sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_s988_u1HyperchargeCouplingSq
    simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_s988_mass_squared_splitting_and_cdf_shift_matches_derived :
    (z_boson_mass_pdg.value : ℝ) ^ 2 - (w_boson_mass_cms.value : ℝ) ^ 2 =
      (z_boson_mass_pdg.value : ℝ) ^ 2 * sin_sq_thetaW_onshell ∧
    (z_boson_mass_pdg.value : ℝ) ^ 2 - (w_boson_mass_cms.value : ℝ) ^ 2 ∈
      Set.Icc (1857 : ℝ) 1858 ∧
    wboson_s988_sinSqThetaW w_boson_mass_cms.value z_boson_mass_pdg.value =
      sin_sq_thetaW_onshell ∧
    wboson_s988_sinSqThetaW w_boson_mass_cdf.value z_boson_mass_pdg.value ∈
      Set.Icc (2219 / 10000 : ℝ) (2220 / 10000) ∧
    wboson_s988_sinSqThetaW w_boson_mass_cdf.value z_boson_mass_pdg.value <
      22337 / 100000 ∧
    w_boson_mass_cms.disjointFrom w_boson_mass_cdf ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, cdf_w_mass_as_measurement_disjoint, wBosonMassTest_consistent⟩
  · unfold sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg]
    push_cast
    norm_num
  · simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_s988_sinSqThetaW
    simp only [w_boson_mass_cdf, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_s988_sinSqThetaW
    simp only [w_boson_mass_cdf, z_boson_mass_pdg]
    push_cast
    norm_num

assert_pure_kernel wboson_s988_u1_hypercharge_and_tan_theta_matches_derived
assert_pure_kernel wboson_s988_mass_squared_splitting_and_cdf_shift_matches_derived

noncomputable def wboson_s992_electricChargeSq (mW mZ v : ℝ) : ℝ :=
  4 * mW ^ 2 * (mZ ^ 2 - mW ^ 2) / (v ^ 2 * mZ ^ 2)

theorem wboson_s992_electric_charge_harmonic_relation_matches_derived :
    (∀ mW mZ v : ℝ, mZ ≠ 0 → v ≠ 0 →
      wboson_s992_electricChargeSq mW mZ v * mZ ^ 2 =
        wboson_w5_su2GaugeCouplingSq mW v * (mZ ^ 2 - mW ^ 2)) ∧
    wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value *
      sin_sq_thetaW_onshell =
      wboson_s992_electricChargeSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value ∧
    (wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value *
      wboson_s988_u1HyperchargeCouplingSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value) /
      (wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value +
      wboson_s988_u1HyperchargeCouplingSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value) =
      wboson_s992_electricChargeSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value ∧
    wboson_s992_electricChargeSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value ∈
      Set.Icc (9517 / 100000 : ℝ) (9519 / 100000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · intro mW mZ v hmZ hv
    unfold wboson_s992_electricChargeSq wboson_w5_su2GaugeCouplingSq
    field_simp
  · unfold wboson_w5_su2GaugeCouplingSq sin_sq_thetaW_onshell wboson_s992_electricChargeSq
    simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev]
    push_cast
    norm_num
  · unfold wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq wboson_s992_electricChargeSq
    simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev]
    push_cast
    norm_num
  · unfold wboson_s992_electricChargeSq
    simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_s992_linear_mass_gap_and_pdg2024_pull_matches_derived :
    (∀ mZ mW : ℝ, mZ ^ 2 - mW ^ 2 = (mZ - mW) * (mZ + mW)) ∧
    (z_boson_mass_pdg.value : ℝ) - (w_boson_mass_cms.value : ℝ) = 54139 / 5000 ∧
    (z_boson_mass_pdg.value : ℝ) + (w_boson_mass_cms.value : ℝ) = 857741 / 5000 ∧
    ((w_boson_mass_cms.value : ℝ) / (z_boson_mass_pdg.value : ℝ)) ^ 2 =
      1 - sin_sq_thetaW_onshell ∧
    1 - sin_sq_thetaW_onshell ∈ Set.Icc (77661 / 100000 : ℝ) (77663 / 100000) ∧
    (w_boson_mass_cdf.value : ℝ) - (w_boson_mass_cms.value : ℝ) = 733 / 10000 ∧
    7 * (w_boson_mass_cms.uncertainty : ℝ) <
      (w_boson_mass_cdf.value : ℝ) - (w_boson_mass_cms.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨fun mZ mW => by ring, ?_, ?_, ?_, ?_, ?_, ?_,
    wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · simp only [z_boson_mass_pdg, w_boson_mass_cms]; push_cast; norm_num
  · simp only [z_boson_mass_pdg, w_boson_mass_cms]; push_cast; norm_num
  · unfold sin_sq_thetaW_onshell; ring
  · unfold sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · simp only [w_boson_mass_cdf, w_boson_mass_cms]; push_cast; norm_num
  · simp only [w_boson_mass_cdf, w_boson_mass_cms]; push_cast; norm_num

noncomputable def wboson_w19_cosTwoThetaW (m_W m_Z : ℝ) : ℝ :=
  (2 * m_W ^ 2 - m_Z ^ 2) / m_Z ^ 2

theorem wboson_w19_veltman_delta_rho_from_scheme_gap_and_cdf_rho_shift_matches_derived :
    (∀ m_W m_Z s2 : ℝ, m_Z ≠ 0 → 1 - s2 ≠ 0 →
      wboson_w5_custodialRho m_W m_Z s2 - 1 =
        (s2 - wboson_s988_sinSqThetaW m_W m_Z) / (1 - s2)) ∧
    wboson_w5_custodialRho w_boson_mass_cms.value z_boson_mass_pdg.value
      weak_mixing_angle_pdg.value - 1 ∈ Set.Icc (101 / 10000 : ℝ) (102 / 10000) ∧
    wboson_w5_custodialRho w_boson_mass_cdf.value z_boson_mass_pdg.value
      weak_mixing_angle_pdg.value ∈ Set.Icc (10120 / 10000 : ℝ) (10121 / 10000) ∧
    wboson_w5_custodialRho w_boson_mass_cdf.value z_boson_mass_pdg.value
      weak_mixing_angle_pdg.value -
      wboson_w5_custodialRho w_boson_mass_cms.value z_boson_mass_pdg.value
        weak_mixing_angle_pdg.value ∈ Set.Icc (18 / 10000 : ℝ) (19 / 10000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    wBosonMassTest_consistent, zBosonMassTest_consistent, weakMixingAngleTest_consistent⟩
  · intro m_W m_Z s2 hmZ hs2
    unfold wboson_w5_custodialRho wboson_s988_sinSqThetaW
    field_simp
    ring
  · unfold wboson_w5_custodialRho
    simp only [w_boson_mass_cms, z_boson_mass_pdg, weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w5_custodialRho
    simp only [w_boson_mass_cdf, z_boson_mass_pdg, weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w5_custodialRho
    simp only [w_boson_mass_cdf, w_boson_mass_cms, z_boson_mass_pdg,
      weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_w19_neutral_charged_coupling_ratio_and_double_angle_cosine_matches_derived :
    (∀ m_W m_Z v : ℝ, m_W ≠ 0 → v ≠ 0 →
      wboson_s988_u1HyperchargeCouplingSq m_W m_Z v / wboson_w5_su2GaugeCouplingSq m_W v =
        (m_Z ^ 2 - m_W ^ 2) / m_W ^ 2) ∧
    (∀ m_W m_Z : ℝ, m_Z ≠ 0 →
      wboson_w19_cosTwoThetaW m_W m_Z = 1 - 2 * wboson_s988_sinSqThetaW m_W m_Z) ∧
    wboson_w19_cosTwoThetaW w_boson_mass_cms.value z_boson_mass_pdg.value ∈
      Set.Icc (5532 / 10000 : ℝ) (5533 / 10000) ∧
    (w_boson_mass_cms.uncertainty : ℝ) ^ 2 + (w_boson_mass_cdf.uncertainty : ℝ) ^ 2 =
      18637 / 100000000 ∧
    28 * ((w_boson_mass_cms.uncertainty : ℝ) ^ 2 + (w_boson_mass_cdf.uncertainty : ℝ) ^ 2) <
      ((w_boson_mass_cdf.value : ℝ) - w_boson_mass_cms.value) ^ 2 ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · intro m_W m_Z v hmW hv
    unfold wboson_s988_u1HyperchargeCouplingSq wboson_w5_su2GaugeCouplingSq
    field_simp
  · intro m_W m_Z hmZ
    unfold wboson_w19_cosTwoThetaW wboson_s988_sinSqThetaW
    field_simp
    ring
  · unfold wboson_w19_cosTwoThetaW
    simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · simp only [w_boson_mass_cms, w_boson_mass_cdf]; push_cast; norm_num
  · simp only [w_boson_mass_cms, w_boson_mass_cdf]; push_cast; norm_num

noncomputable def wboson_w23_chargedLeptonVectorCoupling (s2 : ℝ) : ℝ :=
  -1 / 2 + 2 * s2

noncomputable def wboson_w23_neutralCurrentCouplingSq (m_Z v : ℝ) : ℝ :=
  4 * m_Z ^ 2 / v ^ 2

theorem wboson_w23_lepton_vector_coupling_and_scheme_sensitivity_matches_derived :
    (∀ m_W m_Z : ℝ, m_Z ≠ 0 →
      wboson_w23_chargedLeptonVectorCoupling (wboson_s988_sinSqThetaW m_W m_Z) =
        1 / 2 - wboson_w19_cosTwoThetaW m_W m_Z) ∧
    (∀ s2 : ℝ,
      wboson_w23_chargedLeptonVectorCoupling s2 ^ 2 + (-1 / 2 : ℝ) ^ 2 =
        1 / 2 - 2 * s2 + 4 * s2 ^ 2) ∧
    wboson_w23_chargedLeptonVectorCoupling weak_mixing_angle_pdg.value = -1879 / 50000 ∧
    wboson_w23_chargedLeptonVectorCoupling weak_mixing_angle_pdg.value ∈
      Set.Icc (-38 / 1000 : ℝ) (-37 / 1000) ∧
    wboson_w23_chargedLeptonVectorCoupling sin_sq_thetaW_onshell ∈
      Set.Icc (-533 / 10000 : ℝ) (-532 / 10000) ∧
    wboson_w23_chargedLeptonVectorCoupling weak_mixing_angle_pdg.value -
      wboson_w23_chargedLeptonVectorCoupling sin_sq_thetaW_onshell ∈
      Set.Icc (156 / 10000 : ℝ) (157 / 10000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_, fun s2 => by unfold wboson_w23_chargedLeptonVectorCoupling; ring,
    ?_, ?_, ?_, ?_,
    wBosonMassTest_consistent, zBosonMassTest_consistent, weakMixingAngleTest_consistent⟩
  · intro m_W m_Z hmZ
    unfold wboson_w23_chargedLeptonVectorCoupling wboson_s988_sinSqThetaW wboson_w19_cosTwoThetaW
    field_simp
    ring
  · unfold wboson_w23_chargedLeptonVectorCoupling
    simp only [weak_mixing_angle_pdg]; push_cast; norm_num
  · unfold wboson_w23_chargedLeptonVectorCoupling
    simp only [weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w23_chargedLeptonVectorCoupling sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w23_chargedLeptonVectorCoupling sin_sq_thetaW_onshell
    simp only [weak_mixing_angle_pdg, w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_w23_inverse_charge_additivity_and_gz_coupling_matches_derived :
    (∀ m_W m_Z v : ℝ, m_W ≠ 0 → m_Z ^ 2 - m_W ^ 2 ≠ 0 → v ≠ 0 →
      1 / wboson_w5_su2GaugeCouplingSq m_W v +
        1 / wboson_s988_u1HyperchargeCouplingSq m_W m_Z v =
        1 / wboson_s992_electricChargeSq m_W m_Z v) ∧
    (∀ m_W m_Z v : ℝ, m_Z ≠ 0 → v ≠ 0 →
      wboson_w23_neutralCurrentCouplingSq m_Z v *
        wboson_s992_electricChargeSq m_W m_Z v =
        wboson_w5_su2GaugeCouplingSq m_W v *
          wboson_s988_u1HyperchargeCouplingSq m_W m_Z v) ∧
    wboson_w23_neutralCurrentCouplingSq z_boson_mass_pdg.value higgs_vev.value ∈
      Set.Icc (548 / 1000 : ℝ) (549 / 1000) ∧
    1 / wboson_s992_electricChargeSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value ∈
      Set.Icc (1050 / 100 : ℝ) (1051 / 100) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · intro m_W m_Z v hmW hdiff hv
    unfold wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq
      wboson_s992_electricChargeSq
    field_simp
    ring
  · intro m_W m_Z v hmZ hv
    unfold wboson_w23_neutralCurrentCouplingSq wboson_s992_electricChargeSq
      wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq
    field_simp
  · unfold wboson_w23_neutralCurrentCouplingSq
    simp only [z_boson_mass_pdg, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_s992_electricChargeSq
    simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

noncomputable def wboson_w27_leptonLeftRightAsymmetry (s2 : ℝ) : ℝ :=
  (1 - 4 * s2) / (1 - 4 * s2 + 8 * s2 ^ 2)

noncomputable def wboson_w27_inverseVarianceWeightedMass (m1 s1 m2 s2 : ℝ) : ℝ :=
  (m1 / s1 ^ 2 + m2 / s2 ^ 2) / (1 / s1 ^ 2 + 1 / s2 ^ 2)

theorem wboson_w27_lepton_left_right_asymmetry_and_scheme_shift_matches_derived :
    (∀ s2 : ℝ,
      2 * wboson_w23_chargedLeptonVectorCoupling s2 * (-1 / 2) = (1 - 4 * s2) / 2 ∧
      wboson_w23_chargedLeptonVectorCoupling s2 ^ 2 + (-1 / 2 : ℝ) ^ 2 =
        (1 - 4 * s2 + 8 * s2 ^ 2) / 2) ∧
    wboson_w27_leptonLeftRightAsymmetry (1 / 4) = 0 ∧
    wboson_w27_leptonLeftRightAsymmetry weak_mixing_angle_pdg.value ∈
      Set.Icc (149 / 1000 : ℝ) (150 / 1000) ∧
    wboson_w27_leptonLeftRightAsymmetry sin_sq_thetaW_onshell ∈
      Set.Icc (210 / 1000 : ℝ) (211 / 1000) ∧
    wboson_w27_leptonLeftRightAsymmetry sin_sq_thetaW_onshell -
      wboson_w27_leptonLeftRightAsymmetry weak_mixing_angle_pdg.value ∈
      Set.Icc (60 / 1000 : ℝ) (62 / 1000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨fun s2 => by unfold wboson_w23_chargedLeptonVectorCoupling; constructor <;> ring,
    by unfold wboson_w27_leptonLeftRightAsymmetry; norm_num,
    ?_, ?_, ?_,
    wBosonMassTest_consistent, zBosonMassTest_consistent, weakMixingAngleTest_consistent⟩
  · unfold wboson_w27_leptonLeftRightAsymmetry
    simp only [weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w27_leptonLeftRightAsymmetry sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w27_leptonLeftRightAsymmetry sin_sq_thetaW_onshell
    simp only [weak_mixing_angle_pdg, w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_w27_inverse_variance_cms_cdf_combination_and_chi_square_matches_derived :
    (∀ m1 s1 m2 s2 : ℝ, s1 ≠ 0 → s2 ≠ 0 → s1 ^ 2 + s2 ^ 2 ≠ 0 →
      wboson_w27_inverseVarianceWeightedMass m1 s1 m2 s2 =
        (m1 * s2 ^ 2 + m2 * s1 ^ 2) / (s1 ^ 2 + s2 ^ 2)) ∧
    (∀ m1 s1 m2 s2 : ℝ, s1 ≠ 0 → s2 ≠ 0 → s1 ^ 2 + s2 ^ 2 ≠ 0 →
      wboson_w27_inverseVarianceWeightedMass m1 s1 m2 s2 - (m1 + m2) / 2 =
        (m2 - m1) * (s1 ^ 2 - s2 ^ 2) / (2 * (s1 ^ 2 + s2 ^ 2))) ∧
    wboson_w27_inverseVarianceWeightedMass
      w_boson_mass_cms.value w_boson_mass_cms.uncertainty
      w_boson_mass_cdf.value w_boson_mass_cdf.uncertainty ∈
      Set.Icc (80398 / 1000 : ℝ) (80399 / 1000) ∧
    ((w_boson_mass_cdf.value : ℝ) - w_boson_mass_cms.value) ^ 2 /
      ((w_boson_mass_cms.uncertainty : ℝ) ^ 2 + w_boson_mass_cdf.uncertainty ^ 2) =
      537289 / 18637 ∧
    ((w_boson_mass_cdf.value : ℝ) - w_boson_mass_cms.value) ^ 2 /
      ((w_boson_mass_cms.uncertainty : ℝ) ^ 2 + w_boson_mass_cdf.uncertainty ^ 2) ∈
      Set.Icc (288 / 10 : ℝ) (289 / 10) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · intro m1 s1 m2 s2 hs1 hs2 hsum
    unfold wboson_w27_inverseVarianceWeightedMass
    field_simp
    ring
  · intro m1 s1 m2 s2 hs1 hs2 hsum
    unfold wboson_w27_inverseVarianceWeightedMass
    field_simp
    ring
  · unfold wboson_w27_inverseVarianceWeightedMass
    simp only [w_boson_mass_cms, w_boson_mass_cdf, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · simp only [w_boson_mass_cdf, w_boson_mass_cms]; push_cast; norm_num
  · simp only [w_boson_mass_cdf, w_boson_mass_cms, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_w31_z_pole_lepton_afb_matches_derived :
    (∀ s2 : ℝ, 1 - 4 * s2 + 8 * s2 ^ 2 ≠ 0 →
      1 - wboson_w27_leptonLeftRightAsymmetry s2 ^ 2 =
        (4 * s2 * (1 - 2 * s2) / (1 - 4 * s2 + 8 * s2 ^ 2)) ^ 2) ∧
    wboson_w27_leptonLeftRightAsymmetry 0 = 1 ∧
    (3 / 4 : ℝ) * wboson_w27_leptonLeftRightAsymmetry weak_mixing_angle_pdg.value ^ 2 ∈
      Set.Icc (167 / 10000 : ℝ) (168 / 10000) ∧
    (3 / 4 : ℝ) * wboson_w27_leptonLeftRightAsymmetry sin_sq_thetaW_onshell ^ 2 ∈
      Set.Icc (332 / 10000 : ℝ) (333 / 10000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨?_,
    by unfold wboson_w27_leptonLeftRightAsymmetry; norm_num,
    ?_, ?_,
    wBosonMassTest_consistent, zBosonMassTest_consistent, weakMixingAngleTest_consistent⟩
  · intro s2 hden
    unfold wboson_w27_leptonLeftRightAsymmetry
    rw [div_pow, div_pow, one_sub_div (pow_ne_zero 2 hden)]
    congr 1
    ring
  · unfold wboson_w27_leptonLeftRightAsymmetry
    simp only [weak_mixing_angle_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w27_leptonLeftRightAsymmetry sin_sq_thetaW_onshell
    simp only [w_boson_mass_cms, z_boson_mass_pdg, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem wboson_w31_ew_coupling_split_matches_derived :
    (∀ m_W m_Z v : ℝ,
      wboson_w5_su2GaugeCouplingSq m_W v + wboson_s988_u1HyperchargeCouplingSq m_W m_Z v =
        wboson_w23_neutralCurrentCouplingSq m_Z v) ∧
    (∀ m_W m_Z v : ℝ, m_Z ≠ 0 → v ≠ 0 →
      (wboson_w5_su2GaugeCouplingSq m_W v - wboson_s988_u1HyperchargeCouplingSq m_W m_Z v) /
        wboson_w23_neutralCurrentCouplingSq m_Z v =
        wboson_w19_cosTwoThetaW m_W m_Z) ∧
    wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value -
      wboson_s988_u1HyperchargeCouplingSq
        w_boson_mass_cms.value z_boson_mass_pdg.value higgs_vev.value ∈
      Set.Icc (303 / 1000 : ℝ) (304 / 1000) ∧
    wboson_w5_su2GaugeCouplingSq w_boson_mass_cdf.value higgs_vev.value -
      wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value ∈
      Set.Icc (77 / 100000 : ℝ) (78 / 100000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨fun m_W m_Z v => by
            unfold wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq
              wboson_w23_neutralCurrentCouplingSq
            ring,
          ?_, ?_, ?_, wBosonMassTest_consistent, zBosonMassTest_consistent⟩
  · intro m_W m_Z v hmZ hv
    unfold wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq
      wboson_w23_neutralCurrentCouplingSq wboson_w19_cosTwoThetaW
    field_simp
    ring
  · unfold wboson_w5_su2GaugeCouplingSq wboson_s988_u1HyperchargeCouplingSq
    simp only [w_boson_mass_cms, z_boson_mass_pdg, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold wboson_w5_su2GaugeCouplingSq
    simp only [w_boson_mass_cdf, w_boson_mass_cms, higgs_vev, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

assert_pure_kernel wboson_s992_electric_charge_harmonic_relation_matches_derived
assert_pure_kernel wboson_s992_linear_mass_gap_and_pdg2024_pull_matches_derived
assert_pure_kernel wboson_w19_veltman_delta_rho_from_scheme_gap_and_cdf_rho_shift_matches_derived
assert_pure_kernel wboson_w19_neutral_charged_coupling_ratio_and_double_angle_cosine_matches_derived
assert_pure_kernel wboson_w23_lepton_vector_coupling_and_scheme_sensitivity_matches_derived
assert_pure_kernel wboson_w23_inverse_charge_additivity_and_gz_coupling_matches_derived
assert_pure_kernel wboson_w27_lepton_left_right_asymmetry_and_scheme_shift_matches_derived
assert_pure_kernel wboson_w27_inverse_variance_cms_cdf_combination_and_chi_square_matches_derived
assert_pure_kernel wboson_w31_z_pole_lepton_afb_matches_derived
assert_pure_kernel wboson_w31_ew_coupling_split_matches_derived

end PhysProof
