import PhysProof.Validation.ParticlePhysics.BellTest
import PhysProof.Validation.ParticlePhysics.GlueballTest
import PhysProof.Validation.ParticlePhysics.WBosonTest
import PhysProof.Validation.ParticlePhysics.HiggsTest
import PhysProof.Validation.ParticlePhysics.AsymptoticFreedomTest

/-! Cross-Experiment Validation — Cross-experiment consistency and reproducibility proofs. -/

set_option linter.style.longLine false
namespace PhysProof

theorem Measurement.intervals_overlap (m₁ m₂ : Measurement)
    (h : (m₁.value : ℝ) - m₁.uncertainty ≤ (m₂.value : ℝ) + m₂.uncertainty)
    (h' : (m₂.value : ℝ) - m₂.uncertainty ≤ (m₁.value : ℝ) + m₁.uncertainty) :
    ∃ x : ℝ, x ∈ m₁.interval ∧ x ∈ m₂.interval := by
  have h1n := m₁.interval_nonempty
  have h2n := m₂.interval_nonempty
  by_cases hle : (m₁.value : ℝ) - m₁.uncertainty ≤ (m₂.value : ℝ) - m₂.uncertainty
  · exact ⟨(m₂.value : ℝ) - m₂.uncertainty,
      ⟨hle, by linarith⟩, ⟨le_refl _, by linarith⟩⟩
  · push_neg at hle
    exact ⟨(m₁.value : ℝ) - m₁.uncertainty,
      ⟨le_refl _, by linarith⟩, ⟨le_of_lt hle, by linarith⟩⟩

theorem Measurement.overlap_iff_not_disjointFrom (m₁ m₂ : Measurement) :
    (∃ x : ℝ, x ∈ m₁.interval ∧ x ∈ m₂.interval) ↔ ¬ m₁.disjointFrom m₂ := by
  rw [Measurement.disjointFrom, Set.not_disjoint_iff]

theorem Measurement.overlap_iff_bounds (m₁ m₂ : Measurement) :
    (∃ x : ℝ, x ∈ m₁.interval ∧ x ∈ m₂.interval) ↔
      ((m₁.value : ℝ) - m₁.uncertainty ≤ (m₂.value : ℝ) + m₂.uncertainty ∧
       (m₂.value : ℝ) - m₂.uncertainty ≤ (m₁.value : ℝ) + m₁.uncertainty) := by
  constructor
  · rintro ⟨x, hx₁, hx₂⟩
    simp only [Measurement.interval, Set.mem_Icc] at hx₁ hx₂
    constructor <;> linarith [hx₁.1, hx₁.2, hx₂.1, hx₂.2]
  · rintro ⟨h, h'⟩
    exact Measurement.intervals_overlap m₁ m₂ h h'

theorem bell_hensen_giustina_overlap :
    ∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ giustina2015.interval :=
  Measurement.intervals_overlap _ _
    (by simp [hensen2015, giustina2015]; norm_num)
    (by simp [hensen2015, giustina2015]; norm_num)

theorem bell_hensen_shalm_overlap :
    ∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ shalm2015.interval :=
  Measurement.intervals_overlap _ _
    (by simp [hensen2015, shalm2015]; norm_num)
    (by simp [hensen2015, shalm2015]; norm_num)

theorem bell_giustina_shalm_overlap :
    ∃ x : ℝ, x ∈ giustina2015.interval ∧ x ∈ shalm2015.interval :=
  Measurement.intervals_overlap _ _
    (by simp [giustina2015, shalm2015]; norm_num)
    (by simp [giustina2015, shalm2015]; norm_num)

theorem bell_2015_pairwise_consistent :
    (∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ giustina2015.interval) ∧
    (∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ shalm2015.interval) ∧
    (∃ x : ℝ, x ∈ giustina2015.interval ∧ x ∈ shalm2015.interval) :=
  ⟨bell_hensen_giustina_overlap, bell_hensen_shalm_overlap, bell_giustina_shalm_overlap⟩

theorem aspect_disjoint_from_2015_tests :
    hensen2015.disjointFrom aspect1982 ∧
    giustina2015.disjointFrom aspect1982 ∧
    shalm2015.disjointFrom aspect1982 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [hensen2015, aspect1982]; norm_num),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [giustina2015, aspect1982]; norm_num),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [shalm2015, aspect1982]; norm_num)⟩

theorem w_z_distinct_particles :
    w_boson_mass_cms.disjointFrom z_boson_mass_pdg :=
  w_z_mass_disjoint

theorem higgs_w_distinct_particles :
    w_boson_mass_cms.disjointFrom higgs_mass_combined :=
  Measurement.disjointFrom_of_upper_lt_lower _ _
    (by simp [w_boson_mass_cms, higgs_mass_combined]; norm_num)

theorem alpha_s_1tev_tau_disjoint :
    alpha_s_1tev.disjointFrom alpha_s_tau :=
  Measurement.disjointFrom_of_upper_lt_lower _ _
    (by simp [alpha_s_1tev, alpha_s_tau]; norm_num)

theorem alpha_s_running_fully_resolved :
    alpha_s_1tev.disjointFrom alpha_s_mz ∧
    alpha_s_mz.disjointFrom alpha_s_tau ∧
    alpha_s_1tev.disjointFrom alpha_s_tau :=
  ⟨alpha_s_mz_tev_disjoint, alpha_s_tau_mz_disjoint, alpha_s_1tev_tau_disjoint⟩

theorem glueball_0pp_0mp_disjoint :
    glueball_0pp.disjointFrom glueball_0mp :=
  Measurement.disjointFrom_of_upper_lt_lower _ _
    (by simp [glueball_0pp, glueball_0mp]; norm_num)

theorem glueball_spectrum_resolved :
    glueball_0pp.disjointFrom glueball_2pp ∧
    glueball_0pp.disjointFrom glueball_0mp ∧
    (∃ x : ℝ, x ∈ glueball_2pp.interval ∧ x ∈ glueball_0mp.interval) :=
  ⟨glueball_0pp_2pp_disjoint, glueball_0pp_0mp_disjoint, glueball_2pp_0mp_overlap⟩

theorem crossvalidation_long_chain_4_domain_meta_witness :
    ((∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ giustina2015.interval) ∧
     (∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ shalm2015.interval) ∧
     (∃ x : ℝ, x ∈ giustina2015.interval ∧ x ∈ shalm2015.interval)) ∧
    w_boson_mass_cms.disjointFrom z_boson_mass_pdg ∧
    (alpha_s_1tev.disjointFrom alpha_s_mz ∧
     alpha_s_mz.disjointFrom alpha_s_tau ∧
     alpha_s_1tev.disjointFrom alpha_s_tau) ∧
    (glueball_0pp.disjointFrom glueball_2pp ∧
     glueball_0pp.disjointFrom glueball_0mp ∧
     (∃ x : ℝ, x ∈ glueball_2pp.interval ∧ x ∈ glueball_0mp.interval)) :=
  ⟨bell_2015_pairwise_consistent,
   w_z_distinct_particles,
   alpha_s_running_fully_resolved,
   glueball_spectrum_resolved⟩

open scoped Matrix.Norms.L2Operator in
theorem crossval_bell_reproducibility_tsirelson_matches_derived :
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ = 2 * Real.sqrt 2 ∧
    ((∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ giustina2015.interval) ∧
     (∃ x : ℝ, x ∈ hensen2015.interval ∧ x ∈ shalm2015.interval) ∧
     (∃ x : ℝ, x ∈ giustina2015.interval ∧ x ∈ shalm2015.interval)) ∧
    (hensen2015.disjointFrom aspect1982 ∧
     giustina2015.disjointFrom aspect1982 ∧
     shalm2015.disjointFrom aspect1982) ∧
    TestablePrediction.isConsistent (alpha := HensenBellTest) ∧
    TestablePrediction.isConsistent (alpha := GiustinaBellTest) ∧
    TestablePrediction.isConsistent (alpha := ShalmBellTest) ∧
    TestablePrediction.isConsistent (alpha := AspectBellTest) :=
  ⟨chsh_tsirelson_matches_derived.1,
   bell_2015_pairwise_consistent,
   aspect_disjoint_from_2015_tests,
   hensenBellTest_consistent,
   giustinaBellTest_consistent,
   shalmBellTest_consistent,
   aspectBellTest_consistent⟩

theorem crossval_gauge_sector_resolution_matches_derived :
    (0 : ℝ) < Constructive.betaCoefficient_SUN 3 ∧
    sin_sq_thetaW_onshell ∈ Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) ∧
    higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 ∧
    w_boson_mass_cms.disjointFrom z_boson_mass_pdg ∧
    w_boson_mass_cms.disjointFrom higgs_mass_combined ∧
    (alpha_s_1tev.disjointFrom alpha_s_mz ∧
     alpha_s_mz.disjointFrom alpha_s_tau ∧
     alpha_s_1tev.disjointFrom alpha_s_tau) ∧
    (glueball_0pp.disjointFrom glueball_2pp ∧
     glueball_0pp.disjointFrom glueball_0mp ∧
     (∃ x : ℝ, x ∈ glueball_2pp.interval ∧ x ∈ glueball_0mp.interval)) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) :=
  ⟨asymptotic_freedom_matches_derived.2,
   sin_sq_thetaW_onshell_in_band,
   higgsVev_derived_mem_band,
   w_z_distinct_particles,
   higgs_w_distinct_particles,
   alpha_s_running_fully_resolved,
   glueball_spectrum_resolved,
   wBosonMassTest_consistent,
   asymptoticFreedomTest_consistent,
   glueballMassGapTest_consistent⟩

example : w_boson_mass_cms.disjointFrom higgs_mass_combined :=
  crossval_gauge_sector_resolution_matches_derived.2.2.2.2.1
assert_pure_kernel crossval_bell_reproducibility_tsirelson_matches_derived
assert_pure_kernel crossval_gauge_sector_resolution_matches_derived

theorem xval_w7_electroweak_boson_hierarchy_matches_derived :
    higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 ∧
    (higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2) ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    sin_sq_thetaW_onshell ∈ Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) ∧
    (w_boson_mass_cms.disjointFrom z_boson_mass_pdg ∧
     z_boson_mass_pdg.disjointFrom higgs_mass_combined ∧
     w_boson_mass_cms.disjointFrom higgs_mass_combined) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨higgsVev_derived_mem_band, higgs_quartic_lambda_derived,
          sin_sq_thetaW_onshell_in_band,
          ⟨w_z_distinct_particles, ?_, higgs_w_distinct_particles⟩,
          wBosonMassTest_consistent, zBosonMassTest_consistent,
          higgsMassTest_consistent, higgsVEVTest_consistent⟩
  exact Measurement.disjointFrom_of_upper_lt_lower _ _
    (by simp [z_boson_mass_pdg, higgs_mass_combined]; norm_num)

assert_pure_kernel xval_w7_electroweak_boson_hierarchy_matches_derived

theorem xval_w7_qcd_running_and_glueball_gap_matches_derived :
    (((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) ∈
      Set.Icc (27 / 10 : ℝ) (63 / 20) ∧
     (23 / (6 * Real.pi)) * Real.log (100000 / 9119) ∈
      Set.Icc (27 / 10 : ℝ) (63 / 20)) ∧
    (alpha_s_mz.value : ℝ)⁻¹ ∈ alpha3_inv_mz.interval ∧
    (alpha_s_1tev.disjointFrom alpha_s_mz ∧
     alpha_s_mz.disjointFrom alpha_s_tau ∧
     alpha_s_1tev.disjointFrom alpha_s_tau) ∧
    (glueball_0pp.disjointFrom glueball_2pp ∧
     glueball_0pp.disjointFrom glueball_0mp ∧
     (∃ x : ℝ, x ∈ glueball_2pp.interval ∧ x ∈ glueball_0mp.interval)) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) :=
  ⟨alpha_s_one_loop_slope_lock,
   asym_free_inverse_strong_coupling_matches_derived.1,
   alpha_s_running_fully_resolved,
   glueball_spectrum_resolved,
   alphaSTauTest_consistent,
   asymptoticFreedomTest_consistent,
   alphaS1TeVTest_consistent,
   alpha3InvMZTest_consistent,
   glueballMassGapTest_consistent⟩

assert_pure_kernel xval_w7_qcd_running_and_glueball_gap_matches_derived

example :
    z_boson_mass_pdg.disjointFrom higgs_mass_combined :=
  xval_w7_electroweak_boson_hierarchy_matches_derived.2.2.2.1.2.1

open scoped Matrix.Norms.L2Operator in
theorem xval_s989_bell_2015_triple_intersection_and_tsirelson_matches_derived :
    bell_w5_singletOptimalCHSH = ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ∧
    ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 ∧
    (∀ S ∈ Set.Icc (228 / 100 : ℝ) (246 / 100),
      S ∈ hensen2015.interval ∧
      S ∈ giustina2015.interval ∧
      S ∈ shalm2015.interval ∧
      2 < S ∧
      S ^ 2 < ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2) ∧
    (hensen2015.disjointFrom aspect1982 ∧
     giustina2015.disjointFrom aspect1982 ∧
     shalm2015.disjointFrom aspect1982) := by
  have hsq : ‖PhysProof.Quantum.PauliCHSH.chshOp‖ ^ 2 = 8 :=
    bell_w6_landau_commutator_obstruction_and_squared_window_matches_derived.2.2.1
  refine ⟨bell_w6_singlet_exact_tsirelson_and_bells_nogo_matches_derived.2.1,
          hsq, ?_, aspect_disjoint_from_2015_tests⟩
  intro S hS
  rw [Set.mem_Icc] at hS
  refine ⟨?_, ?_, ?_, by linarith [hS.1], ?_⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [hensen2015]
    push_cast
    constructor <;> linarith [hS.1, hS.2]
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [giustina2015]
    push_cast
    constructor <;> linarith [hS.1, hS.2]
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [shalm2015]
    push_cast
    constructor <;> linarith [hS.1, hS.2]
  · rw [hsq]
    nlinarith [hS.1, hS.2]

theorem xval_s989_sm_gauge_couplings_and_cdf_tension_matches_derived :
    Constructive.betaCoefficient_SUN 2 < Constructive.betaCoefficient_SUN 3 ∧
    wboson_w5_custodialRho w_boson_mass_cms.value z_boson_mass_pdg.value
      sin_sq_thetaW_onshell = 1 ∧
    wboson_w5_su2GaugeCouplingSq w_boson_mass_cms.value higgs_vev.value ∈
      Set.Icc (425 / 1000 : ℝ) (427 / 1000) ∧
    wboson_s988_u1HyperchargeCouplingSq w_boson_mass_cms.value
      z_boson_mass_pdg.value higgs_vev.value ∈
      Set.Icc (1225 / 10000 : ℝ) (1227 / 10000) ∧
    (alpha3_inv_mz.disjointFrom alpha2_inv_mz ∧
     alpha2_inv_mz.disjointFrom alpha1_inv_mz ∧
     alpha3_inv_mz.disjointFrom alpha1_inv_mz) ∧
    w_boson_mass_cms.disjointFrom w_boson_mass_cdf ∧
    TestablePrediction.isConsistent (alpha := Alpha1InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha2InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := Alpha3InvMZTest) ∧
    TestablePrediction.isConsistent (alpha := WeakMixingAngleTest) := by
  refine ⟨af_w7_ew_gut_inverse_couplings_matches_derived.2.1,
          wboson_w5_custodial_rho_and_running_weinberg_matches_derived.1,
          wboson_w5_su2_gauge_coupling_and_vev_matches_derived.1,
          wboson_s988_u1_hypercharge_and_tan_theta_matches_derived.2.2.2.1,
          ⟨?_, ?_, ?_⟩,
          cdf_w_mass_as_measurement_disjoint,
          alpha1InvMZTest_consistent,
          alpha2InvMZTest_consistent,
          alpha3InvMZTest_consistent,
          weakMixingAngleTest_consistent⟩
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [alpha3_inv_mz, alpha2_inv_mz]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [alpha2_inv_mz, alpha1_inv_mz]; norm_num)
  · exact Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [alpha3_inv_mz, alpha1_inv_mz]; norm_num)

theorem xval_s991_electroweak_mass_ratios_and_gaps_matches_derived :
    (∀ mW mZ : ℝ, mZ ≠ 0 →
      1 - (mW / mZ) ^ 2 = (mZ - mW) * (mZ + mW) / mZ ^ 2) ∧
    ((z_boson_mass_pdg.value : ℝ) - w_boson_mass_cms.value) ∈
      Set.Icc (1082 / 100 : ℝ) (1083 / 100) ∧
    ((higgs_mass_combined.value : ℝ) - z_boson_mass_pdg.value) ∈
      Set.Icc (3406 / 100 : ℝ) (3407 / 100) ∧
    sin_sq_thetaW_onshell ∈ Set.Icc (22337 / 100000 : ℝ) (22339 / 100000) ∧
    (w_boson_mass_cms.disjointFrom z_boson_mass_pdg ∧
     z_boson_mass_pdg.disjointFrom higgs_mass_combined ∧
     w_boson_mass_cms.disjointFrom higgs_mass_combined) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [z_boson_mass_pdg, w_boson_mass_cms],
          by rw [Set.mem_Icc]; norm_num [higgs_mass_combined, z_boson_mass_pdg],
          sin_sq_thetaW_onshell_in_band,
          xval_w7_electroweak_boson_hierarchy_matches_derived.2.2.2.1,
          wBosonMassTest_consistent,
          zBosonMassTest_consistent,
          higgsMassTest_consistent⟩
  intro mW mZ hmZ
  field_simp [hmZ]
  ring

theorem xval_s991_glueball_ratios_and_qcd_hierarchy_matches_derived :
    (0 : ℝ) < Constructive.betaCoefficient_SUN 3 ∧
    Constructive.betaCoefficient_SUN 2 < Constructive.betaCoefficient_SUN 3 ∧
    (glueball_2pp.value : ℝ) / glueball_0pp.value = 239 / 171 ∧
    (239 / 171 : ℝ) ∈ Set.Icc (139 / 100 : ℝ) (7 / 5) ∧
    (glueball_0mp.value : ℝ) / glueball_0pp.value = 256 / 171 ∧
    (256 / 171 : ℝ) ∈ Set.Icc (149 / 100 : ℝ) (3 / 2) ∧
    ((248 / 100 : ℝ) ∈ glueball_2pp.interval ∧
     (248 / 100 : ℝ) ∈ glueball_0mp.interval) ∧
    (glueball_0pp.disjointFrom glueball_2pp ∧
     glueball_0pp.disjointFrom glueball_0mp) ∧
    (alpha_s_1tev.disjointFrom alpha_s_mz ∧
     alpha_s_mz.disjointFrom alpha_s_tau ∧
     alpha_s_1tev.disjointFrom alpha_s_tau) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) := by
  refine ⟨asymptotic_freedom_matches_derived.2,
          af_w7_ew_gut_inverse_couplings_matches_derived.2.1,
          by norm_num [glueball_2pp, glueball_0pp],
          by rw [Set.mem_Icc]; norm_num,
          by norm_num [glueball_0mp, glueball_0pp],
          by rw [Set.mem_Icc]; norm_num,
          ⟨?_, ?_⟩,
          ⟨glueball_0pp_2pp_disjoint, glueball_0pp_0mp_disjoint⟩,
          alpha_s_running_fully_resolved,
          glueballMassGapTest_consistent,
          asymptoticFreedomTest_consistent⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp [glueball_2pp]; norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [glueball_0mp]; norm_num

theorem xval_s995_higgs_quartic_vev_ratio_and_electroweak_sum_matches_derived :
    (∀ mH v : ℝ, v ≠ 0 →
      mH ^ 2 / (2 * v ^ 2) = (1 / 2) * (mH / v) ^ 2) ∧
    (higgs_mass_combined.value : ℝ) / higgs_vev.value = 12525 / 24622 ∧
    (12525 / 24622 : ℝ) ∈ Set.Icc (508 / 1000 : ℝ) (509 / 1000) ∧
    (higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2) ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    ((w_boson_mass_cms.value : ℝ) + z_boson_mass_pdg.value + higgs_mass_combined.value) ∈
      Set.Icc (29679 / 100 : ℝ) (29680 / 100) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) := by
  refine ⟨?_,
          by norm_num [higgs_mass_combined, higgs_vev],
          by rw [Set.mem_Icc]; norm_num,
          by rw [Set.mem_Icc]; norm_num [higgs_mass_combined, higgs_vev],
          by rw [Set.mem_Icc]; norm_num [w_boson_mass_cms, z_boson_mass_pdg, higgs_mass_combined],
          higgsMassTest_consistent,
          wBosonMassTest_consistent,
          zBosonMassTest_consistent⟩
  intro mH v hv
  field_simp [hv]

theorem xval_s995_sm_inverse_coupling_gaps_and_glueball_splitting_matches_derived :
    (∀ a1 a2 a3 : ℝ, (a1 - a2) + (a2 - a3) = a1 - a3) ∧
    ((alpha1_inv_mz.value : ℝ) - alpha2_inv_mz.value) ∈
      Set.Icc (294 / 10 : ℝ) (295 / 10) ∧
    ((alpha2_inv_mz.value : ℝ) - alpha3_inv_mz.value) ∈
      Set.Icc (210 / 10 : ℝ) (211 / 10) ∧
    ((alpha1_inv_mz.value : ℝ) - alpha3_inv_mz.value) ∈
      Set.Icc (505 / 10 : ℝ) (506 / 10) ∧
    ((glueball_2pp.value : ℝ) - glueball_0pp.value = 68 / 100 ∧
     (glueball_0mp.value : ℝ) - glueball_2pp.value = 17 / 100 ∧
     ((glueball_2pp.value : ℝ) - glueball_0pp.value) /
       ((glueball_0mp.value : ℝ) - glueball_2pp.value) = 4) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) := by
  refine ⟨fun a1 a2 a3 => by ring,
          by rw [Set.mem_Icc]; norm_num [alpha1_inv_mz, alpha2_inv_mz],
          by rw [Set.mem_Icc]; norm_num [alpha2_inv_mz, alpha3_inv_mz],
          by rw [Set.mem_Icc]; norm_num [alpha1_inv_mz, alpha3_inv_mz],
          ⟨by norm_num [glueball_2pp, glueball_0pp],
           by norm_num [glueball_0mp, glueball_2pp],
           by norm_num [glueball_2pp, glueball_0pp, glueball_0mp]⟩,
          asymptoticFreedomTest_consistent,
          glueballMassGapTest_consistent⟩

noncomputable def xval_s999_treeElectricChargeSq (mW mZ v : ℝ) : ℝ :=
  (4 * mW ^ 2 / v ^ 2) * (1 - (mW / mZ) ^ 2)

theorem xval_s999_electroweak_electric_charge_and_weinberg_product_matches_derived :
    (∀ mW mZ v : ℝ, v ≠ 0 → mZ ≠ 0 →
      xval_s999_treeElectricChargeSq mW mZ v =
        4 * mW ^ 2 * (mZ ^ 2 - mW ^ 2) / (v ^ 2 * mZ ^ 2)) ∧
    xval_s999_treeElectricChargeSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ) (higgs_vev.value : ℝ) ∈
      Set.Icc (951 / 10000 : ℝ) (953 / 10000) ∧
    (xval_s999_treeElectricChargeSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ) (higgs_vev.value : ℝ))⁻¹ ∈
      Set.Icc (1050 / 100 : ℝ) (1051 / 100) ∧
    ((w_boson_mass_cdf.value : ℝ) - w_boson_mass_cms.value = 733 / 10000 ∧
     7 * (w_boson_mass_cms.uncertainty : ℝ) <
       (w_boson_mass_cdf.value : ℝ) - w_boson_mass_cms.value) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [xval_s999_treeElectricChargeSq,
               w_boson_mass_cms, z_boson_mass_pdg, higgs_vev],
          by rw [Set.mem_Icc]; norm_num [xval_s999_treeElectricChargeSq,
               w_boson_mass_cms, z_boson_mass_pdg, higgs_vev],
          ⟨by norm_num [w_boson_mass_cdf, w_boson_mass_cms],
           by norm_num [w_boson_mass_cdf, w_boson_mass_cms]⟩,
          wBosonMassTest_consistent,
          zBosonMassTest_consistent,
          higgsMassTest_consistent⟩
  intro mW mZ v hv hmZ
  unfold xval_s999_treeElectricChargeSq
  field_simp [hv, hmZ]

theorem xval_s999_qcd_three_scale_running_ratios_and_bell_margin_matches_derived :
    (∀ a_tau a_mz a_tev : ℝ,
      a_tev⁻¹ - a_tau⁻¹ = (a_tev⁻¹ - a_mz⁻¹) + (a_mz⁻¹ - a_tau⁻¹)) ∧
    ((alpha_s_mz.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹ = 49000 / 9263 ∧
     (49000 / 9263 : ℝ) ∈ Set.Icc (528 / 100 : ℝ) (529 / 100)) ∧
    ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹ = 283000 / 34383 ∧
     (283000 / 34383 : ℝ) ∈ Set.Icc (823 / 100 : ℝ) (824 / 100)) ∧
    (∀ S ∈ Set.Icc (228 / 100 : ℝ) (246 / 100),
      S - 2 ∈ Set.Icc (28 / 100 : ℝ) (46 / 100) ∧
      8 - S ^ 2 ∈ Set.Icc (194 / 100 : ℝ) (281 / 100)) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨fun a_tau a_mz a_tev => by ring,
          ⟨by norm_num [alpha_s_mz, alpha_s_tau],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [alpha_s_1tev, alpha_s_tau],
           by rw [Set.mem_Icc]; norm_num⟩,
          ?_,
          alphaSTauTest_consistent,
          asymptoticFreedomTest_consistent,
          alphaS1TeVTest_consistent⟩
  intro S hS
  rw [Set.mem_Icc] at hS
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [hS.1, hS.2]
  · rw [Set.mem_Icc]
    constructor <;> nlinarith [hS.1, hS.2]

noncomputable def xval_s1003_treeHyperchargeCouplingSq (mW mZ v : ℝ) : ℝ :=
  4 * (mZ ^ 2 - mW ^ 2) / v ^ 2

noncomputable def xval_s1003_glueballLevelSplittingRatio (m0pp m2pp m0mp : ℝ) : ℝ :=
  (m2pp - m0pp) / (m0mp - m0pp)

theorem xval_s1003_electroweak_hypercharge_coupling_and_neutral_current_sum_matches_derived :
    (∀ mW mZ v : ℝ, v ≠ 0 → mZ ≠ 0 →
      (4 * mW ^ 2 / v ^ 2) + xval_s1003_treeHyperchargeCouplingSq mW mZ v =
        4 * mZ ^ 2 / v ^ 2 ∧
      (mW / mZ) ^ 2 * xval_s1003_treeHyperchargeCouplingSq mW mZ v =
        xval_s999_treeElectricChargeSq mW mZ v) ∧
    xval_s1003_treeHyperchargeCouplingSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ) (higgs_vev.value : ℝ) ∈
      Set.Icc (122 / 1000 : ℝ) (123 / 1000) ∧
    4 * (z_boson_mass_pdg.value : ℝ) ^ 2 / (higgs_vev.value : ℝ) ^ 2 ∈
      Set.Icc (548 / 1000 : ℝ) (549 / 1000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [xval_s1003_treeHyperchargeCouplingSq,
               w_boson_mass_cms, z_boson_mass_pdg, higgs_vev],
          by rw [Set.mem_Icc]; norm_num [z_boson_mass_pdg, higgs_vev],
          wBosonMassTest_consistent,
          zBosonMassTest_consistent,
          higgsMassTest_consistent⟩
  intro mW mZ v hv hmZ
  unfold xval_s1003_treeHyperchargeCouplingSq xval_s999_treeElectricChargeSq
  constructor <;> (field_simp [hv, hmZ]; try ring)

theorem xval_s1003_glueball_span_partition_and_qcd_coupling_product_matches_derived :
    (∀ m0pp m2pp m0mp : ℝ, m0mp - m0pp ≠ 0 →
      xval_s1003_glueballLevelSplittingRatio m0pp m2pp m0mp +
        (m0mp - m2pp) / (m0mp - m0pp) = 1) ∧
    (∀ a_tau a_mz a_tev : ℝ, a_mz ≠ 0 → a_tau ≠ 0 →
      (a_tev / a_mz) * (a_mz / a_tau) = a_tev / a_tau) ∧
    (xval_s1003_glueballLevelSplittingRatio
       (glueball_0pp.value : ℝ) (glueball_2pp.value : ℝ) (glueball_0mp.value : ℝ) = 4 / 5 ∧
     ((glueball_0mp.value : ℝ) - glueball_2pp.value) /
       ((glueball_0mp.value : ℝ) - glueball_0pp.value) = 1 / 5) ∧
    ((alpha_s_1tev.value : ℝ) / alpha_s_tau.value = 219 / 785 ∧
     (219 / 785 : ℝ) ∈ Set.Icc (27 / 100 : ℝ) (28 / 100)) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [xval_s1003_glueballLevelSplittingRatio,
                        glueball_0pp, glueball_2pp, glueball_0mp],
           by norm_num [glueball_0pp, glueball_2pp, glueball_0mp]⟩,
          ⟨by norm_num [alpha_s_1tev, alpha_s_tau],
           by rw [Set.mem_Icc]; norm_num⟩,
          glueballMassGapTest_consistent,
          asymptoticFreedomTest_consistent,
          alphaSTauTest_consistent,
          alphaS1TeVTest_consistent⟩
  · intro m0pp m2pp m0mp hspan
    unfold xval_s1003_glueballLevelSplittingRatio
    field_simp [hspan]
    try ring
  · intro a_tau a_mz a_tev hmz htau
    field_simp [hmz, htau]

noncomputable def xval_s1007_treeTanWeinbergSq (mW mZ : ℝ) : ℝ :=
  (mZ ^ 2 - mW ^ 2) / mW ^ 2

noncomputable def xval_s1007_qcdInverseRunningShare (a_tau a_mz a_tev : ℝ) : ℝ :=
  (a_mz⁻¹ - a_tau⁻¹) / (a_tev⁻¹ - a_tau⁻¹)

theorem xval_s1007_electroweak_tan_weinberg_sq_and_secant_identity_matches_derived :
    (∀ mW mZ v : ℝ, mW ≠ 0 → v ≠ 0 →
      xval_s1003_treeHyperchargeCouplingSq mW mZ v / (4 * mW ^ 2 / v ^ 2) =
        xval_s1007_treeTanWeinbergSq mW mZ ∧
      1 + xval_s1007_treeTanWeinbergSq mW mZ = (mZ / mW) ^ 2) ∧
    xval_s1007_treeTanWeinbergSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ) ∈
      Set.Icc (287 / 1000 : ℝ) (288 / 1000) ∧
    1 + xval_s1007_treeTanWeinbergSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ) ∈
      Set.Icc (1287 / 1000 : ℝ) (1288 / 1000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [xval_s1007_treeTanWeinbergSq,
               w_boson_mass_cms, z_boson_mass_pdg],
          by rw [Set.mem_Icc]; norm_num [xval_s1007_treeTanWeinbergSq,
               w_boson_mass_cms, z_boson_mass_pdg],
          wBosonMassTest_consistent,
          zBosonMassTest_consistent,
          higgsMassTest_consistent⟩
  intro mW mZ v hmW hv
  unfold xval_s1003_treeHyperchargeCouplingSq xval_s1007_treeTanWeinbergSq
  constructor <;> (field_simp [hmW, hv]; try ring)

theorem xval_s1007_qcd_inverse_running_partition_and_step_shares_matches_derived :
    (∀ a_tau a_mz a_tev : ℝ, a_tev⁻¹ - a_tau⁻¹ ≠ 0 →
      xval_s1007_qcdInverseRunningShare a_tau a_mz a_tev +
        (a_tev⁻¹ - a_mz⁻¹) / (a_tev⁻¹ - a_tau⁻¹) = 1) ∧
    (xval_s1007_qcdInverseRunningShare
       (alpha_s_tau.value : ℝ) (alpha_s_mz.value : ℝ) (alpha_s_1tev.value : ℝ) =
       10731 / 16697 ∧
     (10731 / 16697 : ℝ) ∈ Set.Icc (642 / 1000 : ℝ) (643 / 1000)) ∧
    (((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) /
       ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹) =
       5966 / 16697 ∧
     (5966 / 16697 : ℝ) ∈ Set.Icc (357 / 1000 : ℝ) (358 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_,
          ⟨by norm_num [xval_s1007_qcdInverseRunningShare,
                        alpha_s_tau, alpha_s_mz, alpha_s_1tev],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
           by rw [Set.mem_Icc]; norm_num⟩,
          alphaSTauTest_consistent,
          asymptoticFreedomTest_consistent,
          alphaS1TeVTest_consistent⟩
  intro a_tau a_mz a_tev hspan
  unfold xval_s1007_qcdInverseRunningShare
  field_simp [hspan]
  ring

theorem xval_s1011_ew_charge_tan_matches_derived :
    (∀ mW mZ v : ℝ, mW ≠ 0 → mZ ≠ 0 → v ≠ 0 →
      xval_s999_treeElectricChargeSq mW mZ v *
        (1 + xval_s1007_treeTanWeinbergSq mW mZ) =
        xval_s1003_treeHyperchargeCouplingSq mW mZ v ∧
      xval_s1003_treeHyperchargeCouplingSq mW mZ v -
        xval_s999_treeElectricChargeSq mW mZ v =
        xval_s999_treeElectricChargeSq mW mZ v *
          xval_s1007_treeTanWeinbergSq mW mZ) ∧
    1 - xval_s1007_treeTanWeinbergSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ) ∈
      Set.Icc (712 / 1000 : ℝ) (713 / 1000) ∧
    1 / (1 + xval_s1007_treeTanWeinbergSq
      (w_boson_mass_cms.value : ℝ) (z_boson_mass_pdg.value : ℝ)) ∈
      Set.Icc (776 / 1000 : ℝ) (777 / 1000) ∧
    TestablePrediction.isConsistent (alpha := WBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [xval_s1007_treeTanWeinbergSq,
               w_boson_mass_cms, z_boson_mass_pdg],
          by rw [Set.mem_Icc]; norm_num [xval_s1007_treeTanWeinbergSq,
               w_boson_mass_cms, z_boson_mass_pdg],
          wBosonMassTest_consistent,
          zBosonMassTest_consistent,
          higgsMassTest_consistent⟩
  intro mW mZ v hmW hmZ hv
  unfold xval_s999_treeElectricChargeSq xval_s1007_treeTanWeinbergSq
    xval_s1003_treeHyperchargeCouplingSq
  constructor <;> (field_simp [hmW, hmZ, hv]; try ring)

theorem xval_s1011_qcd_step_odds_matches_derived :
    (∀ a_tau a_mz a_tev : ℝ, a_tev⁻¹ - a_tau⁻¹ ≠ 0 → a_tev⁻¹ - a_mz⁻¹ ≠ 0 →
      xval_s1007_qcdInverseRunningShare a_tau a_mz a_tev /
        (1 - xval_s1007_qcdInverseRunningShare a_tau a_mz a_tev) =
        (a_mz⁻¹ - a_tau⁻¹) / (a_tev⁻¹ - a_mz⁻¹)) ∧
    (∀ m0pp m2pp m0mp : ℝ, m0mp - m0pp ≠ 0 → m2pp - m0pp ≠ 0 →
      (1 - xval_s1003_glueballLevelSplittingRatio m0pp m2pp m0mp) /
        xval_s1003_glueballLevelSplittingRatio m0pp m2pp m0mp =
        (m0mp - m2pp) / (m2pp - m0pp)) ∧
    (((alpha_s_mz.value : ℝ)⁻¹ - (alpha_s_tau.value : ℝ)⁻¹) /
       ((alpha_s_1tev.value : ℝ)⁻¹ - (alpha_s_mz.value : ℝ)⁻¹) = 10731 / 5966 ∧
     (10731 / 5966 : ℝ) ∈ Set.Icc (1798 / 1000 : ℝ) (1799 / 1000)) ∧
    (((glueball_0mp.value : ℝ) - glueball_2pp.value) /
       ((glueball_2pp.value : ℝ) - glueball_0pp.value) = 1 / 4) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaSTauTest) ∧
    TestablePrediction.isConsistent (alpha := AsymptoticFreedomTest) ∧
    TestablePrediction.isConsistent (alpha := AlphaS1TeVTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [alpha_s_tau, alpha_s_mz, alpha_s_1tev],
           by rw [Set.mem_Icc]; norm_num⟩,
          by norm_num [glueball_0pp, glueball_2pp, glueball_0mp],
          glueballMassGapTest_consistent,
          alphaSTauTest_consistent,
          asymptoticFreedomTest_consistent,
          alphaS1TeVTest_consistent⟩
  · intro a_tau a_mz a_tev hspan hhi
    have h1ms : 1 - (a_mz⁻¹ - a_tau⁻¹) / (a_tev⁻¹ - a_tau⁻¹) ≠ 0 := by
      intro h0
      apply hhi
      have h1 : (a_tev⁻¹ - a_tau⁻¹) * (1 - (a_mz⁻¹ - a_tau⁻¹) / (a_tev⁻¹ - a_tau⁻¹)) =
          a_tev⁻¹ - a_mz⁻¹ := by field_simp [hspan]; ring
      linarith [h1, mul_eq_zero_of_right (a_tev⁻¹ - a_tau⁻¹) h0]
    unfold xval_s1007_qcdInverseRunningShare
    field_simp [hspan, hhi, h1ms]
    ring
  · intro m0pp m2pp m0mp hspan hlo
    unfold xval_s1003_glueballLevelSplittingRatio
    field_simp [hspan, hlo]
    ring

assert_pure_kernel xval_s989_bell_2015_triple_intersection_and_tsirelson_matches_derived
assert_pure_kernel xval_s989_sm_gauge_couplings_and_cdf_tension_matches_derived
assert_pure_kernel xval_s991_electroweak_mass_ratios_and_gaps_matches_derived
assert_pure_kernel xval_s991_glueball_ratios_and_qcd_hierarchy_matches_derived
assert_pure_kernel xval_s995_higgs_quartic_vev_ratio_and_electroweak_sum_matches_derived
assert_pure_kernel xval_s995_sm_inverse_coupling_gaps_and_glueball_splitting_matches_derived
assert_pure_kernel xval_s999_electroweak_electric_charge_and_weinberg_product_matches_derived
assert_pure_kernel xval_s999_qcd_three_scale_running_ratios_and_bell_margin_matches_derived
assert_pure_kernel xval_s1003_electroweak_hypercharge_coupling_and_neutral_current_sum_matches_derived
assert_pure_kernel xval_s1003_glueball_span_partition_and_qcd_coupling_product_matches_derived
assert_pure_kernel xval_s1007_electroweak_tan_weinberg_sq_and_secant_identity_matches_derived
assert_pure_kernel xval_s1007_qcd_inverse_running_partition_and_step_shares_matches_derived
assert_pure_kernel xval_s1011_ew_charge_tan_matches_derived
assert_pure_kernel xval_s1011_qcd_step_odds_matches_derived

end PhysProof
