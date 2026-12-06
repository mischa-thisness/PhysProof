import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.ParticlePhysics.HiggsTest
import PhysProof.Util.AssertPureKernel

/-! Particle Zoo (PDG 2024) — 11 particle masses from PDG 2024 — Z boson through Upsilon, plus Z width and neutron/muon lifetimes. -/

set_option linter.style.longLine false
namespace PhysProof

def z_boson_mass : Measurement where
  experimentName := "Z boson mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 911880 / 10000
  uncertainty := 20 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def z_boson_width : Measurement where
  experimentName := "Z boson total width (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 24955 / 10000
  uncertainty := 23 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def electron_mass_mev : Measurement where
  experimentName := "Electron mass (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 51099895069 / 100000000000
  uncertainty := 16 / 100000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def muon_mass_mev : Measurement where
  experimentName := "Muon mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 1056583755 / 10000000
  uncertainty := 23 / 10000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def tau_lepton_mass : Measurement where
  experimentName := "Tau lepton mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 177693 / 100
  uncertainty := 9 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def proton_mass_mev : Measurement where
  experimentName := "Proton mass (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 93827208943 / 100000000
  uncertainty := 29 / 100000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def neutron_mass_mev : Measurement where
  experimentName := "Neutron mass (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 93956542194 / 100000000
  uncertainty := 48 / 100000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def pion_charged_mass : Measurement where
  experimentName := "Charged pion mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 13957039 / 100000
  uncertainty := 18 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def pion_neutral_mass : Measurement where
  experimentName := "Neutral pion mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 1349768 / 10000
  uncertainty := 5 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def kaon_charged_mass : Measurement where
  experimentName := "Charged kaon mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 493677 / 1000
  uncertainty := 13 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def jpsi_mass : Measurement where
  experimentName := "J/psi(1S) mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 3096900 / 1000
  uncertainty := 6 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def upsilon_mass : Measurement where
  experimentName := "Upsilon(1S) mass (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 946040 / 100
  uncertainty := 10 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def neutron_lifetime : Measurement where
  experimentName := "Neutron mean lifetime (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 8784 / 10
  uncertainty := 5 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

def muon_lifetime_us : Measurement where
  experimentName := "Muon mean lifetime (PDG 2024)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 21969811 / 10000000
  uncertainty := 22 / 10000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.time_

theorem z_boson_mass_consistent :
    z_boson_mass.consistentWith (Set.Icc 88 95) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [z_boson_mass]; norm_num)
    (by simp [z_boson_mass]; norm_num)

theorem z_boson_width_consistent :
    z_boson_width.consistentWith (Set.Icc 2 3) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [z_boson_width]; norm_num)
    (by simp [z_boson_width]; norm_num)

theorem electron_mass_consistent :
    electron_mass_mev.consistentWith (Set.Icc (1/10) 1) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [electron_mass_mev]; norm_num)
    (by simp [electron_mass_mev]; norm_num)

theorem muon_mass_consistent :
    muon_mass_mev.consistentWith (Set.Icc 100 120) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [muon_mass_mev]; norm_num)
    (by simp [muon_mass_mev]; norm_num)

theorem tau_mass_consistent :
    tau_lepton_mass.consistentWith (Set.Icc 1700 1900) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [tau_lepton_mass]; norm_num)
    (by simp [tau_lepton_mass]; norm_num)

theorem proton_mass_consistent :
    proton_mass_mev.consistentWith (Set.Icc 900 980) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [proton_mass_mev]; norm_num)
    (by simp [proton_mass_mev]; norm_num)

theorem neutron_mass_consistent :
    neutron_mass_mev.consistentWith (Set.Icc 900 980) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [neutron_mass_mev]; norm_num)
    (by simp [neutron_mass_mev]; norm_num)

theorem pion_charged_consistent :
    pion_charged_mass.consistentWith (Set.Icc 130 150) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [pion_charged_mass]; norm_num)
    (by simp [pion_charged_mass]; norm_num)

theorem pion_neutral_consistent :
    pion_neutral_mass.consistentWith (Set.Icc 130 145) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [pion_neutral_mass]; norm_num)
    (by simp [pion_neutral_mass]; norm_num)

theorem kaon_mass_consistent :
    kaon_charged_mass.consistentWith (Set.Icc 480 510) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [kaon_charged_mass]; norm_num)
    (by simp [kaon_charged_mass]; norm_num)

theorem jpsi_mass_consistent :
    jpsi_mass.consistentWith (Set.Icc 3000 3200) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [jpsi_mass]; norm_num)
    (by simp [jpsi_mass]; norm_num)

theorem upsilon_mass_consistent :
    upsilon_mass.consistentWith (Set.Icc 9300 9600) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [upsilon_mass]; norm_num)
    (by simp [upsilon_mass]; norm_num)

theorem neutron_lifetime_consistent :
    neutron_lifetime.consistentWith (Set.Icc 870 890) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [neutron_lifetime]; norm_num)
    (by simp [neutron_lifetime]; norm_num)

theorem muon_lifetime_consistent :
    muon_lifetime_us.consistentWith (Set.Icc 2 (5/2)) :=
  Measurement.consistentWith_Icc _ _ _
    (by simp [muon_lifetime_us]; norm_num)
    (by simp [muon_lifetime_us]; norm_num)

theorem neutron_heavier_than_proton :
    (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty <
    (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty := by
  simp [proton_mass_mev, neutron_mass_mev]
  norm_num

theorem pion_mass_splitting :
    (pion_neutral_mass.value : ℝ) + pion_neutral_mass.uncertainty <
    (pion_charged_mass.value : ℝ) - pion_charged_mass.uncertainty := by
  simp [pion_neutral_mass, pion_charged_mass]
  norm_num

theorem lepton_mass_hierarchy :
    (electron_mass_mev.value : ℝ) + electron_mass_mev.uncertainty <
    (muon_mass_mev.value : ℝ) - muon_mass_mev.uncertainty ∧
    (muon_mass_mev.value : ℝ) + muon_mass_mev.uncertainty <
    (tau_lepton_mass.value : ℝ) - tau_lepton_mass.uncertainty := by
  simp [electron_mass_mev, muon_mass_mev, tau_lepton_mass]
  constructor <;> norm_num

theorem neutron_beta_decay_kinematically_open :
    (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty +
      ((electron_mass_mev.value : ℝ) + electron_mass_mev.uncertainty) <
    (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty := by
  simp [proton_mass_mev, neutron_mass_mev, electron_mass_mev]
  norm_num

theorem neutron_beta_decay_Q_value :
    neutron_mass_mev.value - proton_mass_mev.value - electron_mass_mev.value
      = 78233355931 / 100000000000 := by
  norm_num [neutron_mass_mev, proton_mass_mev, electron_mass_mev]

theorem proton_beta_plus_channel_kinematically_closed :
    (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty <
    (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty +
      ((electron_mass_mev.value : ℝ) - electron_mass_mev.uncertainty) := by
  simp [proton_mass_mev, neutron_mass_mev, electron_mass_mev]
  norm_num

inductive ZooZBosonMassTest : Type

noncomputable instance : TestablePrediction ZooZBosonMassTest where
  theoreticalBound := Set.Icc 88 95
  measurement := z_boson_mass

theorem zooZBosonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) := by
  change z_boson_mass.consistentWith (Set.Icc 88 95)
  exact z_boson_mass_consistent

inductive ZBosonWidthTest : Type

noncomputable instance : TestablePrediction ZBosonWidthTest where
  theoreticalBound := Set.Icc 2 3
  measurement := z_boson_width

theorem zBosonWidthTest_consistent :
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) := by
  change z_boson_width.consistentWith (Set.Icc 2 3)
  exact z_boson_width_consistent

inductive ElectronMassTest : Type

noncomputable instance : TestablePrediction ElectronMassTest where
  theoreticalBound := Set.Icc (1/10) 1
  measurement := electron_mass_mev

theorem electronMassTest_consistent :
    TestablePrediction.isConsistent (alpha := ElectronMassTest) := by
  change electron_mass_mev.consistentWith (Set.Icc (1/10) 1)
  exact electron_mass_consistent

inductive MuonMassTest : Type

noncomputable instance : TestablePrediction MuonMassTest where
  theoreticalBound := Set.Icc 100 120
  measurement := muon_mass_mev

theorem muonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := MuonMassTest) := by
  change muon_mass_mev.consistentWith (Set.Icc 100 120)
  exact muon_mass_consistent

inductive TauMassTest : Type

noncomputable instance : TestablePrediction TauMassTest where
  theoreticalBound := Set.Icc 1700 1900
  measurement := tau_lepton_mass

theorem tauMassTest_consistent :
    TestablePrediction.isConsistent (alpha := TauMassTest) := by
  change tau_lepton_mass.consistentWith (Set.Icc 1700 1900)
  exact tau_mass_consistent

inductive ProtonMassTest : Type

noncomputable instance : TestablePrediction ProtonMassTest where
  theoreticalBound := Set.Icc 900 980
  measurement := proton_mass_mev

theorem protonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := ProtonMassTest) := by
  change proton_mass_mev.consistentWith (Set.Icc 900 980)
  exact proton_mass_consistent

inductive NeutronMassTest : Type

noncomputable instance : TestablePrediction NeutronMassTest where
  theoreticalBound := Set.Icc 900 980
  measurement := neutron_mass_mev

theorem neutronMassTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutronMassTest) := by
  change neutron_mass_mev.consistentWith (Set.Icc 900 980)
  exact neutron_mass_consistent

inductive PionChargedMassTest : Type

noncomputable instance : TestablePrediction PionChargedMassTest where
  theoreticalBound := Set.Icc 130 150
  measurement := pion_charged_mass

theorem pionChargedMassTest_consistent :
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) := by
  change pion_charged_mass.consistentWith (Set.Icc 130 150)
  exact pion_charged_consistent

inductive PionNeutralMassTest : Type

noncomputable instance : TestablePrediction PionNeutralMassTest where
  theoreticalBound := Set.Icc 130 145
  measurement := pion_neutral_mass

theorem pionNeutralMassTest_consistent :
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) := by
  change pion_neutral_mass.consistentWith (Set.Icc 130 145)
  exact pion_neutral_consistent

inductive KaonMassTest : Type

noncomputable instance : TestablePrediction KaonMassTest where
  theoreticalBound := Set.Icc 480 510
  measurement := kaon_charged_mass

theorem kaonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := KaonMassTest) := by
  change kaon_charged_mass.consistentWith (Set.Icc 480 510)
  exact kaon_mass_consistent

inductive JpsiMassTest : Type

noncomputable instance : TestablePrediction JpsiMassTest where
  theoreticalBound := Set.Icc 3000 3200
  measurement := jpsi_mass

theorem jpsiMassTest_consistent :
    TestablePrediction.isConsistent (alpha := JpsiMassTest) := by
  change jpsi_mass.consistentWith (Set.Icc 3000 3200)
  exact jpsi_mass_consistent

inductive UpsilonMassTest : Type

noncomputable instance : TestablePrediction UpsilonMassTest where
  theoreticalBound := Set.Icc 9300 9600
  measurement := upsilon_mass

theorem upsilonMassTest_consistent :
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) := by
  change upsilon_mass.consistentWith (Set.Icc 9300 9600)
  exact upsilon_mass_consistent

inductive NeutronLifetimeTest : Type

noncomputable instance : TestablePrediction NeutronLifetimeTest where
  theoreticalBound := Set.Icc 870 890
  measurement := neutron_lifetime

theorem neutronLifetimeTest_consistent :
    TestablePrediction.isConsistent (alpha := NeutronLifetimeTest) := by
  change neutron_lifetime.consistentWith (Set.Icc 870 890)
  exact neutron_lifetime_consistent

inductive MuonLifetimeTest : Type

noncomputable instance : TestablePrediction MuonLifetimeTest where
  theoreticalBound := Set.Icc 2 (5/2)
  measurement := muon_lifetime_us

theorem muonLifetimeTest_consistent :
    TestablePrediction.isConsistent (alpha := MuonLifetimeTest) := by
  change muon_lifetime_us.consistentWith (Set.Icc 2 (5/2))
  exact muon_lifetime_consistent

theorem pdg2024_mass_hierarchy_long_chain_1sigma :
    (proton_mass_mev.value : ℝ) +
      (proton_mass_mev.uncertainty : ℝ) <
    (neutron_mass_mev.value : ℝ) -
      (neutron_mass_mev.uncertainty : ℝ) ∧
    (pion_neutral_mass.value : ℝ) +
      (pion_neutral_mass.uncertainty : ℝ) <
    (pion_charged_mass.value : ℝ) -
      (pion_charged_mass.uncertainty : ℝ) ∧
    (electron_mass_mev.value : ℝ) +
      (electron_mass_mev.uncertainty : ℝ) <
    (muon_mass_mev.value : ℝ) -
      (muon_mass_mev.uncertainty : ℝ) ∧
    (muon_mass_mev.value : ℝ) +
      (muon_mass_mev.uncertainty : ℝ) <
    (tau_lepton_mass.value : ℝ) -
      (tau_lepton_mass.uncertainty : ℝ) :=
  ⟨neutron_heavier_than_proton,
   pion_mass_splitting,
   lepton_mass_hierarchy.1,
   lepton_mass_hierarchy.2⟩

def planck_h_MeVs : ℚ := 662607015 / (1602176634 * 10 ^ 20)

noncomputable def gFermiSq_tree_MeVm4 : ℝ :=
  96 * Real.pi ^ 2 * (planck_h_MeVs : ℝ) /
    ((muon_mass_mev.value : ℝ) ^ 5 * ((muon_lifetime_us.value : ℝ) / 10 ^ 6))

theorem gFermiSq_tree_in_band :
    gFermiSq_tree_MeVm4 ∈ Set.Icc (13543 / 10 ^ 26 : ℝ) (13546 / 10 ^ 26) := by
  have hpi2_lo : (986902225 / 10 ^ 8 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hpi2_hi : Real.pi ^ 2 ≤ (986965056 / 10 ^ 8 : ℝ) := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  unfold gFermiSq_tree_MeVm4
  simp only [muon_mass_mev, muon_lifetime_us, planck_h_MeVs]
  push_cast
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [hpi2_lo]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [hpi2_hi]

theorem fermi_constant_radiative_gap_in_band :
    ((fermiConstant_GeVm2 / 10 ^ 6) ^ 2 - gFermiSq_tree_MeVm4) ∈
      Set.Icc (59 / 10 ^ 26 : ℝ) (61 / 10 ^ 26) := by
  have hpi2_lo : (986902225 / 10 ^ 8 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.pi_gt_d4, Real.pi_pos]
  have hpi2_hi : Real.pi ^ 2 ≤ (986965056 / 10 ^ 8 : ℝ) := by
    nlinarith [Real.pi_lt_d4, Real.pi_pos]
  unfold fermiConstant_GeVm2 gFermiSq_tree_MeVm4
  simp only [muon_mass_mev, muon_lifetime_us, planck_h_MeVs]
  push_cast
  rw [Set.mem_Icc]
  constructor
  · rw [le_sub_comm, div_le_iff₀ (by positivity)]
    nlinarith [hpi2_hi]
  · rw [sub_le_comm, le_div_iff₀ (by positivity)]
    nlinarith [hpi2_lo]

def zoo_betaDecayQValue (m_n m_p m_e : ℚ) : ℚ := m_n - m_p - m_e

theorem zoo_muon_fermi_tree_extraction_matches_derived :
    gFermiSq_tree_MeVm4 ∈ Set.Icc (13543 / 10 ^ 26 : ℝ) (13546 / 10 ^ 26) ∧
    ((fermiConstant_GeVm2 / 10 ^ 6) ^ 2 - gFermiSq_tree_MeVm4) ∈
      Set.Icc (59 / 10 ^ 26 : ℝ) (61 / 10 ^ 26) ∧
    higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonLifetimeTest) :=
  ⟨gFermiSq_tree_in_band,
   fermi_constant_radiative_gap_in_band,
   higgsVev_derived_mem_band,
   muonMassTest_consistent,
   muonLifetimeTest_consistent⟩

theorem zoo_neutron_beta_decay_kinematics_matches_derived :
    zoo_betaDecayQValue neutron_mass_mev.value proton_mass_mev.value electron_mass_mev.value
      = 78233355931 / 100000000000 ∧
    (0 : ℚ) <
      zoo_betaDecayQValue neutron_mass_mev.value proton_mass_mev.value electron_mass_mev.value ∧
    (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty +
      ((electron_mass_mev.value : ℝ) + electron_mass_mev.uncertainty) <
      (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty ∧
    (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty <
      (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty +
        ((electron_mass_mev.value : ℝ) - electron_mass_mev.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ElectronMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronLifetimeTest) := by
  refine ⟨neutron_beta_decay_Q_value, ?_, neutron_beta_decay_kinematically_open,
    proton_beta_plus_channel_kinematically_closed, neutronMassTest_consistent,
    protonMassTest_consistent, electronMassTest_consistent, neutronLifetimeTest_consistent⟩
  rw [zoo_betaDecayQValue, neutron_beta_decay_Q_value]
  norm_num

example : gFermiSq_tree_MeVm4 ∈ Set.Icc (13543 / 10 ^ 26 : ℝ) (13546 / 10 ^ 26) :=
  zoo_muon_fermi_tree_extraction_matches_derived.1
example :
    zoo_betaDecayQValue neutron_mass_mev.value proton_mass_mev.value electron_mass_mev.value
      = 78233355931 / 100000000000 :=
  zoo_neutron_beta_decay_kinematics_matches_derived.1
assert_pure_kernel zoo_muon_fermi_tree_extraction_matches_derived
assert_pure_kernel zoo_neutron_beta_decay_kinematics_matches_derived

noncomputable def zoo_w5_koideRatio (m_e m_mu m_tau : ℝ) : ℝ :=
  (m_e + m_mu + m_tau) / (Real.sqrt m_e + Real.sqrt m_mu + Real.sqrt m_tau) ^ 2

def zoo_w5_tauDecayQValue (m_tau m_meson : ℚ) : ℚ := m_tau - m_meson

def zoo_w5_pionEmMassSqSplitting (m_pic m_pi0 : ℚ) : ℚ := m_pic ^ 2 - m_pi0 ^ 2

noncomputable def zoo_w5_narrowWidthRatio (width mass : ℝ) : ℝ := width / mass

noncomputable def zoo_w5_ewNeutralCouplingSq (m_Z v : ℝ) : ℝ := 4 * m_Z ^ 2 / v ^ 2

theorem zoo_w5_koideRatio_in_band :
    zoo_w5_koideRatio electron_mass_mev.value muon_mass_mev.value tau_lepton_mass.value ∈
      Set.Icc (66666 / 100000 : ℝ) (66667 / 100000) := by
  have he_lo : (71484 / 100000 : ℝ) ≤ Real.sqrt (electron_mass_mev.value : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    simp only [electron_mass_mev]; push_cast; norm_num
  have he_hi : Real.sqrt (electron_mass_mev.value : ℝ) ≤ 71485 / 100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [electron_mass_mev]; push_cast; norm_num
  have hmu_lo : (1027902 / 100000 : ℝ) ≤ Real.sqrt (muon_mass_mev.value : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    simp only [muon_mass_mev]; push_cast; norm_num
  have hmu_hi : Real.sqrt (muon_mass_mev.value : ℝ) ≤ 1027903 / 100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [muon_mass_mev]; push_cast; norm_num
  have htau_lo : (4215364 / 100000 : ℝ) ≤ Real.sqrt (tau_lepton_mass.value : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    simp only [tau_lepton_mass]; push_cast; norm_num
  have htau_hi : Real.sqrt (tau_lepton_mass.value : ℝ) ≤ 4215365 / 100000 := by
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    simp only [tau_lepton_mass]; push_cast; norm_num
  have hsum_lo :
      (5314750 / 100000 : ℝ) ≤
        Real.sqrt (electron_mass_mev.value : ℝ) +
          Real.sqrt (muon_mass_mev.value : ℝ) +
          Real.sqrt (tau_lepton_mass.value : ℝ) := by linarith
  have hsum_hi :
      Real.sqrt (electron_mass_mev.value : ℝ) +
        Real.sqrt (muon_mass_mev.value : ℝ) +
        Real.sqrt (tau_lepton_mass.value : ℝ) ≤ 5314753 / 100000 := by linarith
  have hsq_lo :
      (5314750 / 100000 : ℝ) ^ 2 ≤
        (Real.sqrt (electron_mass_mev.value : ℝ) +
          Real.sqrt (muon_mass_mev.value : ℝ) +
          Real.sqrt (tau_lepton_mass.value : ℝ)) ^ 2 := by nlinarith [hsum_lo]
  have hsq_hi :
      (Real.sqrt (electron_mass_mev.value : ℝ) +
        Real.sqrt (muon_mass_mev.value : ℝ) +
        Real.sqrt (tau_lepton_mass.value : ℝ)) ^ 2 ≤ (5314753 / 100000 : ℝ) ^ 2 := by
    nlinarith [hsum_lo, hsum_hi]
  have hnum :
      (electron_mass_mev.value : ℝ) + muon_mass_mev.value + tau_lepton_mass.value =
        188309937445069 / 100000000000 := by
    simp only [electron_mass_mev, muon_mass_mev, tau_lepton_mass]; norm_num
  have hsq_pos :
      (0 : ℝ) <
        (Real.sqrt (electron_mass_mev.value : ℝ) +
          Real.sqrt (muon_mass_mev.value : ℝ) +
          Real.sqrt (tau_lepton_mass.value : ℝ)) ^ 2 := by positivity
  unfold zoo_w5_koideRatio
  rw [hnum, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hsq_pos]
    linarith [hsq_hi]
  · rw [div_le_iff₀ hsq_pos]
    linarith [hsq_lo]

theorem zoo_w5_koide_and_tau_hadronic_kinematics_matches_derived :
    zoo_w5_koideRatio electron_mass_mev.value muon_mass_mev.value tau_lepton_mass.value ∈
      Set.Icc (66666 / 100000 : ℝ) (66667 / 100000) ∧
    ((electron_mass_mev.value : ℝ) + electron_mass_mev.uncertainty <
      (muon_mass_mev.value : ℝ) - muon_mass_mev.uncertainty ∧
     (muon_mass_mev.value : ℝ) + muon_mass_mev.uncertainty <
      (tau_lepton_mass.value : ℝ) - tau_lepton_mass.uncertainty) ∧
    (1600 : ℚ) < zoo_w5_tauDecayQValue tau_lepton_mass.value pion_charged_mass.value ∧
    (1280 : ℚ) < zoo_w5_tauDecayQValue tau_lepton_mass.value kaon_charged_mass.value ∧
    TestablePrediction.isConsistent (alpha := ElectronMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) := by
  refine ⟨zoo_w5_koideRatio_in_band, lepton_mass_hierarchy, ?_, ?_,
    electronMassTest_consistent, muonMassTest_consistent, tauMassTest_consistent,
    pionChargedMassTest_consistent, kaonMassTest_consistent⟩
  · simp only [zoo_w5_tauDecayQValue, tau_lepton_mass, pion_charged_mass]; norm_num
  · simp only [zoo_w5_tauDecayQValue, tau_lepton_mass, kaon_charged_mass]; norm_num

theorem zoo_w5_meson_gmor_and_z_narrow_width_matches_derived :
    zoo_w5_narrowWidthRatio z_boson_width.value z_boson_mass.value ∈
      Set.Icc (273 / 10000 : ℝ) (274 / 10000) ∧
    zoo_w5_ewNeutralCouplingSq z_boson_mass.value higgs_vev.value ∈
      Set.Icc (548 / 1000 : ℝ) (549 / 1000) ∧
    zoo_w5_pionEmMassSqSplitting pion_charged_mass.value pion_neutral_mass.value ∈
      Set.Icc (1261 : ℚ) 1262 ∧
    (pion_neutral_mass.value : ℝ) + pion_neutral_mass.uncertainty <
      (pion_charged_mass.value : ℝ) - pion_charged_mass.uncertainty ∧
    (upsilon_mass.value : ℝ) / jpsi_mass.value ∈ Set.Icc (305 / 100 : ℝ) (306 / 100) ∧
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) := by
  refine ⟨?_, ?_, ?_, pion_mass_splitting, ?_,
    zooZBosonMassTest_consistent, zBosonWidthTest_consistent,
    pionNeutralMassTest_consistent, jpsiMassTest_consistent, upsilonMassTest_consistent⟩
  · simp only [zoo_w5_narrowWidthRatio, z_boson_width, z_boson_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w5_ewNeutralCouplingSq, z_boson_mass, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w5_pionEmMassSqSplitting, pion_charged_mass, pion_neutral_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [upsilon_mass, jpsi_mass, Set.mem_Icc]
    constructor <;> norm_num

def zoo_w4_gmorMassSqRatio (m_K m_pi : ℚ) : ℚ :=
  m_K ^ 2 / m_pi ^ 2

def zoo_w4_kaonTwoPionQValue (m_K m_pic m_pi0 : ℚ) : ℚ :=
  m_K - m_pic - m_pi0

def zoo_w4_kaonThreePionQValue (m_K m_pic : ℚ) : ℚ :=
  m_K - 3 * m_pic

theorem zoo_w4_chiral_gmor_and_kaon_decay_kinematics_matches_derived :
    zoo_w4_gmorMassSqRatio kaon_charged_mass.value pion_charged_mass.value ∈
      Set.Icc (1251 / 100 : ℚ) (1252 / 100) ∧
    zoo_w4_kaonTwoPionQValue kaon_charged_mass.value pion_charged_mass.value
        pion_neutral_mass.value = 21912981 / 100000 ∧
    zoo_w4_kaonThreePionQValue kaon_charged_mass.value pion_charged_mass.value =
      7496583 / 100000 ∧
    pion_charged_mass.value - muon_mass_mev.value = 67824029 / 2000000 ∧
    ((electron_mass_mev.value : ℝ) + electron_mass_mev.uncertainty <
       (muon_mass_mev.value : ℝ) - muon_mass_mev.uncertainty ∧
     (muon_mass_mev.value : ℝ) + muon_mass_mev.uncertainty <
       (pion_neutral_mass.value : ℝ) - pion_neutral_mass.uncertainty ∧
     (pion_neutral_mass.value : ℝ) + pion_neutral_mass.uncertainty <
       (pion_charged_mass.value : ℝ) - pion_charged_mass.uncertainty ∧
     (pion_charged_mass.value : ℝ) + pion_charged_mass.uncertainty <
       (kaon_charged_mass.value : ℝ) - kaon_charged_mass.uncertainty ∧
     (kaon_charged_mass.value : ℝ) + kaon_charged_mass.uncertainty <
       (proton_mass_mev.value : ℝ) - proton_mass_mev.uncertainty ∧
     (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty <
       (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    kaonMassTest_consistent, pionChargedMassTest_consistent,
    pionNeutralMassTest_consistent⟩
  · simp only [zoo_w4_gmorMassSqRatio, kaon_charged_mass, pion_charged_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold zoo_w4_kaonTwoPionQValue kaon_charged_mass pion_charged_mass pion_neutral_mass
    norm_num
  · unfold zoo_w4_kaonThreePionQValue kaon_charged_mass pion_charged_mass
    norm_num
  · unfold pion_charged_mass muon_mass_mev
    norm_num
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      norm_num [electron_mass_mev, muon_mass_mev, pion_neutral_mass,
        pion_charged_mass, kaon_charged_mass, proton_mass_mev, neutron_mass_mev]

theorem zoo_w4_nucleon_lepton_mass_ratios_and_isospin_matches_derived :
    proton_mass_mev.value / electron_mass_mev.value ∈
      Set.Icc (18361526 / 10000 : ℚ) (18361527 / 10000) ∧
    muon_mass_mev.value / electron_mass_mev.value ∈
      Set.Icc (2067682 / 10000 : ℚ) (2067683 / 10000) ∧
    neutron_mass_mev.value - proton_mass_mev.value = 129333251 / 100000000 ∧
    neutron_mass_mev.value - proton_mass_mev.value =
      zoo_betaDecayQValue neutron_mass_mev.value proton_mass_mev.value
        electron_mass_mev.value + electron_mass_mev.value ∧
    (proton_mass_mev.value < jpsi_mass.value ∧
     jpsi_mass.value < upsilon_mass.value ∧
     upsilon_mass.value < z_boson_mass.value * 1000) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) ∧
    TestablePrediction.isConsistent (alpha := ElectronMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    protonMassTest_consistent, neutronMassTest_consistent,
    electronMassTest_consistent, muonMassTest_consistent⟩
  · simp only [proton_mass_mev, electron_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [muon_mass_mev, electron_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · unfold neutron_mass_mev proton_mass_mev
    norm_num
  · unfold zoo_betaDecayQValue
    ring
  · unfold proton_mass_mev jpsi_mass upsilon_mass z_boson_mass
    refine ⟨by norm_num, by norm_num, by norm_num⟩

def zoo_w12_dileptonQValue (m_parent m_lepton : ℚ) : ℚ :=
  m_parent - 2 * m_lepton

def zoo_w12_fractionalMassSplitting (m_heavy m_light : ℚ) : ℚ :=
  (m_heavy - m_light) / m_light

theorem zoo_w12_quarkonium_lepton_thresholds_and_tau_muon_ratio_matches_derived :
    tau_lepton_mass.value / muon_mass_mev.value ∈
      Set.Icc (16817 / 1000 : ℚ) (16818 / 1000) ∧
    tau_lepton_mass.value / proton_mass_mev.value ∈
      Set.Icc (1893 / 1000 : ℚ) (1894 / 1000) ∧
    ((2885 : ℚ) < zoo_w12_dileptonQValue jpsi_mass.value muon_mass_mev.value ∧
     (1220 : ℚ) < zoo_w12_dileptonQValue jpsi_mass.value proton_mass_mev.value ∧
     zoo_w12_dileptonQValue jpsi_mass.value tau_lepton_mass.value = -45696 / 100 ∧
     zoo_w12_dileptonQValue upsilon_mass.value tau_lepton_mass.value = 590654 / 100) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_⟩,
    jpsiMassTest_consistent, upsilonMassTest_consistent,
    tauMassTest_consistent, muonMassTest_consistent, protonMassTest_consistent⟩
  · simp only [tau_lepton_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [tau_lepton_mass, proton_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · unfold zoo_w12_dileptonQValue jpsi_mass muon_mass_mev; norm_num
  · unfold zoo_w12_dileptonQValue jpsi_mass proton_mass_mev; norm_num
  · unfold zoo_w12_dileptonQValue jpsi_mass tau_lepton_mass; norm_num
  · unfold zoo_w12_dileptonQValue upsilon_mass tau_lepton_mass; norm_num

theorem zoo_w12_weak_lifetime_hierarchy_and_pion_electromagnetic_fraction_matches_derived :
    neutron_lifetime.value / (muon_lifetime_us.value / 10 ^ 6) ∈
      Set.Icc (39982 / 100 * 10 ^ 6 : ℚ) (39983 / 100 * 10 ^ 6) ∧
    zoo_w12_fractionalMassSplitting pion_charged_mass.value pion_neutral_mass.value ∈
      Set.Icc (3403 / 100000 : ℚ) (3404 / 100000) ∧
    zoo_w12_fractionalMassSplitting neutron_mass_mev.value proton_mass_mev.value ∈
      Set.Icc (1378 / 1000000 : ℚ) (1379 / 1000000) ∧
    (∀ m_pic m_pi0 : ℚ,
       zoo_w5_pionEmMassSqSplitting m_pic m_pi0 = (m_pic - m_pi0) * (m_pic + m_pi0)) ∧
    ((proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty <
       (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty ∧
     (pion_neutral_mass.value : ℝ) + pion_neutral_mass.uncertainty <
       (pion_charged_mass.value : ℝ) - pion_charged_mass.uncertainty ∧
     (electron_mass_mev.value : ℝ) + electron_mass_mev.uncertainty <
       (muon_mass_mev.value : ℝ) - muon_mass_mev.uncertainty ∧
     (muon_mass_mev.value : ℝ) + muon_mass_mev.uncertainty <
       (tau_lepton_mass.value : ℝ) - tau_lepton_mass.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := NeutronLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := MuonLifetimeTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) := by
  refine ⟨?_, ?_, ?_, fun m_pic m_pi0 => by unfold zoo_w5_pionEmMassSqSplitting; ring,
    pdg2024_mass_hierarchy_long_chain_1sigma,
    neutronLifetimeTest_consistent, muonLifetimeTest_consistent,
    pionChargedMassTest_consistent, pionNeutralMassTest_consistent,
    neutronMassTest_consistent, protonMassTest_consistent⟩
  · simp only [neutron_lifetime, muon_lifetime_us, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w12_fractionalMassSplitting, pion_charged_mass, pion_neutral_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w12_fractionalMassSplitting, neutron_mass_mev, proton_mass_mev, Set.mem_Icc]
    constructor <;> norm_num

def zoo_w19_twoBodyNeutrinoEnergy (m_parent m_lepton : ℚ) : ℚ :=
  (m_parent ^ 2 - m_lepton ^ 2) / (2 * m_parent)

def zoo_w19_vMinusAHelicityRatio (m_pi m_e m_mu : ℚ) : ℚ :=
  (m_e / m_mu) ^ 2 * ((m_pi ^ 2 - m_e ^ 2) / (m_pi ^ 2 - m_mu ^ 2)) ^ 2

noncomputable def zoo_w19_breitWignerInvDenom (s mZ gammaZ : ℝ) : ℝ :=
  (s - mZ ^ 2) ^ 2 + mZ ^ 2 * gammaZ ^ 2

theorem zoo_w19_v_minus_a_helicity_suppression_and_pion_leptonic_kinematics_matches_derived :
    (∀ m_P m_l : ℚ, m_P ≠ 0 →
      (m_P - zoo_w19_twoBodyNeutrinoEnergy m_P m_l) ^ 2 -
        zoo_w19_twoBodyNeutrinoEnergy m_P m_l ^ 2 = m_l ^ 2) ∧
    zoo_w19_twoBodyNeutrinoEnergy pion_charged_mass.value muon_mass_mev.value ∈
      Set.Icc (2979 / 100 : ℚ) (2980 / 100) ∧
    zoo_w19_twoBodyNeutrinoEnergy kaon_charged_mass.value muon_mass_mev.value ∈
      Set.Icc (23553 / 100 : ℚ) (23554 / 100) ∧
    zoo_w19_vMinusAHelicityRatio pion_charged_mass.value
      electron_mass_mev.value muon_mass_mev.value ∈
      Set.Icc (1283 / 10000000 : ℚ) (1284 / 10000000) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ElectronMassTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    pionChargedMassTest_consistent, kaonMassTest_consistent,
    muonMassTest_consistent, electronMassTest_consistent⟩
  · intro m_P m_l hmP
    unfold zoo_w19_twoBodyNeutrinoEnergy
    field_simp
    ring
  · simp only [zoo_w19_twoBodyNeutrinoEnergy, pion_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w19_twoBodyNeutrinoEnergy, kaon_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w19_vMinusAHelicityRatio, pion_charged_mass, electron_mass_mev,
      muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num

theorem zoo_w19_z_pole_lorentzian_half_width_and_tau_kaon_pion_partition_matches_derived :
    (∀ mZ gammaZ : ℝ,
      zoo_w19_breitWignerInvDenom (mZ ^ 2 + mZ * gammaZ) mZ gammaZ =
        2 * zoo_w19_breitWignerInvDenom (mZ ^ 2) mZ gammaZ) ∧
    z_boson_mass.value * z_boson_width.value = 227559654 / 1000000 ∧
    (z_boson_width.value / z_boson_mass.value) ^ 2 ∈
      Set.Icc (748 / 1000000 : ℚ) (749 / 1000000) ∧
    (∀ m_tau m_K m_pic m_pi0 : ℚ,
      zoo_w5_tauDecayQValue m_tau m_pic - zoo_w5_tauDecayQValue m_tau m_K =
        zoo_w4_kaonTwoPionQValue m_K m_pic m_pi0 + m_pi0) ∧
    zoo_w5_tauDecayQValue tau_lepton_mass.value pion_charged_mass.value -
      zoo_w5_tauDecayQValue tau_lepton_mass.value kaon_charged_mass.value =
      35410661 / 100000 ∧
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) := by
  refine ⟨fun mZ gammaZ => by unfold zoo_w19_breitWignerInvDenom; ring,
    ?_, ?_,
    fun m_tau m_K m_pic m_pi0 => by unfold zoo_w5_tauDecayQValue zoo_w4_kaonTwoPionQValue; ring,
    ?_,
    zooZBosonMassTest_consistent, zBosonWidthTest_consistent,
    tauMassTest_consistent, kaonMassTest_consistent,
    pionChargedMassTest_consistent, pionNeutralMassTest_consistent⟩
  · simp only [z_boson_mass, z_boson_width]; norm_num
  · simp only [z_boson_width, z_boson_mass, Set.mem_Icc]; constructor <;> norm_num
  · unfold zoo_w5_tauDecayQValue tau_lepton_mass pion_charged_mass kaon_charged_mass; norm_num

def zoo_w23_twoBodyDaughterEnergy (m_parent m_lepton : ℚ) : ℚ :=
  (m_parent ^ 2 + m_lepton ^ 2) / (2 * m_parent)

noncomputable def zoo_w23_breitWignerPeakRatio (s mZ gammaZ : ℝ) : ℝ :=
  mZ ^ 2 * gammaZ ^ 2 / zoo_w19_breitWignerInvDenom s mZ gammaZ

theorem zoo_w23_two_body_charged_lepton_energy_and_dispersion_matches_derived :
    (∀ m_P m_l : ℚ, m_P ≠ 0 →
      zoo_w23_twoBodyDaughterEnergy m_P m_l + zoo_w19_twoBodyNeutrinoEnergy m_P m_l = m_P) ∧
    (∀ m_P m_l : ℚ, m_P ≠ 0 →
      zoo_w23_twoBodyDaughterEnergy m_P m_l ^ 2 -
        zoo_w19_twoBodyNeutrinoEnergy m_P m_l ^ 2 = m_l ^ 2) ∧
    zoo_w23_twoBodyDaughterEnergy pion_charged_mass.value muon_mass_mev.value ∈
      Set.Icc (10977 / 100 : ℚ) (10978 / 100) ∧
    zoo_w23_twoBodyDaughterEnergy pion_charged_mass.value muon_mass_mev.value -
      muon_mass_mev.value ∈ Set.Icc (411 / 100 : ℚ) (412 / 100) ∧
    zoo_w23_twoBodyDaughterEnergy kaon_charged_mass.value muon_mass_mev.value ∈
      Set.Icc (25814 / 100 : ℚ) (25815 / 100) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    pionChargedMassTest_consistent, kaonMassTest_consistent, muonMassTest_consistent⟩
  · intro m_P m_l hmP
    unfold zoo_w23_twoBodyDaughterEnergy zoo_w19_twoBodyNeutrinoEnergy
    field_simp
    ring
  · intro m_P m_l hmP
    unfold zoo_w23_twoBodyDaughterEnergy zoo_w19_twoBodyNeutrinoEnergy
    field_simp
    ring
  · simp only [zoo_w23_twoBodyDaughterEnergy, pion_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w23_twoBodyDaughterEnergy, pion_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w23_twoBodyDaughterEnergy, kaon_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num

theorem zoo_w23_breit_wigner_lineshape_and_quarkonium_z_scale_ratios_matches_derived :
    (∀ mZ gammaZ : ℝ, mZ ≠ 0 → gammaZ ≠ 0 →
      zoo_w23_breitWignerPeakRatio (mZ ^ 2) mZ gammaZ = 1) ∧
    (∀ mZ gammaZ : ℝ, mZ ≠ 0 → gammaZ ≠ 0 →
      zoo_w23_breitWignerPeakRatio (mZ ^ 2 + mZ * gammaZ) mZ gammaZ = 1 / 2) ∧
    upsilon_mass.value / jpsi_mass.value = 94604 / 30969 ∧
    upsilon_mass.value / jpsi_mass.value ∈ Set.Icc (3054 / 1000 : ℚ) (3055 / 1000) ∧
    (z_boson_mass.value * 1000) / upsilon_mass.value = 227970 / 23651 ∧
    (z_boson_mass.value * 1000) / upsilon_mass.value ∈ Set.Icc (963 / 100 : ℚ) (964 / 100) ∧
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    zooZBosonMassTest_consistent, zBosonWidthTest_consistent,
    upsilonMassTest_consistent, jpsiMassTest_consistent⟩
  · intro mZ gammaZ hmZ hgamma
    unfold zoo_w23_breitWignerPeakRatio zoo_w19_breitWignerInvDenom
    have hpos : mZ ^ 2 * gammaZ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hmZ) (pow_ne_zero 2 hgamma)
    field_simp
    ring
  · intro mZ gammaZ hmZ hgamma
    unfold zoo_w23_breitWignerPeakRatio zoo_w19_breitWignerInvDenom
    have hpos : mZ ^ 2 * gammaZ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hmZ) (pow_ne_zero 2 hgamma)
    field_simp
    ring
  · simp only [upsilon_mass, jpsi_mass]; norm_num
  · simp only [upsilon_mass, jpsi_mass, Set.mem_Icc]; constructor <;> norm_num
  · simp only [z_boson_mass, upsilon_mass]; norm_num
  · simp only [z_boson_mass, upsilon_mass, Set.mem_Icc]; constructor <;> norm_num

def zoo_w27_twoBodyDaughterVelocity (m_parent m_lepton : ℚ) : ℚ :=
  (m_parent ^ 2 - m_lepton ^ 2) / (m_parent ^ 2 + m_lepton ^ 2)

def zoo_w27_symmetricPairBetaSq (m_parent m_daughter : ℚ) : ℚ :=
  1 - 4 * m_daughter ^ 2 / m_parent ^ 2

theorem zoo_w27_two_body_lepton_velocity_and_lorentz_factor_matches_derived :
    (∀ m_P m_l : ℚ, m_P ≠ 0 → m_P ^ 2 + m_l ^ 2 ≠ 0 →
      zoo_w23_twoBodyDaughterEnergy m_P m_l * zoo_w27_twoBodyDaughterVelocity m_P m_l =
        zoo_w19_twoBodyNeutrinoEnergy m_P m_l) ∧
    (∀ m_P m_l : ℚ, m_P ≠ 0 → m_P ^ 2 + m_l ^ 2 ≠ 0 →
      1 - zoo_w27_twoBodyDaughterVelocity m_P m_l ^ 2 =
        (m_l / zoo_w23_twoBodyDaughterEnergy m_P m_l) ^ 2) ∧
    zoo_w27_twoBodyDaughterVelocity pion_charged_mass.value muon_mass_mev.value ∈
      Set.Icc (271 / 1000 : ℚ) (272 / 1000) ∧
    zoo_w27_twoBodyDaughterVelocity kaon_charged_mass.value muon_mass_mev.value ∈
      Set.Icc (912 / 1000 : ℚ) (913 / 1000) ∧
    zoo_w27_twoBodyDaughterVelocity tau_lepton_mass.value pion_charged_mass.value ∈
      Set.Icc (987 / 1000 : ℚ) (988 / 1000) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    pionChargedMassTest_consistent, kaonMassTest_consistent,
    muonMassTest_consistent, tauMassTest_consistent⟩
  · intro m_P m_l hmP hsum
    unfold zoo_w23_twoBodyDaughterEnergy zoo_w27_twoBodyDaughterVelocity
      zoo_w19_twoBodyNeutrinoEnergy
    field_simp
  · intro m_P m_l hmP hsum
    unfold zoo_w27_twoBodyDaughterVelocity zoo_w23_twoBodyDaughterEnergy
    field_simp
    ring
  · simp only [zoo_w27_twoBodyDaughterVelocity, pion_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w27_twoBodyDaughterVelocity, kaon_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w27_twoBodyDaughterVelocity, tau_lepton_mass, pion_charged_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem zoo_w27_quarkonium_pair_decay_velocity_and_kaon_pion_difference_matches_derived :
    (∀ m_P m_X : ℚ, m_P ≠ 0 →
      zoo_w27_symmetricPairBetaSq m_P m_X =
        zoo_w12_dileptonQValue m_P m_X * (m_P + 2 * m_X) / m_P ^ 2) ∧
    (∀ m_K m_pic m_pi0 : ℚ,
      zoo_w4_kaonTwoPionQValue m_K m_pic m_pi0 - zoo_w4_kaonThreePionQValue m_K m_pic =
        2 * m_pic - m_pi0) ∧
    zoo_w4_kaonTwoPionQValue kaon_charged_mass.value pion_charged_mass.value
        pion_neutral_mass.value -
      zoo_w4_kaonThreePionQValue kaon_charged_mass.value pion_charged_mass.value =
      14416398 / 100000 ∧
    zoo_w27_symmetricPairBetaSq jpsi_mass.value proton_mass_mev.value ∈
      Set.Icc (632 / 1000 : ℚ) (633 / 1000) ∧
    zoo_w27_symmetricPairBetaSq upsilon_mass.value tau_lepton_mass.value ∈
      Set.Icc (858 / 1000 : ℚ) (859 / 1000) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) := by
  refine ⟨?_,
    fun m_K m_pic m_pi0 => by unfold zoo_w4_kaonTwoPionQValue zoo_w4_kaonThreePionQValue; ring,
    ?_, ?_, ?_,
    jpsiMassTest_consistent, upsilonMassTest_consistent,
    protonMassTest_consistent, tauMassTest_consistent, kaonMassTest_consistent⟩
  · intro m_P m_X hmP
    unfold zoo_w27_symmetricPairBetaSq zoo_w12_dileptonQValue
    field_simp
    ring
  · unfold zoo_w4_kaonTwoPionQValue zoo_w4_kaonThreePionQValue
      kaon_charged_mass pion_charged_mass pion_neutral_mass
    norm_num
  · simp only [zoo_w27_symmetricPairBetaSq, jpsi_mass, proton_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w27_symmetricPairBetaSq, upsilon_mass, tau_lepton_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem zoo_w31_lepton_recoil_energy_matches_derived :
    (∀ m_P m_l : ℚ, m_P ≠ 0 →
      zoo_w23_twoBodyDaughterEnergy m_P m_l - m_l = (m_P - m_l) ^ 2 / (2 * m_P)) ∧
    (∀ m_P m_l : ℚ, m_P ≠ 0 →
      (zoo_w23_twoBodyDaughterEnergy m_P m_l - zoo_w19_twoBodyNeutrinoEnergy m_P m_l) / m_P =
        (m_l / m_P) ^ 2) ∧
    zoo_w23_twoBodyDaughterEnergy kaon_charged_mass.value muon_mass_mev.value -
      muon_mass_mev.value ∈ Set.Icc (15248 / 100 : ℚ) (15249 / 100) ∧
    zoo_w23_twoBodyDaughterEnergy tau_lepton_mass.value pion_charged_mass.value ∈
      Set.Icc (89394 / 100 : ℚ) (89395 / 100) ∧
    zoo_w19_twoBodyNeutrinoEnergy tau_lepton_mass.value pion_charged_mass.value ∈
      Set.Icc (88298 / 100 : ℚ) (88299 / 100) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := TauMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    kaonMassTest_consistent, muonMassTest_consistent,
    tauMassTest_consistent, pionChargedMassTest_consistent⟩
  · intro m_P m_l hmP
    unfold zoo_w23_twoBodyDaughterEnergy
    field_simp
    ring
  · intro m_P m_l hmP
    unfold zoo_w23_twoBodyDaughterEnergy zoo_w19_twoBodyNeutrinoEnergy
    field_simp
    ring
  · simp only [zoo_w23_twoBodyDaughterEnergy, kaon_charged_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w23_twoBodyDaughterEnergy, tau_lepton_mass, pion_charged_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w19_twoBodyNeutrinoEnergy, tau_lepton_mass, pion_charged_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem zoo_w31_z_lineshape_detuning_matches_derived :
    (∀ mZ gammaZ delta : ℝ,
      zoo_w19_breitWignerInvDenom (mZ ^ 2 - delta) mZ gammaZ =
        zoo_w19_breitWignerInvDenom (mZ ^ 2 + delta) mZ gammaZ) ∧
    (∀ mZ gammaZ : ℝ,
      zoo_w19_breitWignerInvDenom (mZ ^ 2 + 2 * mZ * gammaZ) mZ gammaZ =
        5 * zoo_w19_breitWignerInvDenom (mZ ^ 2) mZ gammaZ) ∧
    (∀ mZ gammaZ : ℝ, mZ ≠ 0 → gammaZ ≠ 0 →
      zoo_w23_breitWignerPeakRatio (mZ ^ 2 + 2 * mZ * gammaZ) mZ gammaZ = 1 / 5) ∧
    zoo_w27_symmetricPairBetaSq jpsi_mass.value muon_mass_mev.value ∈
      Set.Icc (995 / 1000 : ℚ) (996 / 1000) ∧
    zoo_w27_symmetricPairBetaSq upsilon_mass.value proton_mass_mev.value ∈
      Set.Icc (960 / 1000 : ℚ) (961 / 1000) ∧
    TestablePrediction.isConsistent (alpha := ZooZBosonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ZBosonWidthTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) ∧
    TestablePrediction.isConsistent (alpha := MuonMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) := by
  refine ⟨fun mZ gammaZ delta => by unfold zoo_w19_breitWignerInvDenom; ring,
    fun mZ gammaZ => by unfold zoo_w19_breitWignerInvDenom; ring,
    ?_, ?_, ?_,
    zooZBosonMassTest_consistent, zBosonWidthTest_consistent,
    jpsiMassTest_consistent, upsilonMassTest_consistent,
    muonMassTest_consistent, protonMassTest_consistent⟩
  · intro mZ gammaZ hmZ hgamma
    unfold zoo_w23_breitWignerPeakRatio zoo_w19_breitWignerInvDenom
    have hpos : mZ ^ 2 * gammaZ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hmZ) (pow_ne_zero 2 hgamma)
    field_simp
    ring
  · simp only [zoo_w27_symmetricPairBetaSq, jpsi_mass, muon_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [zoo_w27_symmetricPairBetaSq, upsilon_mass, proton_mass_mev, Set.mem_Icc]
    constructor <;> norm_num

example :
    zoo_w5_koideRatio electron_mass_mev.value muon_mass_mev.value tau_lepton_mass.value ∈
      Set.Icc (66666 / 100000 : ℝ) (66667 / 100000) :=
  zoo_w5_koide_and_tau_hadronic_kinematics_matches_derived.1
example :
    zoo_w5_narrowWidthRatio z_boson_width.value z_boson_mass.value ∈
      Set.Icc (273 / 10000 : ℝ) (274 / 10000) :=
  zoo_w5_meson_gmor_and_z_narrow_width_matches_derived.1
assert_pure_kernel zoo_w5_koide_and_tau_hadronic_kinematics_matches_derived
assert_pure_kernel zoo_w5_meson_gmor_and_z_narrow_width_matches_derived
assert_pure_kernel zoo_w4_chiral_gmor_and_kaon_decay_kinematics_matches_derived
assert_pure_kernel zoo_w4_nucleon_lepton_mass_ratios_and_isospin_matches_derived
assert_pure_kernel zoo_w12_quarkonium_lepton_thresholds_and_tau_muon_ratio_matches_derived
assert_pure_kernel zoo_w12_weak_lifetime_hierarchy_and_pion_electromagnetic_fraction_matches_derived
assert_pure_kernel zoo_w19_v_minus_a_helicity_suppression_and_pion_leptonic_kinematics_matches_derived
assert_pure_kernel zoo_w19_z_pole_lorentzian_half_width_and_tau_kaon_pion_partition_matches_derived
assert_pure_kernel zoo_w23_two_body_charged_lepton_energy_and_dispersion_matches_derived
assert_pure_kernel zoo_w23_breit_wigner_lineshape_and_quarkonium_z_scale_ratios_matches_derived
assert_pure_kernel zoo_w27_two_body_lepton_velocity_and_lorentz_factor_matches_derived
assert_pure_kernel zoo_w27_quarkonium_pair_decay_velocity_and_kaon_pion_difference_matches_derived
assert_pure_kernel zoo_w31_lepton_recoil_energy_matches_derived
assert_pure_kernel zoo_w31_z_lineshape_detuning_matches_derived

end PhysProof
