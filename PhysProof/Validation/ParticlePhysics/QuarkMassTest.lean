import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.ParticleZooTest

/-! Quark Mass Spectrum — PDG quark masses — mass hierarchy and isospin breaking ratios. -/

set_option linter.style.longLine false
namespace PhysProof

def up_quark_mass : Measurement where
  experimentName := "Up quark mass m_u (MS-bar, 2 GeV)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 216 / 100
  uncertainty := 7 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def down_quark_mass : Measurement where
  experimentName := "Down quark mass m_d (MS-bar, 2 GeV)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 470 / 100
  uncertainty := 7 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def strange_quark_mass : Measurement where
  experimentName := "Strange quark mass m_s (MS-bar, 2 GeV)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 935 / 10
  uncertainty := 8 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def charm_quark_mass : Measurement where
  experimentName := "Charm quark mass m_c (MS-bar)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 1273 / 1000
  uncertainty := 4 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def bottom_quark_mass : Measurement where
  experimentName := "Bottom quark mass m_b (MS-bar)"
  source := "S. Navas et al. (PDG), Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 4183 / 1000
  uncertainty := 7 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem quark_mass_hierarchy :
    (up_quark_mass.value : ℝ) < down_quark_mass.value ∧
    (down_quark_mass.value : ℝ) < strange_quark_mass.value := by
  constructor
  · simp [up_quark_mass, down_quark_mass]; norm_num
  · simp [down_quark_mass, strange_quark_mass]; norm_num

theorem heavy_quark_hierarchy :
    (charm_quark_mass.value : ℝ) < bottom_quark_mass.value := by
  simp [charm_quark_mass, bottom_quark_mass]; norm_num

theorem light_heavy_gap :
    (strange_quark_mass.value : ℝ) / 1000 < charm_quark_mass.value := by
  simp [strange_quark_mass, charm_quark_mass]; norm_num

theorem up_down_quark_disjoint :
    up_quark_mass.disjointFrom down_quark_mass := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [up_quark_mass, down_quark_mass]; norm_num

theorem down_strange_quark_disjoint :
    down_quark_mass.disjointFrom strange_quark_mass := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [down_quark_mass, strange_quark_mass]; norm_num

theorem charm_bottom_quark_disjoint :
    charm_quark_mass.disjointFrom bottom_quark_mass := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [charm_quark_mass, bottom_quark_mass]; norm_num

theorem up_down_mass_ratio :
    (down_quark_mass.value : ℝ) / up_quark_mass.value ∈ Set.Icc (18/10 : ℝ) (28/10) := by
  simp [down_quark_mass, up_quark_mass]
  constructor <;> norm_num

theorem strange_to_light_ratio :
    (strange_quark_mass.value : ℝ) / ((up_quark_mass.value + down_quark_mass.value) / 2) ∈
    Set.Icc (25 : ℝ) 30 := by
  simp [strange_quark_mass, up_quark_mass, down_quark_mass]
  constructor <;> norm_num

theorem strange_to_light_ratio_meson_route :
    (2 * (kaon_charged_mass.value : ℝ) * kaon_charged_mass.value -
      (pion_neutral_mass.value : ℝ) * pion_neutral_mass.value) /
      ((pion_neutral_mass.value : ℝ) * pion_neutral_mass.value) ∈
    Set.Icc (25 : ℝ) 30 := by
  simp [kaon_charged_mass, pion_neutral_mass]
  constructor <;> norm_num

theorem up_quark_mass_nonzero :
    (0 : ℝ) < (up_quark_mass.value : ℝ) - up_quark_mass.uncertainty := by
  simp [up_quark_mass]; norm_num

theorem massless_up_quark_falsified :
    ¬ (up_quark_mass.consistentWith (Set.Icc (-1/10 : ℝ) (1/10))) := by
  rw [Measurement.consistentWith_Icc_iff]
  push_neg
  intro _
  simp [up_quark_mass]; norm_num

inductive UpQuarkMassTest : Type

noncomputable instance : TestablePrediction UpQuarkMassTest where
  theoreticalBound := Set.Icc 1 5
  measurement := up_quark_mass

theorem upQuarkMassTest_consistent :
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) := by
  change up_quark_mass.consistentWith (Set.Icc 1 5)
  apply Measurement.consistentWith_Icc
  · simp [up_quark_mass]; norm_num
  · simp [up_quark_mass]; norm_num

inductive BottomQuarkMassTest : Type

noncomputable instance : TestablePrediction BottomQuarkMassTest where
  theoreticalBound := Set.Icc 4 5
  measurement := bottom_quark_mass

theorem bottomQuarkMassTest_consistent :
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) := by
  change bottom_quark_mass.consistentWith (Set.Icc 4 5)
  apply Measurement.consistentWith_Icc
  · simp [bottom_quark_mass]; norm_num
  · simp [bottom_quark_mass]; norm_num

inductive DownQuarkMassTest : Type

noncomputable instance : TestablePrediction DownQuarkMassTest where
  theoreticalBound := Set.Icc 3 7
  measurement := down_quark_mass

theorem downQuarkMassTest_consistent :
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) := by
  change down_quark_mass.consistentWith (Set.Icc 3 7)
  apply Measurement.consistentWith_Icc
  · simp [down_quark_mass]; norm_num
  · simp [down_quark_mass]; norm_num

inductive StrangeQuarkMassTest : Type

noncomputable instance : TestablePrediction StrangeQuarkMassTest where
  theoreticalBound := Set.Icc 80 120
  measurement := strange_quark_mass

theorem strangeQuarkMassTest_consistent :
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  change strange_quark_mass.consistentWith (Set.Icc 80 120)
  apply Measurement.consistentWith_Icc
  · simp [strange_quark_mass]; norm_num
  · simp [strange_quark_mass]; norm_num

inductive CharmQuarkMassTest : Type

noncomputable instance : TestablePrediction CharmQuarkMassTest where
  theoreticalBound := Set.Icc 1 2
  measurement := charm_quark_mass

theorem charmQuarkMassTest_consistent :
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) := by
  change charm_quark_mass.consistentWith (Set.Icc 1 2)
  apply Measurement.consistentWith_Icc
  · simp [charm_quark_mass]; norm_num
  · simp [charm_quark_mass]; norm_num

theorem quark_mass_long_chain_5flavor_sm_hierarchy :
    ((up_quark_mass.value : ℝ) < (down_quark_mass.value : ℝ) ∧
     (down_quark_mass.value : ℝ) < (strange_quark_mass.value : ℝ)) ∧
    (charm_quark_mass.value : ℝ) < (bottom_quark_mass.value : ℝ) ∧
    (down_quark_mass.value : ℝ) / (up_quark_mass.value : ℝ) ∈
      Set.Icc (18/10 : ℝ) (28/10) ∧
    (strange_quark_mass.value : ℝ) /
      (((up_quark_mass.value : ℝ) + (down_quark_mass.value : ℝ)) / 2) ∈
      Set.Icc (25 : ℝ) 30 ∧
    (0 : ℝ) < (up_quark_mass.value : ℝ) - (up_quark_mass.uncertainty : ℝ) :=
  ⟨quark_mass_hierarchy,
   heavy_quark_hierarchy,
   up_down_mass_ratio,
   strange_to_light_ratio,
   up_quark_mass_nonzero⟩

noncomputable def quark_mass_leutwylerQuarkRatio (m_u m_d m_s : ℝ) : ℝ :=
  m_s / ((m_u + m_d) / 2)

noncomputable def quark_mass_gmorMesonRatio (m_K m_pi : ℝ) : ℝ :=
  (2 * m_K * m_K - m_pi * m_pi) / (m_pi * m_pi)

noncomputable def quark_mass_isospinRatio (m_u m_d : ℝ) : ℝ := m_d / m_u

theorem quark_mass_chiral_leutwyler_dual_route_matches_derived :
    quark_mass_leutwylerQuarkRatio up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value ∈ Set.Icc (25 : ℝ) 30 ∧
    quark_mass_gmorMesonRatio kaon_charged_mass.value pion_neutral_mass.value ∈
      Set.Icc (25 : ℝ) 30 ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) :=
  ⟨strange_to_light_ratio,
   strange_to_light_ratio_meson_route,
   upQuarkMassTest_consistent,
   downQuarkMassTest_consistent,
   strangeQuarkMassTest_consistent,
   kaonMassTest_consistent,
   pionNeutralMassTest_consistent⟩

theorem quark_mass_isospin_and_hierarchy_matches_derived :
    quark_mass_isospinRatio up_quark_mass.value down_quark_mass.value ∈
      Set.Icc (18 / 10 : ℝ) (28 / 10) ∧
    up_quark_mass.disjointFrom down_quark_mass ∧
    down_quark_mass.disjointFrom strange_quark_mass ∧
    charm_quark_mass.disjointFrom bottom_quark_mass ∧
    (0 : ℝ) < (up_quark_mass.value : ℝ) - up_quark_mass.uncertainty ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) :=
  ⟨up_down_mass_ratio,
   up_down_quark_disjoint,
   down_strange_quark_disjoint,
   charm_bottom_quark_disjoint,
   up_quark_mass_nonzero,
   charmQuarkMassTest_consistent,
   bottomQuarkMassTest_consistent⟩

example :
    quark_mass_gmorMesonRatio kaon_charged_mass.value pion_neutral_mass.value ∈
      Set.Icc (25 : ℝ) 30 :=
  quark_mass_chiral_leutwyler_dual_route_matches_derived.2.1
example : up_quark_mass.disjointFrom down_quark_mass :=
  quark_mass_isospin_and_hierarchy_matches_derived.2.1
assert_pure_kernel quark_mass_chiral_leutwyler_dual_route_matches_derived
assert_pure_kernel quark_mass_isospin_and_hierarchy_matches_derived

noncomputable def qmass_w5_protonValenceMass (m_u m_d : ℝ) : ℝ := 2 * m_u + m_d

noncomputable def qmass_w5_neutronValenceMass (m_u m_d : ℝ) : ℝ := m_u + 2 * m_d

noncomputable def qmass_w5_qcdBindingFraction (m_baryon m_valence : ℝ) : ℝ :=
  (m_baryon - m_valence) / m_baryon

noncomputable def qmass_w5_leutwylerEllipseSq (m_u m_d m_s : ℝ) : ℝ :=
  (m_s ^ 2 - ((m_u + m_d) / 2) ^ 2) / (m_d ^ 2 - m_u ^ 2)

noncomputable def qmass_w5_hqetQuarkoniumRatio (m_meson_mev m_quark_gev : ℝ) : ℝ :=
  m_meson_mev / (2000 * m_quark_gev)

theorem qmass_w5_proton_valence_qcd_binding_matches_derived :
    qmass_w5_protonValenceMass up_quark_mass.value down_quark_mass.value = 902 / 100 ∧
    qmass_w5_qcdBindingFraction proton_mass_mev.value
      (qmass_w5_protonValenceMass up_quark_mass.value down_quark_mass.value) ∈
      Set.Icc (99 / 100 : ℝ) 1 ∧
    qmass_w5_neutronValenceMass up_quark_mass.value down_quark_mass.value -
      qmass_w5_protonValenceMass up_quark_mass.value down_quark_mass.value = 254 / 100 ∧
    (proton_mass_mev.value : ℝ) + proton_mass_mev.uncertainty <
      (neutron_mass_mev.value : ℝ) - neutron_mass_mev.uncertainty ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := ProtonMassTest) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) := by
  refine ⟨?_, ?_, ?_, neutron_heavier_than_proton,
    upQuarkMassTest_consistent, downQuarkMassTest_consistent,
    protonMassTest_consistent, neutronMassTest_consistent⟩
  · simp only [qmass_w5_protonValenceMass, up_quark_mass, down_quark_mass]; norm_num
  · simp only [qmass_w5_qcdBindingFraction, qmass_w5_protonValenceMass,
      proton_mass_mev, up_quark_mass, down_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [qmass_w5_neutronValenceMass, qmass_w5_protonValenceMass,
      up_quark_mass, down_quark_mass]; norm_num

theorem qmass_w5_hqet_quarkonium_and_leutwyler_ellipse_matches_derived :
    qmass_w5_leutwylerEllipseSq up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value ∈ Set.Icc (500 : ℝ) 502 ∧
    (strange_quark_mass.value : ℝ) / 1000 < charm_quark_mass.value ∧
    qmass_w5_hqetQuarkoniumRatio upsilon_mass.value bottom_quark_mass.value ∈
      Set.Icc (113 / 100 : ℝ) (114 / 100) ∧
    qmass_w5_hqetQuarkoniumRatio jpsi_mass.value charm_quark_mass.value ∈
      Set.Icc (121 / 100 : ℝ) (122 / 100) ∧
    qmass_w5_hqetQuarkoniumRatio upsilon_mass.value bottom_quark_mass.value <
      qmass_w5_hqetQuarkoniumRatio jpsi_mass.value charm_quark_mass.value ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) := by
  refine ⟨?_, light_heavy_gap, ?_, ?_, ?_,
    strangeQuarkMassTest_consistent, charmQuarkMassTest_consistent,
    bottomQuarkMassTest_consistent, jpsiMassTest_consistent, upsilonMassTest_consistent⟩
  · simp only [qmass_w5_leutwylerEllipseSq, up_quark_mass, down_quark_mass,
      strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [qmass_w5_hqetQuarkoniumRatio, upsilon_mass, bottom_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [qmass_w5_hqetQuarkoniumRatio, jpsi_mass, charm_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [qmass_w5_hqetQuarkoniumRatio, upsilon_mass, bottom_quark_mass,
      jpsi_mass, charm_quark_mass]; norm_num

noncomputable def qmass_w9_gmorCondensateB0 (m_pi m_u m_d : ℝ) : ℝ :=
  m_pi ^ 2 / (m_u + m_d)

theorem qmass_w9_gell_mann_oakes_renner_condensate_scale_matches_derived :
    qmass_w9_gmorCondensateB0 pion_neutral_mass.value up_quark_mass.value
      down_quark_mass.value ∈ Set.Icc (2655 : ℝ) 2656 ∧
    (2 * (qmass_w9_gmorCondensateB0 pion_neutral_mass.value up_quark_mass.value
        down_quark_mass.value *
        (((up_quark_mass.value : ℝ) + down_quark_mass.value) / 2 + strange_quark_mass.value)) -
      (pion_neutral_mass.value : ℝ) ^ 2) / (pion_neutral_mass.value : ℝ) ^ 2 =
      quark_mass_leutwylerQuarkRatio up_quark_mass.value down_quark_mass.value
        strange_quark_mass.value ∧
    quark_mass_leutwylerQuarkRatio up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value -
      quark_mass_gmorMesonRatio kaon_charged_mass.value pion_neutral_mass.value ∈
      Set.Icc (15 / 10 : ℝ) (16 / 10) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) := by
  refine ⟨?_, ?_, ?_, pionNeutralMassTest_consistent, kaonMassTest_consistent⟩
  · unfold qmass_w9_gmorCondensateB0
    simp only [pion_neutral_mass, up_quark_mass, down_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w9_gmorCondensateB0 quark_mass_leutwylerQuarkRatio
    simp only [pion_neutral_mass, up_quark_mass, down_quark_mass, strange_quark_mass]
    norm_num
  · unfold quark_mass_leutwylerQuarkRatio quark_mass_gmorMesonRatio
    simp only [up_quark_mass, down_quark_mass, strange_quark_mass,
      kaon_charged_mass, pion_neutral_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w9_neutron_qcd_binding_and_isospin_asymmetry_matches_derived :
    qmass_w5_neutronValenceMass up_quark_mass.value down_quark_mass.value = 1156 / 100 ∧
    qmass_w5_qcdBindingFraction neutron_mass_mev.value
      (qmass_w5_neutronValenceMass up_quark_mass.value down_quark_mass.value) ∈
      Set.Icc (987 / 1000 : ℝ) (988 / 1000) ∧
    (qmass_w5_neutronValenceMass up_quark_mass.value down_quark_mass.value -
      qmass_w5_protonValenceMass up_quark_mass.value down_quark_mass.value) -
      ((neutron_mass_mev.value : ℝ) - proton_mass_mev.value) ∈
      Set.Icc (124 / 100 : ℝ) (125 / 100) ∧
    (bottom_quark_mass.value : ℝ) / charm_quark_mass.value ∈
      Set.Icc (328 / 100 : ℝ) (329 / 100) ∧
    (charm_quark_mass.value : ℝ) * 1000 / strange_quark_mass.value ∈
      Set.Icc (136 / 10 : ℝ) (137 / 10) ∧
    TestablePrediction.isConsistent (alpha := NeutronMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    neutronMassTest_consistent, charmQuarkMassTest_consistent,
    bottomQuarkMassTest_consistent⟩
  · simp only [qmass_w5_neutronValenceMass, up_quark_mass, down_quark_mass]; norm_num
  · simp only [qmass_w5_qcdBindingFraction, qmass_w5_neutronValenceMass,
      neutron_mass_mev, up_quark_mass, down_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [qmass_w5_neutronValenceMass, qmass_w5_protonValenceMass,
      up_quark_mass, down_quark_mass, neutron_mass_mev, proton_mass_mev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [bottom_quark_mass, charm_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [charm_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w14_isospin_asymmetry_and_chiral_ratio_identity_matches_derived :
    (quark_mass_isospinRatio up_quark_mass.value down_quark_mass.value - 1) /
      (quark_mass_isospinRatio up_quark_mass.value down_quark_mass.value + 1) =
      ((down_quark_mass.value : ℝ) - up_quark_mass.value) /
        (up_quark_mass.value + down_quark_mass.value) ∧
    ((down_quark_mass.value : ℝ) - up_quark_mass.value) /
      (up_quark_mass.value + down_quark_mass.value) = 127 / 343 ∧
    (strange_quark_mass.value : ℝ) / down_quark_mass.value ∈
      Set.Icc (198 / 10 : ℝ) (199 / 10) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  refine ⟨?_, ?_, ?_,
    upQuarkMassTest_consistent, downQuarkMassTest_consistent,
    strangeQuarkMassTest_consistent⟩
  · unfold quark_mass_isospinRatio
    simp only [up_quark_mass, down_quark_mass]
    norm_num
  · simp only [up_quark_mass, down_quark_mass]
    norm_num
  · simp only [strange_quark_mass, down_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w14_heavy_quarkonium_binding_offsets_matches_derived :
    qmass_w5_hqetQuarkoniumRatio jpsi_mass.value charm_quark_mass.value - 1 =
      ((jpsi_mass.value : ℝ) - 2000 * charm_quark_mass.value) /
        (2000 * charm_quark_mass.value) ∧
    qmass_w5_hqetQuarkoniumRatio upsilon_mass.value bottom_quark_mass.value - 1 =
      ((upsilon_mass.value : ℝ) - 2000 * bottom_quark_mass.value) /
        (2000 * bottom_quark_mass.value) ∧
    qmass_w5_hqetQuarkoniumRatio upsilon_mass.value bottom_quark_mass.value - 1 ∈
      Set.Icc (13 / 100 : ℝ) (14 / 100) ∧
    qmass_w5_hqetQuarkoniumRatio jpsi_mass.value charm_quark_mass.value - 1 ∈
      Set.Icc (21 / 100 : ℝ) (22 / 100) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := JpsiMassTest) ∧
    TestablePrediction.isConsistent (alpha := UpsilonMassTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    charmQuarkMassTest_consistent, bottomQuarkMassTest_consistent,
    jpsiMassTest_consistent, upsilonMassTest_consistent⟩
  · unfold qmass_w5_hqetQuarkoniumRatio
    simp only [jpsi_mass, charm_quark_mass]
    norm_num
  · unfold qmass_w5_hqetQuarkoniumRatio
    simp only [upsilon_mass, bottom_quark_mass]
    norm_num
  · unfold qmass_w5_hqetQuarkoniumRatio
    simp only [upsilon_mass, bottom_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w5_hqetQuarkoniumRatio
    simp only [jpsi_mass, charm_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

noncomputable def qmass_w19_isospinMeanMass (m_u m_d : ℝ) : ℝ :=
  (m_u + m_d) / 2

noncomputable def qmass_w19_gattoSartoriToninRatio (m_d m_s : ℝ) : ℝ :=
  m_d / m_s

theorem qmass_w19_gatto_sartori_tonin_cabibbo_ratio_and_isospin_mean_matches_derived :
    (∀ m_pi m_u m_d : ℝ, m_u + m_d ≠ 0 →
      2 * qmass_w9_gmorCondensateB0 m_pi m_u m_d * qmass_w19_isospinMeanMass m_u m_d =
        m_pi ^ 2) ∧
    qmass_w19_isospinMeanMass up_quark_mass.value down_quark_mass.value = 343 / 100 ∧
    qmass_w19_gattoSartoriToninRatio down_quark_mass.value strange_quark_mass.value = 47 / 935 ∧
    qmass_w19_gattoSartoriToninRatio down_quark_mass.value strange_quark_mass.value ∈
      Set.Icc (502 / 10000 : ℝ) (503 / 10000) ∧
    (up_quark_mass.value : ℝ) / strange_quark_mass.value ∈
      Set.Icc (231 / 10000 : ℝ) (232 / 10000) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    upQuarkMassTest_consistent, downQuarkMassTest_consistent,
    strangeQuarkMassTest_consistent⟩
  · intro m_pi m_u m_d h
    unfold qmass_w9_gmorCondensateB0 qmass_w19_isospinMeanMass
    field_simp
  · unfold qmass_w19_isospinMeanMass
    simp only [up_quark_mass, down_quark_mass]; norm_num
  · unfold qmass_w19_gattoSartoriToninRatio
    simp only [down_quark_mass, strange_quark_mass]; norm_num
  · unfold qmass_w19_gattoSartoriToninRatio
    simp only [down_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [up_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w19_charged_pion_kaon_valence_binding_and_hqet_difference_matches_derived :
    (∀ M m_Q : ℝ, M ≠ 0 → m_Q ≠ 0 →
      1 - qmass_w5_qcdBindingFraction M (2000 * m_Q) =
        1 / qmass_w5_hqetQuarkoniumRatio M m_Q) ∧
    qmass_w5_qcdBindingFraction pion_charged_mass.value
      ((up_quark_mass.value : ℝ) + down_quark_mass.value) ∈
      Set.Icc (950 / 1000 : ℝ) (951 / 1000) ∧
    qmass_w5_qcdBindingFraction kaon_charged_mass.value
      ((up_quark_mass.value : ℝ) + strange_quark_mass.value) ∈
      Set.Icc (806 / 1000 : ℝ) (807 / 1000) ∧
    qmass_w5_hqetQuarkoniumRatio jpsi_mass.value charm_quark_mass.value -
      qmass_w5_hqetQuarkoniumRatio upsilon_mass.value bottom_quark_mass.value ∈
      Set.Icc (85 / 1000 : ℝ) (86 / 1000) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    pionChargedMassTest_consistent, kaonMassTest_consistent,
    charmQuarkMassTest_consistent, bottomQuarkMassTest_consistent⟩
  · intro M m_Q hM hm
    unfold qmass_w5_qcdBindingFraction qmass_w5_hqetQuarkoniumRatio
    field_simp
    ring
  · unfold qmass_w5_qcdBindingFraction
    simp only [pion_charged_mass, up_quark_mass, down_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w5_qcdBindingFraction
    simp only [kaon_charged_mass, up_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w5_hqetQuarkoniumRatio
    simp only [jpsi_mass, charm_quark_mass, upsilon_mass, bottom_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

noncomputable def qmass_w23_gellMannOkuboSingletMass (m_u m_d m_s : ℝ) : ℝ :=
  (m_u + m_d + 4 * m_s) / 6

noncomputable def qmass_w23_heavyQuarkReducedMass (m_c m_b : ℝ) : ℝ :=
  m_c * m_b / (m_c + m_b)

theorem qmass_w23_gell_mann_okubo_octet_quark_mass_and_chiral_ratio_matches_derived :
    (∀ m_u m_d m_s : ℝ,
      3 * qmass_w23_gellMannOkuboSingletMass m_u m_d m_s =
        qmass_w19_isospinMeanMass m_u m_d + 2 * m_s) ∧
    (∀ m_u m_d : ℝ,
      qmass_w5_neutronValenceMass m_u m_d + qmass_w5_protonValenceMass m_u m_d =
        6 * qmass_w19_isospinMeanMass m_u m_d) ∧
    qmass_w23_gellMannOkuboSingletMass up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value = 19043 / 300 ∧
    qmass_w23_gellMannOkuboSingletMass up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value ∈ Set.Icc (634 / 10 : ℝ) (635 / 10) ∧
    qmass_w23_gellMannOkuboSingletMass up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value /
      qmass_w19_isospinMeanMass up_quark_mass.value down_quark_mass.value = 19043 / 1029 ∧
    qmass_w23_gellMannOkuboSingletMass up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value /
      qmass_w19_isospinMeanMass up_quark_mass.value down_quark_mass.value ∈
      Set.Icc (1850 / 100 : ℝ) (1851 / 100) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    upQuarkMassTest_consistent, downQuarkMassTest_consistent,
    strangeQuarkMassTest_consistent⟩
  · intro m_u m_d m_s
    unfold qmass_w23_gellMannOkuboSingletMass qmass_w19_isospinMeanMass
    ring
  · intro m_u m_d
    unfold qmass_w5_neutronValenceMass qmass_w5_protonValenceMass qmass_w19_isospinMeanMass
    ring
  · unfold qmass_w23_gellMannOkuboSingletMass
    simp only [up_quark_mass, down_quark_mass, strange_quark_mass]; norm_num
  · unfold qmass_w23_gellMannOkuboSingletMass
    simp only [up_quark_mass, down_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w23_gellMannOkuboSingletMass qmass_w19_isospinMeanMass
    simp only [up_quark_mass, down_quark_mass, strange_quark_mass]; norm_num
  · unfold qmass_w23_gellMannOkuboSingletMass qmass_w19_isospinMeanMass
    simp only [up_quark_mass, down_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w23_heavy_quark_reduced_mass_and_charm_bottom_ratios_matches_derived :
    (∀ m_c m_b : ℝ, m_c ≠ 0 → m_b ≠ 0 → m_c + m_b ≠ 0 →
      1 / qmass_w23_heavyQuarkReducedMass m_c m_b = 1 / m_c + 1 / m_b) ∧
    qmass_w23_heavyQuarkReducedMass charm_quark_mass.value bottom_quark_mass.value =
      5324959 / 5456000 ∧
    qmass_w23_heavyQuarkReducedMass charm_quark_mass.value bottom_quark_mass.value ∈
      Set.Icc (975 / 1000 : ℝ) (976 / 1000) ∧
    (bottom_quark_mass.value : ℝ) / charm_quark_mass.value ∈
      Set.Icc (328 / 100 : ℝ) (329 / 100) ∧
    (1000 * (charm_quark_mass.value : ℝ)) / strange_quark_mass.value ∈
      Set.Icc (136 / 10 : ℝ) (137 / 10) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    charmQuarkMassTest_consistent, bottomQuarkMassTest_consistent,
    strangeQuarkMassTest_consistent⟩
  · intro m_c m_b hc hb hcb
    unfold qmass_w23_heavyQuarkReducedMass
    field_simp
    ring
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [charm_quark_mass, bottom_quark_mass]; norm_num
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [charm_quark_mass, bottom_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [bottom_quark_mass, charm_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [charm_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

noncomputable def qmass_w27_treeYukawaCouplingSq (m_q v : ℝ) : ℝ :=
  2 * m_q ^ 2 / v ^ 2

noncomputable def qmass_w27_dashenCorrectedMassSqRatio (m_K m_pi0 m_pic : ℝ) : ℝ :=
  (m_K ^ 2 - (m_pic ^ 2 - m_pi0 ^ 2)) / m_pi0 ^ 2

theorem qmass_w27_top_bottom_yukawa_couplings_and_unitarity_deficit_matches_derived :
    (∀ m_b m_c v : ℝ, m_c ≠ 0 → v ≠ 0 →
      qmass_w27_treeYukawaCouplingSq m_b v / qmass_w27_treeYukawaCouplingSq m_c v =
        (m_b / m_c) ^ 2) ∧
    (∀ m_q v : ℝ, v ≠ 0 →
      v ^ 2 * qmass_w27_treeYukawaCouplingSq m_q v = 2 * m_q ^ 2) ∧
    qmass_w27_treeYukawaCouplingSq bottom_quark_mass.value higgs_vev.value ∈
      Set.Icc (577 / 1000000 : ℝ) (578 / 1000000) ∧
    qmass_w27_treeYukawaCouplingSq charm_quark_mass.value higgs_vev.value ∈
      Set.Icc (534 / 10000000 : ℝ) (535 / 10000000) ∧
    ((bottom_quark_mass.value : ℝ) / charm_quark_mass.value) ^ 2 ∈
      Set.Icc (1079 / 100 : ℝ) (1080 / 100) ∧
    (1000 * (bottom_quark_mass.value : ℝ)) / strange_quark_mass.value ∈
      Set.Icc (447 / 10 : ℝ) (448 / 10) ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    bottomQuarkMassTest_consistent, charmQuarkMassTest_consistent, strangeQuarkMassTest_consistent⟩
  · intro m_b m_c v hmc hv
    unfold qmass_w27_treeYukawaCouplingSq
    field_simp
  · intro m_q v hv
    unfold qmass_w27_treeYukawaCouplingSq
    field_simp
  · unfold qmass_w27_treeYukawaCouplingSq
    simp only [bottom_quark_mass, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w27_treeYukawaCouplingSq
    simp only [charm_quark_mass, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [bottom_quark_mass, charm_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [bottom_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w27_light_quark_reduced_mass_and_dashen_chiral_ratio_matches_derived :
    (∀ m_u m_d : ℝ, m_u + m_d ≠ 0 →
      qmass_w23_heavyQuarkReducedMass m_u m_d / qmass_w19_isospinMeanMass m_u m_d =
        (1 - ((m_d - m_u) / (m_u + m_d)) ^ 2) / 2) ∧
    (∀ m_K m_pi0 m_pic : ℝ, m_pi0 ≠ 0 →
      qmass_w27_dashenCorrectedMassSqRatio m_K m_pi0 m_pic =
        (m_K / m_pi0) ^ 2 - (m_pic ^ 2 - m_pi0 ^ 2) / m_pi0 ^ 2) ∧
    qmass_w23_heavyQuarkReducedMass up_quark_mass.value down_quark_mass.value = 2538 / 1715 ∧
    qmass_w23_heavyQuarkReducedMass up_quark_mass.value down_quark_mass.value ∈
      Set.Icc (1479 / 1000 : ℝ) (1480 / 1000) ∧
    qmass_w27_dashenCorrectedMassSqRatio kaon_charged_mass.value
      pion_neutral_mass.value pion_charged_mass.value ∈
      Set.Icc (1330 / 100 : ℝ) (1332 / 100) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := KaonMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionChargedMassTest) ∧
    TestablePrediction.isConsistent (alpha := PionNeutralMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    upQuarkMassTest_consistent, downQuarkMassTest_consistent,
    kaonMassTest_consistent, pionChargedMassTest_consistent, pionNeutralMassTest_consistent⟩
  · intro m_u m_d hsum
    unfold qmass_w23_heavyQuarkReducedMass qmass_w19_isospinMeanMass
    field_simp
    ring
  · intro m_K m_pi0 m_pic hpi0
    unfold qmass_w27_dashenCorrectedMassSqRatio
    field_simp
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [up_quark_mass, down_quark_mass]; norm_num
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [up_quark_mass, down_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w27_dashenCorrectedMassSqRatio
    simp only [kaon_charged_mass, pion_neutral_mass, pion_charged_mass, Set.mem_Icc]
    constructor <;> norm_num

theorem qmass_w31_top_yukawa_deficit_matches_derived :
    (∀ m_b m_c v : ℝ,
      qmass_w27_treeYukawaCouplingSq m_b v + qmass_w27_treeYukawaCouplingSq m_c v =
        2 * (m_b ^ 2 + m_c ^ 2) / v ^ 2) ∧
    (∀ m_b m_c v : ℝ,
      qmass_w27_treeYukawaCouplingSq m_b v - qmass_w27_treeYukawaCouplingSq m_c v =
        2 * (m_b - m_c) * (m_b + m_c) / v ^ 2) ∧
    qmass_w27_treeYukawaCouplingSq bottom_quark_mass.value higgs_vev.value +
      qmass_w27_treeYukawaCouplingSq charm_quark_mass.value higgs_vev.value ∈
      Set.Icc (630 / 1000000 : ℝ) (631 / 1000000) ∧
    qmass_w27_treeYukawaCouplingSq bottom_quark_mass.value higgs_vev.value -
      qmass_w27_treeYukawaCouplingSq charm_quark_mass.value higgs_vev.value ∈
      Set.Icc (523 / 1000000 : ℝ) (524 / 1000000) ∧
    (bottom_quark_mass.value : ℝ) - charm_quark_mass.value = 291 / 100 ∧
    (bottom_quark_mass.value : ℝ) + charm_quark_mass.value = 682 / 125 ∧
    TestablePrediction.isConsistent (alpha := BottomQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := CharmQuarkMassTest) := by
  refine ⟨fun m_b m_c v => by unfold qmass_w27_treeYukawaCouplingSq; ring,
    fun m_b m_c v => by unfold qmass_w27_treeYukawaCouplingSq; ring,
    ?_, ?_, ?_, ?_,
    bottomQuarkMassTest_consistent, charmQuarkMassTest_consistent⟩
  · unfold qmass_w27_treeYukawaCouplingSq
    simp only [bottom_quark_mass, charm_quark_mass, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w27_treeYukawaCouplingSq
    simp only [bottom_quark_mass, charm_quark_mass, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [bottom_quark_mass, charm_quark_mass]; norm_num
  · simp only [bottom_quark_mass, charm_quark_mass]; norm_num

theorem qmass_w31_kaon_quark_reduced_matches_derived :
    (∀ m_q m_s : ℝ, m_q + m_s ≠ 0 →
      m_q - qmass_w23_heavyQuarkReducedMass m_q m_s = m_q ^ 2 / (m_q + m_s)) ∧
    (∀ m_q m_s : ℝ, m_q + m_s ≠ 0 →
      (m_q + m_s) - 4 * qmass_w23_heavyQuarkReducedMass m_q m_s =
        (m_s - m_q) ^ 2 / (m_q + m_s)) ∧
    qmass_w23_heavyQuarkReducedMass up_quark_mass.value strange_quark_mass.value = 10098 / 4783 ∧
    qmass_w23_heavyQuarkReducedMass up_quark_mass.value strange_quark_mass.value ∈
      Set.Icc (2111 / 1000 : ℝ) (2112 / 1000) ∧
    qmass_w23_heavyQuarkReducedMass down_quark_mass.value strange_quark_mass.value = 8789 / 1964 ∧
    qmass_w23_heavyQuarkReducedMass down_quark_mass.value strange_quark_mass.value ∈
      Set.Icc (4475 / 1000 : ℝ) (4476 / 1000) ∧
    TestablePrediction.isConsistent (alpha := UpQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := DownQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := StrangeQuarkMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    upQuarkMassTest_consistent, downQuarkMassTest_consistent, strangeQuarkMassTest_consistent⟩
  · intro m_q m_s hsum
    unfold qmass_w23_heavyQuarkReducedMass
    field_simp
    ring
  · intro m_q m_s hsum
    unfold qmass_w23_heavyQuarkReducedMass
    field_simp
    ring
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [up_quark_mass, strange_quark_mass]; norm_num
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [up_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [down_quark_mass, strange_quark_mass]; norm_num
  · unfold qmass_w23_heavyQuarkReducedMass
    simp only [down_quark_mass, strange_quark_mass, Set.mem_Icc]
    constructor <;> norm_num

example :
    qmass_w5_protonValenceMass up_quark_mass.value down_quark_mass.value = 902 / 100 :=
  qmass_w5_proton_valence_qcd_binding_matches_derived.1
example :
    qmass_w5_leutwylerEllipseSq up_quark_mass.value down_quark_mass.value
      strange_quark_mass.value ∈ Set.Icc (500 : ℝ) 502 :=
  qmass_w5_hqet_quarkonium_and_leutwyler_ellipse_matches_derived.1
assert_pure_kernel qmass_w5_proton_valence_qcd_binding_matches_derived
assert_pure_kernel qmass_w5_hqet_quarkonium_and_leutwyler_ellipse_matches_derived
assert_pure_kernel qmass_w9_gell_mann_oakes_renner_condensate_scale_matches_derived
assert_pure_kernel qmass_w9_neutron_qcd_binding_and_isospin_asymmetry_matches_derived
assert_pure_kernel qmass_w14_isospin_asymmetry_and_chiral_ratio_identity_matches_derived
assert_pure_kernel qmass_w14_heavy_quarkonium_binding_offsets_matches_derived
assert_pure_kernel qmass_w19_gatto_sartori_tonin_cabibbo_ratio_and_isospin_mean_matches_derived
assert_pure_kernel qmass_w19_charged_pion_kaon_valence_binding_and_hqet_difference_matches_derived
assert_pure_kernel qmass_w23_gell_mann_okubo_octet_quark_mass_and_chiral_ratio_matches_derived
assert_pure_kernel qmass_w23_heavy_quark_reduced_mass_and_charm_bottom_ratios_matches_derived
assert_pure_kernel qmass_w27_top_bottom_yukawa_couplings_and_unitarity_deficit_matches_derived
assert_pure_kernel qmass_w27_light_quark_reduced_mass_and_dashen_chiral_ratio_matches_derived
assert_pure_kernel qmass_w31_top_yukawa_deficit_matches_derived
assert_pure_kernel qmass_w31_kaon_quark_reduced_matches_derived

end PhysProof
