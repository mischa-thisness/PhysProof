import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Higgs Boson Mass Validation — PDG 2022 world-average Higgs boson mass (ATLAS and CMS inputs) from CERN LHC. -/

set_option linter.style.longLine false
namespace PhysProof

def higgs_mass_combined : Measurement where
  experimentName := "Higgs boson mass (PDG 2022 world average)"
  source := "PDG 2022, Workman et al., Prog. Theor. Exp. Phys. 2022, 083C01 (world average)"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 12525 / 100
  uncertainty := 17 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def higgs_mass_pdg2024 : Measurement where
  experimentName := "Higgs boson mass (PDG 2024 world average)"
  source := "PDG 2024, S. Navas et al., Phys. Rev. D 110, 030001 (2024)"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 12520 / 100
  uncertainty := 11 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem higgs_pdg2022_pdg2024_epoch_consistent :
    ¬ higgs_mass_combined.disjointFrom higgs_mass_pdg2024 ∧
    higgs_mass_pdg2024.consistentWith (Set.Icc 125 126) := by
  refine ⟨?_, Measurement.consistentWith_Icc _ _ _
    (by simp [higgs_mass_pdg2024]; norm_num)
    (by simp [higgs_mass_pdg2024]; norm_num)⟩
  intro hd
  exact Measurement.no_common_value_of_disjoint _ _ hd
    ⟨12520 / 100,
     by simp [Measurement.interval, higgs_mass_combined]; constructor <;> norm_num,
     by simp [Measurement.interval, higgs_mass_pdg2024]; norm_num⟩

def higgs_vev : Measurement where
  experimentName := "Higgs vacuum expectation value"
  source := "PDG 2022, derived from G_F"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 24622 / 100
  uncertainty := 1 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem higgs_mass_positive :
    (0 : ℝ) < (higgs_mass_combined.value : ℝ) - higgs_mass_combined.uncertainty := by
  simp [higgs_mass_combined]; norm_num

theorem higgs_mass_lt_vev :
    (higgs_mass_combined.value : ℝ) < higgs_vev.value := by
  simp [higgs_mass_combined, higgs_vev]; norm_num

inductive HiggsMassTest : Type

noncomputable instance : TestablePrediction HiggsMassTest where
  theoreticalBound := Set.Icc 100 200
  measurement := higgs_mass_combined

theorem higgsMassTest_consistent :
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  change higgs_mass_combined.consistentWith (Set.Icc 100 200)
  apply Measurement.consistentWith_Icc
  · simp [higgs_mass_combined]; norm_num
  · simp [higgs_mass_combined]; norm_num

theorem higgs_to_vev_ratio :
    (higgs_mass_combined.value : ℝ) / higgs_vev.value ∈ Set.Icc (505/1000 : ℝ) (515/1000) := by
  simp [higgs_mass_combined, higgs_vev]
  constructor <;> norm_num

theorem higgs_quartic_lambda_derived :
    (higgs_mass_combined.value : ℝ)^2 / (2 * (higgs_vev.value : ℝ)^2) ∈
      Set.Icc (129/1000 : ℝ) (130/1000) := by
  simp [higgs_mass_combined, higgs_vev]
  constructor <;> norm_num

theorem higgs_well_above_w_scale :
    (80 : ℝ) + 1 < (higgs_mass_combined.value : ℝ) - higgs_mass_combined.uncertainty := by
  simp [higgs_mass_combined]; norm_num

theorem technicolor_falsified (T : Prop)
    (hT : T → higgs_mass_combined.consistentWith (Set.Icc 500 1000)) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [higgs_mass_combined] at this; linarith

theorem fourth_generation_falsified (T : Prop)
    (hT : T → higgs_mass_combined.consistentWith (Set.Icc 600 1000)) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [higgs_mass_combined] at this; linarith

inductive HiggsVEVTest : Type

noncomputable instance : TestablePrediction HiggsVEVTest where
  theoreticalBound := Set.Icc 200 300
  measurement := higgs_vev

theorem higgsVEVTest_consistent :
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  change higgs_vev.consistentWith (Set.Icc 200 300)
  apply Measurement.consistentWith_Icc
  · simp [higgs_vev]; norm_num
  · simp [higgs_vev]; norm_num

theorem higgs_long_chain_electroweak_hierarchy_via_quartic :
    (higgs_mass_combined.value : ℝ) / (higgs_vev.value : ℝ) ∈
      Set.Icc (505 / 1000 : ℝ) (515 / 1000) ∧
    (80 : ℝ) + 1 < (higgs_mass_combined.value : ℝ) -
      (higgs_mass_combined.uncertainty : ℝ) :=
  ⟨higgs_to_vev_ratio, higgs_well_above_w_scale⟩

noncomputable def fermiConstant_GeVm2 : ℝ := 11663785 / 1000000000000

theorem fermiConstant_pos : 0 < fermiConstant_GeVm2 := by
  unfold fermiConstant_GeVm2; norm_num

noncomputable def higgsVev_derived : ℝ :=
  Real.sqrt (1 / (Real.sqrt 2 * fermiConstant_GeVm2))

theorem higgsVev_derived_mem_band : higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 := by
  unfold higgsVev_derived
  have hgF : (0 : ℝ) < fermiConstant_GeVm2 := fermiConstant_pos
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hprod : (0 : ℝ) < Real.sqrt 2 * fermiConstant_GeVm2 := mul_pos h2pos hgF
  have h2lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2hi : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  refine ⟨?_, ?_⟩
  ·
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hprod]
    unfold fermiConstant_GeVm2
    nlinarith [h2hi, hgF, mul_pos h2pos hgF]
  ·
    rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ hprod]
    unfold fermiConstant_GeVm2
    nlinarith [h2lo, hgF, mul_pos h2pos hgF]

theorem higgs_vev_matches_derived :
    (higgs_vev.value : ℝ) ∈ Set.Icc (246 : ℝ) 247 ∧
      higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 := by
  refine ⟨?_, higgsVev_derived_mem_band⟩
  simp only [higgs_vev]; norm_num

theorem higgs_val_quartic_coupling_matches_derived :
    (higgs_mass_combined.value : ℝ)^2 / (2 * (higgs_vev.value : ℝ)^2) ∈
      Set.Icc (129/1000 : ℝ) (130/1000) ∧
    (higgs_mass_combined.value : ℝ) / higgs_vev.value ∈
      Set.Icc (505/1000 : ℝ) (515/1000) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) :=
  ⟨higgs_quartic_lambda_derived,
   higgs_to_vev_ratio,
   higgsMassTest_consistent,
   higgsVEVTest_consistent⟩

assert_no_sorry higgs_val_quartic_coupling_matches_derived

theorem higgs_val_fermi_quartic_matches_derived :
    (higgs_mass_combined.value : ℝ)^2 * (Real.sqrt 2 * fermiConstant_GeVm2) / 2 ∈
      Set.Icc (129/1000 : ℝ) (130/1000) ∧
    (higgs_mass_combined.value : ℝ)^2 / (2 * (higgs_vev.value : ℝ)^2) ∈
      Set.Icc (129/1000 : ℝ) (130/1000) ∧
    higgsVev_derived ∈ Set.Icc (246 : ℝ) 247 := by
  refine ⟨?_, higgs_quartic_lambda_derived, higgsVev_derived_mem_band⟩
  have h2lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2hi : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  simp only [higgs_mass_combined, fermiConstant_GeVm2, Set.mem_Icc]
  push_cast
  constructor <;> linarith

assert_no_sorry higgs_val_fermi_quartic_matches_derived

example :
    (higgs_mass_combined.value : ℝ)^2 * (Real.sqrt 2 * fermiConstant_GeVm2) / 2 ∈
      Set.Icc (129/1000 : ℝ) (130/1000) :=
  higgs_val_fermi_quartic_matches_derived.1

theorem higgs_w7_vev_interval_and_fermi_square_matches_derived :
    higgsVev_derived ^ 2 = 1 / (Real.sqrt 2 * fermiConstant_GeVm2) ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc (246 : ℝ) 247 ∧
      higgsVev_derived ∈ Set.Icc (246 : ℝ) 247) ∧
    (higgs_mass_combined.value : ℝ) ^ 2 * (Real.sqrt 2 * fermiConstant_GeVm2) / 2 ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_, higgs_vev_matches_derived,
          higgs_val_fermi_quartic_matches_derived.1, higgsVEVTest_consistent⟩
  unfold higgsVev_derived
  have hgF : (0 : ℝ) < fermiConstant_GeVm2 := fermiConstant_pos
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  exact Real.sq_sqrt (le_of_lt (div_pos one_pos (mul_pos h2pos hgF)))

assert_no_sorry higgs_w7_vev_interval_and_fermi_square_matches_derived
assert_pure_kernel higgs_w7_vev_interval_and_fermi_square_matches_derived

theorem higgs_w7_electroweak_hierarchy_and_falsifiers_matches_derived :
    (higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2) ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    ((higgs_mass_combined.value : ℝ) / (higgs_vev.value : ℝ) ∈
      Set.Icc (505 / 1000 : ℝ) (515 / 1000) ∧
     (80 : ℝ) + 1 < (higgs_mass_combined.value : ℝ) -
      (higgs_mass_combined.uncertainty : ℝ)) ∧
    ((0 : ℝ) < (higgs_mass_combined.value : ℝ) - higgs_mass_combined.uncertainty ∧
     (higgs_mass_combined.value : ℝ) < higgs_vev.value) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    ¬ higgs_mass_combined.consistentWith (Set.Icc 500 1000) ∧
    ¬ higgs_mass_combined.consistentWith (Set.Icc 600 1000) :=
  ⟨higgs_quartic_lambda_derived,
   higgs_long_chain_electroweak_hierarchy_via_quartic,
   ⟨higgs_mass_positive, higgs_mass_lt_vev⟩,
   higgsMassTest_consistent,
   technicolor_falsified _ id,
   fourth_generation_falsified _ id⟩

assert_no_sorry higgs_w7_electroweak_hierarchy_and_falsifiers_matches_derived
assert_pure_kernel higgs_w7_electroweak_hierarchy_and_falsifiers_matches_derived

example :
    higgsVev_derived ^ 2 = 1 / (Real.sqrt 2 * fermiConstant_GeVm2) :=
  higgs_w7_vev_interval_and_fermi_square_matches_derived.1

theorem higgs_s990_tachyon_mass_squared_and_potential_depth_matches_derived :
    ((higgs_mass_combined.value : ℝ) ^ 2 / 2) ∈
      Set.Icc (78437 / 10 : ℝ) (78438 / 10) ∧
    (∀ m_H v : ℝ, m_H ≠ 0 → v ≠ 0 →
      (m_H ^ 2 / 2) / (m_H ^ 2 / (2 * v ^ 2)) = v ^ 2) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_, ?_, higgsMassTest_consistent, higgsVEVTest_consistent⟩
  · simp only [Set.mem_Icc, higgs_mass_combined]
    norm_num
  · intro m_H v hm hv
    field_simp

assert_no_sorry higgs_s990_tachyon_mass_squared_and_potential_depth_matches_derived
assert_pure_kernel higgs_s990_tachyon_mass_squared_and_potential_depth_matches_derived

theorem higgs_s990_quartic_1sigma_envelope_and_vev_margin_matches_derived :
    (((higgs_mass_combined.value : ℝ) - higgs_mass_combined.uncertainty) ^ 2 /
      (2 * ((higgs_vev.value : ℝ) + higgs_vev.uncertainty) ^ 2)) ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    (((higgs_mass_combined.value : ℝ) + higgs_mass_combined.uncertainty) ^ 2 /
      (2 * ((higgs_vev.value : ℝ) - higgs_vev.uncertainty) ^ 2)) ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc 246 247 ∧
     higgsVev_derived ∈ Set.Icc 246 247) := by
  refine ⟨?_, ?_, higgs_vev_matches_derived⟩
  · simp only [Set.mem_Icc, higgs_mass_combined, higgs_vev]
    norm_num
  · simp only [Set.mem_Icc, higgs_mass_combined, higgs_vev]
    norm_num

assert_no_sorry higgs_s990_quartic_1sigma_envelope_and_vev_margin_matches_derived
assert_pure_kernel higgs_s990_quartic_1sigma_envelope_and_vev_margin_matches_derived

theorem higgs_s994_vacuum_energy_density_and_vev_disjointness_matches_derived :
    (∀ m_H v : ℝ, v ≠ 0 →
      m_H ^ 2 * v ^ 2 / 8 = (1 / 4) * (m_H ^ 2 / (2 * v ^ 2)) * v ^ 4) ∧
    ((higgs_mass_combined.value : ℝ) ^ 2 * (higgs_vev.value : ℝ) ^ 2 / 8) ∈
      Set.Icc (118880914 : ℝ) 118880915 ∧
    higgs_mass_combined.disjointFrom higgs_vev ∧
    (higgs_vev.value - higgs_vev.uncertainty) -
      (higgs_mass_combined.value + higgs_mass_combined.uncertainty) = 12079 / 100 ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_, ?_,
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [higgs_mass_combined, higgs_vev]; norm_num),
          by norm_num [higgs_mass_combined, higgs_vev],
          higgsMassTest_consistent,
          higgsVEVTest_consistent⟩
  · intro m_H v hv
    field_simp [hv]
    ring
  · simp only [Set.mem_Icc, higgs_mass_combined, higgs_vev]
    norm_num

assert_no_sorry higgs_s994_vacuum_energy_density_and_vev_disjointness_matches_derived
assert_pure_kernel higgs_s994_vacuum_energy_density_and_vev_disjointness_matches_derived

theorem higgs_s994_trilinear_self_coupling_and_fermi_ratio_matches_derived :
    (∀ m_H v : ℝ, v ≠ 0 →
      m_H ^ 2 / (2 * v) = (m_H ^ 2 / (2 * v ^ 2)) * v) ∧
    ((higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ))) ∈
      Set.Icc (31856 / 1000 : ℝ) (31857 / 1000) ∧
    (higgs_vev.value : ℝ) ^ 2 / higgsVev_derived ^ 2 =
      (higgs_vev.value : ℝ) ^ 2 * (Real.sqrt 2 * fermiConstant_GeVm2) ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc 246 247 ∧
      higgsVev_derived ∈ Set.Icc 246 247) := by
  refine ⟨?_, ?_, ?_, higgs_vev_matches_derived⟩
  · intro m_H v hv
    field_simp [hv]
  · simp only [Set.mem_Icc, higgs_mass_combined, higgs_vev]
    norm_num
  · rw [higgs_w7_vev_interval_and_fermi_square_matches_derived.1]
    simp [div_eq_mul_inv, mul_assoc]

assert_no_sorry higgs_s994_trilinear_self_coupling_and_fermi_ratio_matches_derived
assert_pure_kernel higgs_s994_trilinear_self_coupling_and_fermi_ratio_matches_derived

theorem higgs_s998_quartic_to_trilinear_ratio_and_mass_vev_product_matches_derived :
    (∀ m_H v : ℝ, m_H ≠ 0 → v ≠ 0 →
      (m_H ^ 2 / (2 * v)) / (m_H ^ 2 / (2 * v ^ 2)) = v) ∧
    higgs_mass_combined.value * higgs_vev.value = 6167811 / 200 ∧
    2 * higgs_mass_combined.value - higgs_vev.value = 107 / 25 ∧
    higgs_mass_combined.uncertainty / higgs_vev.uncertainty = 17 ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_,
          by norm_num [higgs_mass_combined, higgs_vev],
          by norm_num [higgs_mass_combined, higgs_vev],
          by norm_num [higgs_mass_combined, higgs_vev],
          higgsMassTest_consistent,
          higgsVEVTest_consistent⟩
  intro m_H v hm hv
  field_simp [hm, hv]

assert_no_sorry higgs_s998_quartic_to_trilinear_ratio_and_mass_vev_product_matches_derived
assert_pure_kernel higgs_s998_quartic_to_trilinear_ratio_and_mass_vev_product_matches_derived

theorem higgs_s998_tachyonic_mu_squared_to_vev_squared_and_window_slacks_matches_derived :
    (∀ m_H v : ℝ, (m_H ^ 2 / 2) / v ^ 2 = m_H ^ 2 / (2 * v ^ 2)) ∧
    (higgs_mass_combined.value - higgs_mass_combined.uncertainty) - 125 = 2 / 25 ∧
    126 - (higgs_mass_combined.value + higgs_mass_combined.uncertainty) = 29 / 50 ∧
    (higgs_vev.value - higgs_vev.uncertainty) - 246 = 21 / 100 ∧
    247 - (higgs_vev.value + higgs_vev.uncertainty) = 77 / 100 ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc 246 247 ∧
      higgsVev_derived ∈ Set.Icc 246 247) := by
  refine ⟨fun m_H v => by ring,
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_vev],
          by norm_num [higgs_vev],
          higgs_vev_matches_derived⟩

assert_no_sorry higgs_s998_tachyonic_mu_squared_to_vev_squared_and_window_slacks_matches_derived
assert_pure_kernel higgs_s998_tachyonic_mu_squared_to_vev_squared_and_window_slacks_matches_derived

theorem higgs_s1002_vacuum_energy_density_scaling_and_mass_vev_difference_matches_derived :
    (∀ m_H v : ℝ, v ≠ 0 →
      (1 / 4 : ℝ) * (m_H ^ 2 / (2 * v ^ 2)) * v ^ 4 = m_H ^ 2 * v ^ 2 / 8) ∧
    (∀ m_H v : ℝ, m_H ≠ 0 →
      (m_H ^ 2 * v ^ 2 / 8) / (m_H ^ 2 / 2) = v ^ 2 / 4) ∧
    higgs_vev.value - higgs_mass_combined.value = 12097 / 100 ∧
    higgs_vev.value + higgs_mass_combined.value = 37147 / 100 ∧
    (higgs_vev.value - higgs_mass_combined.value) /
      (higgs_vev.value + higgs_mass_combined.value) = 12097 / 37147 ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_, ?_,
          by norm_num [higgs_mass_combined, higgs_vev],
          by norm_num [higgs_mass_combined, higgs_vev],
          by norm_num [higgs_mass_combined, higgs_vev],
          higgsMassTest_consistent,
          higgsVEVTest_consistent⟩
  · intro m_H v hv
    field_simp [hv]
    ring
  · intro m_H v hm
    field_simp [hm]
    ring

assert_no_sorry higgs_s1002_vacuum_energy_density_scaling_and_mass_vev_difference_matches_derived
assert_pure_kernel higgs_s1002_vacuum_energy_density_scaling_and_mass_vev_difference_matches_derived

theorem higgs_s1002_self_coupling_scale_invariance_and_combined_window_slack_sum_matches_derived :
    (∀ c m_H v : ℝ, c ≠ 0 → v ≠ 0 →
      (c * m_H) ^ 2 / (2 * (c * v) ^ 2) = m_H ^ 2 / (2 * v ^ 2)) ∧
    (∀ c m_H v : ℝ, c ≠ 0 → v ≠ 0 →
      (c * m_H) ^ 2 / (2 * (c * v)) = c * (m_H ^ 2 / (2 * v))) ∧
    ((higgs_mass_combined.value - higgs_mass_combined.uncertainty) - 125) +
      (126 - (higgs_mass_combined.value + higgs_mass_combined.uncertainty)) = 33 / 50 ∧
    ((higgs_vev.value - higgs_vev.uncertainty) - 246) +
      (247 - (higgs_vev.value + higgs_vev.uncertainty)) = 49 / 50 ∧
    (49 / 50 : ℚ) / (33 / 50) = 49 / 33 ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc 246 247 ∧
      higgsVev_derived ∈ Set.Icc 246 247) := by
  refine ⟨?_, ?_,
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_vev],
          by norm_num,
          higgs_vev_matches_derived⟩
  · intro c m_H v hc hv
    field_simp [hc, hv]
  · intro c m_H v hc hv
    field_simp [hc, hv]

assert_no_sorry higgs_s1002_self_coupling_scale_invariance_and_combined_window_slack_sum_matches_derived
assert_pure_kernel higgs_s1002_self_coupling_scale_invariance_and_combined_window_slack_sum_matches_derived

theorem higgs_s1006_quartic_to_trilinear_ratio_and_vev_mass_corner_slacks_matches_derived :
    (∀ m_H v : ℝ, m_H ≠ 0 → v ≠ 0 →
      (m_H ^ 2 / (2 * v)) / (m_H ^ 2 / (2 * v ^ 2)) = v) ∧
    (∀ m_H v : ℝ, m_H ≠ 0 → v ≠ 0 →
      (m_H ^ 2 / (2 * v)) ^ 2 / (m_H ^ 2 / (2 * v ^ 2)) = m_H ^ 2 / 2) ∧
    (higgs_mass_combined.value - higgs_mass_combined.uncertainty) - 125 = 2 / 25 ∧
    126 - (higgs_mass_combined.value + higgs_mass_combined.uncertainty) = 29 / 50 ∧
    (higgs_vev.value - higgs_vev.uncertainty) - 246 = 21 / 100 ∧
    247 - (higgs_vev.value + higgs_vev.uncertainty) = 77 / 100 ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_, ?_,
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_vev],
          by norm_num [higgs_vev],
          higgsMassTest_consistent,
          higgsVEVTest_consistent⟩
  · intro m_H v hm hv
    field_simp [hm, hv]
  · intro m_H v hm hv
    field_simp [hm, hv]

assert_no_sorry higgs_s1006_quartic_to_trilinear_ratio_and_vev_mass_corner_slacks_matches_derived
assert_pure_kernel higgs_s1006_quartic_to_trilinear_ratio_and_vev_mass_corner_slacks_matches_derived

theorem higgs_s1006_mass_to_vev_squared_decomposition_and_relative_precision_ratio_matches_derived :
    (∀ m_H v : ℝ, v ≠ 0 →
      (v ^ 2 - m_H ^ 2) / v ^ 2 = 1 - 2 * (m_H ^ 2 / (2 * v ^ 2))) ∧
    (∀ m_H v : ℝ, v ≠ 0 →
      (v ^ 2 + m_H ^ 2) / v ^ 2 = 1 + 2 * (m_H ^ 2 / (2 * v ^ 2))) ∧
    (higgs_mass_combined.uncertainty / higgs_mass_combined.value) /
      (higgs_vev.uncertainty / higgs_vev.value) = 418574 / 12525 ∧
    (33 : ℚ) <
      (higgs_mass_combined.uncertainty / higgs_mass_combined.value) /
        (higgs_vev.uncertainty / higgs_vev.value) ∧
    (higgs_mass_combined.uncertainty / higgs_mass_combined.value) /
      (higgs_vev.uncertainty / higgs_vev.value) < 34 ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc 246 247 ∧
      higgsVev_derived ∈ Set.Icc 246 247) := by
  refine ⟨?_, ?_,
          by norm_num [higgs_mass_combined, higgs_vev],
          by norm_num [higgs_mass_combined, higgs_vev],
          by norm_num [higgs_mass_combined, higgs_vev],
          higgs_vev_matches_derived⟩
  · intro m_H v hv
    field_simp [hv]
  · intro m_H v hv
    field_simp [hv]

assert_no_sorry higgs_s1006_mass_to_vev_squared_decomposition_and_relative_precision_ratio_matches_derived
assert_pure_kernel higgs_s1006_mass_to_vev_squared_decomposition_and_relative_precision_ratio_matches_derived

theorem higgs_s1010_vev_mass_ratio_matches_derived :
    (∀ m_H v : ℝ, m_H ≠ 0 → v ≠ 0 →
      (v / m_H) ^ 2 = 1 / (2 * (m_H ^ 2 / (2 * v ^ 2)))) ∧
    higgs_vev.value / higgs_mass_combined.value = 24622 / 12525 ∧
    (196 / 100 : ℚ) < higgs_vev.value / higgs_mass_combined.value ∧
    higgs_vev.value / higgs_mass_combined.value < 197 / 100 ∧
    higgs_mass_combined.value / higgs_vev.value = 12525 / 24622 ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsVEVTest) := by
  refine ⟨?_,
          by norm_num [higgs_vev, higgs_mass_combined],
          by norm_num [higgs_vev, higgs_mass_combined],
          by norm_num [higgs_vev, higgs_mass_combined],
          by norm_num [higgs_vev, higgs_mass_combined],
          higgsMassTest_consistent,
          higgsVEVTest_consistent⟩
  intro m_H v hm hv
  field_simp [hm, hv]

assert_no_sorry higgs_s1010_vev_mass_ratio_matches_derived
assert_pure_kernel higgs_s1010_vev_mass_ratio_matches_derived

theorem higgs_s1010_corner_prod_matches_derived :
    (∀ m_H v : ℝ, v ≠ 0 →
      (v - m_H) * (v + m_H) = v ^ 2 * (1 - 2 * (m_H ^ 2 / (2 * v ^ 2)))) ∧
    (higgs_mass_combined.value + higgs_mass_combined.uncertainty) /
      (higgs_mass_combined.value - higgs_mass_combined.uncertainty) = 6271 / 6254 ∧
    (higgs_mass_combined.value - higgs_mass_combined.uncertainty) *
      (higgs_mass_combined.value + higgs_mass_combined.uncertainty) = 19609417 / 1250 ∧
    (higgs_vev.value + higgs_vev.uncertainty) /
      (higgs_vev.value - higgs_vev.uncertainty) = 24623 / 24621 ∧
    ((higgs_vev.value : ℝ) ∈ Set.Icc 246 247 ∧
      higgsVev_derived ∈ Set.Icc 246 247) := by
  refine ⟨?_,
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_mass_combined],
          by norm_num [higgs_vev],
          higgs_vev_matches_derived⟩
  intro m_H v hv
  field_simp [hv]
  ring

assert_no_sorry higgs_s1010_corner_prod_matches_derived
assert_pure_kernel higgs_s1010_corner_prod_matches_derived

end PhysProof
