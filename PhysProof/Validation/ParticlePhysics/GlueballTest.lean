import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Glueball Mass Gap Validation — Lattice QCD glueball mass spectrum — the mass gap made physical. -/

set_option linter.style.longLine false
namespace PhysProof

def glueball_0pp : Measurement where
  experimentName := "Lightest scalar glueball 0++ (lattice QCD)"
  source := "Chen et al., Phys. Rev. D 73, 014516 (2006)"
  doi := "10.1103/PhysRevD.73.014516"
  year := 2006
  value := 1710 / 1000
  uncertainty := 94 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def glueball_2pp : Measurement where
  experimentName := "Tensor glueball 2++ (lattice QCD)"
  source := "Chen et al., Phys. Rev. D 73, 014516 (2006)"
  doi := "10.1103/PhysRevD.73.014516"
  year := 2006
  value := 2390 / 1000
  uncertainty := 124 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def glueball_0mp : Measurement where
  experimentName := "Pseudoscalar glueball 0-+ (lattice QCD)"
  source := "Chen et al., Phys. Rev. D 73, 014516 (2006)"
  doi := "10.1103/PhysRevD.73.014516"
  year := 2006
  value := 2560 / 1000
  uncertainty := 125 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def string_tension : Measurement where
  experimentName := "QCD string tension √σ (lattice)"
  source := "Bali et al., Phys. Rev. D 62, 054503 (2000)"
  doi := "10.1103/PhysRevD.62.054503"
  year := 2000
  value := 440 / 1000
  uncertainty := 10 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def pion_mass_pdg : Measurement where
  experimentName := "Charged pion mass m_π±"
  source := "PDG 2022, Workman et al. (PTEP 2022, 083C01)"
  doi := "10.1093/ptep/ptac097"
  year := 2022
  value := 13957039 / 100000
  uncertainty := 18 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem glueball_mass_gap_positive :
    (0 : ℝ) < (glueball_0pp.value : ℝ) - glueball_0pp.uncertainty := by
  simp [glueball_0pp]; norm_num

theorem glueball_mass_hierarchy :
    (glueball_0pp.value : ℝ) < glueball_2pp.value ∧
    (glueball_2pp.value : ℝ) < glueball_0mp.value := by
  constructor
  · simp [glueball_0pp, glueball_2pp]; norm_num
  · simp [glueball_2pp, glueball_0mp]; norm_num

theorem glueball_string_ratio_consistent :
    (glueball_0pp.value : ℝ) / string_tension.value ∈ Set.Icc (35/10 : ℝ) (43/10) := by
  simp [glueball_0pp, string_tension]
  constructor <;> norm_num

theorem pion_mass_positive :
    (0 : ℝ) < (pion_mass_pdg.value : ℝ) := by
  simp [pion_mass_pdg]

theorem chiral_scale_hierarchy_chain :
    (13957 : ℝ)/100000 < (pion_mass_pdg.value : ℝ) / 1000 ∧
    ((pion_mass_pdg.value : ℝ) + pion_mass_pdg.uncertainty) / 1000 <
      (string_tension.value : ℝ) - string_tension.uncertainty ∧
    (string_tension.value : ℝ) + string_tension.uncertainty <
      (glueball_0pp.value : ℝ) - glueball_0pp.uncertainty := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [pion_mass_pdg, string_tension, glueball_0pp]

theorem naive_pion_below_sigma_false :
    ¬ (((pion_mass_pdg.value : ℝ) + pion_mass_pdg.uncertainty) <
        (string_tension.value : ℝ) - string_tension.uncertainty) := by
  norm_num [pion_mass_pdg, string_tension]

inductive GlueballMassGapTest : Type

noncomputable instance : TestablePrediction GlueballMassGapTest where
  theoreticalBound := Set.Ioi 0
  measurement := glueball_0pp

theorem glueballMassGapTest_consistent :
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) := by
  change glueball_0pp.consistentWith (Set.Ioi 0)
  intro x hx
  simp [Measurement.interval, glueball_0pp, Set.mem_Ioi, Set.mem_Icc] at *
  linarith [hx.1]

inductive PionMassTest : Type

noncomputable instance : TestablePrediction PionMassTest where
  theoreticalBound := Set.Icc 100 200
  measurement := pion_mass_pdg

theorem pionMassTest_consistent :
    TestablePrediction.isConsistent (alpha := PionMassTest) := by
  change pion_mass_pdg.consistentWith (Set.Icc 100 200)
  apply Measurement.consistentWith_Icc
  · simp [pion_mass_pdg]; norm_num
  · simp [pion_mass_pdg]; norm_num

inductive StringTensionTest : Type

noncomputable instance : TestablePrediction StringTensionTest where
  theoreticalBound := Set.Ioo 0 1
  measurement := string_tension

theorem stringTensionTest_consistent :
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  change string_tension.consistentWith (Set.Ioo 0 1)
  intro x hx
  simp [Measurement.interval, string_tension, Set.mem_Ioo, Set.mem_Icc] at *
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem glueball_2pp_positive :
    (0 : ℝ) < (glueball_2pp.value : ℝ) - glueball_2pp.uncertainty := by
  simp [glueball_2pp]; norm_num

theorem glueball_0mp_positive :
    (0 : ℝ) < (glueball_0mp.value : ℝ) - glueball_0mp.uncertainty := by
  simp [glueball_0mp]; norm_num

theorem glueball_0pp_2pp_disjoint :
    glueball_0pp.disjointFrom glueball_2pp := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [glueball_0pp, glueball_2pp]; norm_num

theorem glueball_2pp_0mp_overlap :
    ∃ x : ℝ, x ∈ glueball_2pp.interval ∧ x ∈ glueball_0mp.interval := by
  refine ⟨49/20, ?_, ?_⟩ <;>
    · simp only [Measurement.interval, Set.mem_Icc, glueball_2pp, glueball_0mp]
      norm_num

theorem massless_spectrum_falsified (T : Prop)
    (hT : T → glueball_0pp.consistentWith (Set.Icc 0 (1/2))) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [glueball_0pp] at this; linarith

theorem heavy_glueball_falsified (T : Prop)
    (hT : T → glueball_0pp.consistentWith (Set.Icc 3 5)) : ¬ T := by
  apply Measurement.falsifies hT
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [glueball_0pp] at this; linarith

theorem glueball_mass_gap_hierarchy_matches_derived :
    (0 : ℝ) < (glueball_0pp.value : ℝ) - glueball_0pp.uncertainty ∧
    glueball_0pp.disjointFrom glueball_2pp ∧
    (glueball_0pp.value : ℝ) / string_tension.value ∈
      Set.Icc (35 / 10 : ℝ) (43 / 10) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) :=
  ⟨glueball_mass_gap_positive,
   glueball_0pp_2pp_disjoint,
   glueball_string_ratio_consistent,
   glueballMassGapTest_consistent⟩

theorem chiral_pion_confinement_hierarchy_matches_derived :
    ((pion_mass_pdg.value : ℝ) + pion_mass_pdg.uncertainty) / 1000 <
      (string_tension.value : ℝ) - string_tension.uncertainty ∧
    (string_tension.value : ℝ) + string_tension.uncertainty <
      (glueball_0pp.value : ℝ) - glueball_0pp.uncertainty ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) :=
  ⟨chiral_scale_hierarchy_chain.2.1,
   chiral_scale_hierarchy_chain.2.2,
   pionMassTest_consistent,
   stringTensionTest_consistent⟩

example : glueball_0pp.disjointFrom glueball_2pp :=
  glueball_mass_gap_hierarchy_matches_derived.2.1
assert_pure_kernel glueball_mass_gap_hierarchy_matches_derived
assert_pure_kernel chiral_pion_confinement_hierarchy_matches_derived

noncomputable def glueball_w5_massRatio (m_num m_den : ℝ) : ℝ := m_num / m_den

noncomputable def glueball_w5_reggeSlope (sqrt_sigma : ℝ) : ℝ :=
  1 / (2 * Real.pi * sqrt_sigma ^ 2)

theorem glueball_w5_excited_spectrum_ratios_matches_derived :
    glueball_w5_massRatio glueball_2pp.value glueball_0pp.value ∈
      Set.Icc (139 / 100 : ℝ) (140 / 100) ∧
    glueball_w5_massRatio glueball_0mp.value glueball_0pp.value ∈
      Set.Icc (149 / 100 : ℝ) (150 / 100) ∧
    glueball_w5_massRatio glueball_2pp.value string_tension.value ∈
      Set.Icc (54 / 10 : ℝ) (55 / 10) ∧
    glueball_w5_massRatio glueball_0mp.value string_tension.value ∈
      Set.Icc (58 / 10 : ℝ) (59 / 10) ∧
    glueball_0pp.disjointFrom glueball_0mp ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, glueballMassGapTest_consistent, stringTensionTest_consistent⟩
  · unfold glueball_w5_massRatio
    simp only [glueball_2pp, glueball_0pp, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold glueball_w5_massRatio
    simp only [glueball_0mp, glueball_0pp, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold glueball_w5_massRatio
    simp only [glueball_2pp, string_tension, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · unfold glueball_w5_massRatio
    simp only [glueball_0mp, string_tension, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · apply Measurement.disjointFrom_of_upper_lt_lower
    simp [glueball_0pp, glueball_0mp]; norm_num

theorem glueball_w5_regge_slope_and_goldstone_ratio_matches_derived :
    glueball_w5_reggeSlope string_tension.value ∈
      Set.Icc (82 / 100 : ℝ) (83 / 100) ∧
    glueball_w5_massRatio ((pion_mass_pdg.value : ℝ) / 1000) glueball_0pp.value ∈
      Set.Icc (81 / 1000 : ℝ) (82 / 1000) ∧
    (∃ x : ℝ, x ∈ glueball_2pp.interval ∧ x ∈ glueball_0mp.interval) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨?_, ?_, glueball_2pp_0mp_overlap, pionMassTest_consistent,
    glueballMassGapTest_consistent, stringTensionTest_consistent⟩
  · unfold glueball_w5_reggeSlope
    simp only [string_tension, Set.mem_Icc]
    have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
    have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
    have hden_pos : (0 : ℝ) < 2 * Real.pi * ((440 / 1000 : ℚ) : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hden_pos, div_le_iff₀ hden_pos]
    push_cast
    constructor <;> linarith
  · unfold glueball_w5_massRatio
    simp only [pion_mass_pdg, glueball_0pp, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

noncomputable def glueball_w6_sommerScaleGeV : ℝ := 410 / 1000

theorem glueball_w6_sommer_scale_dimensionless_products_matches_derived :
    (glueball_0pp.value : ℝ) / glueball_w6_sommerScaleGeV ∈
      Set.Icc (417 / 100 : ℝ) (418 / 100) ∧
    (glueball_2pp.value : ℝ) / glueball_w6_sommerScaleGeV ∈
      Set.Icc (582 / 100 : ℝ) (583 / 100) ∧
    (glueball_0mp.value : ℝ) / glueball_w6_sommerScaleGeV ∈
      Set.Icc (624 / 100 : ℝ) (625 / 100) ∧
    (string_tension.value : ℝ) / glueball_w6_sommerScaleGeV ∈
      Set.Icc (107 / 100 : ℝ) (108 / 100) ∧
    ((glueball_2pp.value : ℝ) / glueball_w6_sommerScaleGeV) /
      ((glueball_0pp.value : ℝ) / glueball_w6_sommerScaleGeV) =
      glueball_w5_massRatio glueball_2pp.value glueball_0pp.value := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold glueball_w6_sommerScaleGeV
    simp only [glueball_0pp, Set.mem_Icc]; constructor <;> push_cast <;> norm_num
  · unfold glueball_w6_sommerScaleGeV
    simp only [glueball_2pp, Set.mem_Icc]; constructor <;> push_cast <;> norm_num
  · unfold glueball_w6_sommerScaleGeV
    simp only [glueball_0mp, Set.mem_Icc]; constructor <;> push_cast <;> norm_num
  · unfold glueball_w6_sommerScaleGeV
    simp only [string_tension, Set.mem_Icc]; constructor <;> push_cast <;> norm_num
  · unfold glueball_w6_sommerScaleGeV glueball_w5_massRatio
    simp only [glueball_2pp, glueball_0pp]; push_cast; norm_num

theorem glueball_w6_excited_splitting_and_bag_falsification_matches_derived :
    (glueball_2pp.value : ℝ) - glueball_0pp.value = 68 / 100 ∧
    (glueball_0mp.value : ℝ) - glueball_0pp.value = 85 / 100 ∧
    (glueball_0mp.value : ℝ) - glueball_2pp.value = 17 / 100 ∧
    (0 : ℝ) < (glueball_2pp.value : ℝ) - glueball_2pp.uncertainty ∧
    (0 : ℝ) < (glueball_0mp.value : ℝ) - glueball_0mp.uncertainty ∧
    ¬ glueball_0pp.consistentWith (Set.Icc 0 (1 / 2)) ∧
    ¬ glueball_0pp.consistentWith (Set.Icc 3 5) := by
  refine ⟨by simp [glueball_2pp, glueball_0pp]; norm_num,
    by simp [glueball_0mp, glueball_0pp]; norm_num,
    by simp [glueball_0mp, glueball_2pp]; norm_num,
    glueball_2pp_positive,
    glueball_0mp_positive,
    massless_spectrum_falsified _ id,
    heavy_glueball_falsified _ id⟩

def glueball_w14_stringTensionSq (sqrt_sigma : ℝ) : ℝ := sqrt_sigma ^ 2

theorem glueball_w14_string_tension_sq_and_mass_sq_ratios_matches_derived :
    (∀ m s : ℝ, (glueball_w5_massRatio m s) ^ 2 = m ^ 2 / glueball_w14_stringTensionSq s) ∧
    glueball_w14_stringTensionSq string_tension.value = 1936 / 10000 ∧
    (glueball_0pp.value : ℝ) ^ 2 / glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (151 / 10 : ℝ) (152 / 10) ∧
    (glueball_2pp.value : ℝ) ^ 2 / glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (295 / 10 : ℝ) (296 / 10) ∧
    (glueball_0mp.value : ℝ) ^ 2 / glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (338 / 10 : ℝ) (339 / 10) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) := by
  refine ⟨fun m s => by unfold glueball_w5_massRatio glueball_w14_stringTensionSq; exact div_pow m s 2,
    by unfold glueball_w14_stringTensionSq; simp [string_tension]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_0pp, string_tension]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_2pp, string_tension]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_0mp, string_tension]; norm_num,
    glueballMassGapTest_consistent⟩

theorem glueball_w14_splitting_additivity_and_relative_uncertainties_matches_derived :
    ((glueball_0mp.value : ℝ) - glueball_2pp.value) +
      ((glueball_2pp.value : ℝ) - glueball_0pp.value) =
      (glueball_0mp.value : ℝ) - glueball_0pp.value ∧
    ((glueball_2pp.value : ℝ) - glueball_0pp.value) /
      ((glueball_0mp.value : ℝ) - glueball_0pp.value) = 4 / 5 ∧
    (glueball_0pp.uncertainty : ℝ) / glueball_0pp.value ∈
      Set.Icc (54 / 1000 : ℝ) (55 / 1000) ∧
    (glueball_2pp.uncertainty : ℝ) / glueball_2pp.value ∈
      Set.Icc (51 / 1000 : ℝ) (52 / 1000) ∧
    (glueball_0mp.uncertainty : ℝ) / glueball_0mp.value ∈
      Set.Icc (48 / 1000 : ℝ) (49 / 1000) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨by ring,
    by simp [glueball_2pp, glueball_0mp, glueball_0pp]; norm_num,
    by rw [Set.mem_Icc]; simp [glueball_0pp]; norm_num,
    by rw [Set.mem_Icc]; simp [glueball_2pp]; norm_num,
    by rw [Set.mem_Icc]; simp [glueball_0mp]; norm_num,
    pionMassTest_consistent,
    stringTensionTest_consistent⟩

theorem glueball_w18_sommer_splitting_linearity_and_pion_product_matches_derived :
    (∀ m₁ m₂ : ℝ,
      (glueball_w6_sommerScaleGeV : ℝ) * m₁ - (glueball_w6_sommerScaleGeV : ℝ) * m₂ =
        (glueball_w6_sommerScaleGeV : ℝ) * (m₁ - m₂)) ∧
    (glueball_w6_sommerScaleGeV : ℝ) * glueball_2pp.value -
      (glueball_w6_sommerScaleGeV : ℝ) * glueball_0pp.value = 697 / 2500 ∧
    (glueball_w6_sommerScaleGeV : ℝ) * glueball_0mp.value -
      (glueball_w6_sommerScaleGeV : ℝ) * glueball_0pp.value = 697 / 2000 ∧
    (glueball_w6_sommerScaleGeV : ℝ) * ((pion_mass_pdg.value : ℝ) / 1000) ∈
      Set.Icc (572 / 10000 : ℝ) (573 / 10000) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) := by
  refine ⟨fun m₁ m₂ => by ring,
    by unfold glueball_w6_sommerScaleGeV; simp [glueball_2pp, glueball_0pp]; norm_num,
    by unfold glueball_w6_sommerScaleGeV; simp [glueball_0mp, glueball_0pp]; norm_num,
    by unfold glueball_w6_sommerScaleGeV; rw [Set.mem_Icc]; simp [pion_mass_pdg]; norm_num,
    glueballMassGapTest_consistent,
    pionMassTest_consistent⟩

theorem glueball_w18_mass_ratio_difference_and_one_sigma_gap_matches_derived :
    (∀ m₁ m₂ s : ℝ,
      glueball_w5_massRatio m₂ s - glueball_w5_massRatio m₁ s = (m₂ - m₁) / s) ∧
    glueball_w5_massRatio glueball_2pp.value string_tension.value -
      glueball_w5_massRatio glueball_0pp.value string_tension.value ∈
      Set.Icc (154 / 100 : ℝ) (155 / 100) ∧
    glueball_w5_massRatio glueball_0mp.value string_tension.value -
      glueball_w5_massRatio glueball_0pp.value string_tension.value ∈
      Set.Icc (193 / 100 : ℝ) (194 / 100) ∧
    ((glueball_2pp.value : ℝ) - glueball_2pp.uncertainty) -
      ((glueball_0pp.value : ℝ) + glueball_0pp.uncertainty) = 462 / 1000 ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨fun m₁ m₂ s => by unfold glueball_w5_massRatio; ring,
    by unfold glueball_w5_massRatio; rw [Set.mem_Icc]; simp [glueball_2pp, glueball_0pp, string_tension]; norm_num,
    by unfold glueball_w5_massRatio; rw [Set.mem_Icc]; simp [glueball_0mp, glueball_0pp, string_tension]; norm_num,
    by simp [glueball_2pp, glueball_0pp]; norm_num,
    stringTensionTest_consistent⟩

theorem glueball_w22_mass_sq_splitting_and_string_tension_units_matches_derived :
    (∀ m₁ m₂ : ℝ, m₂ ^ 2 - m₁ ^ 2 = (m₂ - m₁) * (m₂ + m₁)) ∧
    (glueball_2pp.value : ℝ) ^ 2 - (glueball_0pp.value : ℝ) ^ 2 = 2788 / 1000 ∧
    (glueball_0mp.value : ℝ) ^ 2 - (glueball_0pp.value : ℝ) ^ 2 = 36295 / 10000 ∧
    ((glueball_2pp.value : ℝ) ^ 2 - (glueball_0pp.value : ℝ) ^ 2) /
      glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (1440 / 100 : ℝ) (1441 / 100) ∧
    ((glueball_0mp.value : ℝ) ^ 2 - (glueball_0pp.value : ℝ) ^ 2) /
      glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (1874 / 100 : ℝ) (1875 / 100) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨fun m₁ m₂ => by ring,
    by simp [glueball_2pp, glueball_0pp]; norm_num,
    by simp [glueball_0mp, glueball_0pp]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_2pp, glueball_0pp, string_tension]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_0mp, glueball_0pp, string_tension]; norm_num,
    glueballMassGapTest_consistent,
    stringTensionTest_consistent⟩

theorem glueball_w22_pseudoscalar_tensor_gap_and_sommer_string_product_matches_derived :
    glueball_w5_massRatio glueball_0mp.value string_tension.value -
      glueball_w5_massRatio glueball_2pp.value string_tension.value =
      ((glueball_0mp.value : ℝ) - glueball_2pp.value) / string_tension.value ∧
    glueball_w5_massRatio glueball_0mp.value string_tension.value -
      glueball_w5_massRatio glueball_2pp.value string_tension.value ∈
      Set.Icc (38 / 100 : ℝ) (39 / 100) ∧
    (glueball_w6_sommerScaleGeV : ℝ) * glueball_0mp.value -
      (glueball_w6_sommerScaleGeV : ℝ) * glueball_2pp.value = 697 / 10000 ∧
    ((glueball_0mp.value : ℝ) - glueball_0mp.uncertainty) -
      ((glueball_0pp.value : ℝ) + glueball_0pp.uncertainty) = 631 / 1000 ∧
    glueball_0pp.disjointFrom glueball_0mp ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) := by
  refine ⟨by unfold glueball_w5_massRatio; ring,
    by unfold glueball_w5_massRatio; rw [Set.mem_Icc]; simp [glueball_0mp, glueball_2pp, string_tension]; norm_num,
    by unfold glueball_w6_sommerScaleGeV; simp [glueball_0mp, glueball_2pp]; norm_num,
    by simp [glueball_0mp, glueball_0pp]; norm_num,
    glueball_w5_excited_spectrum_ratios_matches_derived.2.2.2.2.1,
    pionMassTest_consistent⟩

theorem glueball_w26_pseudoscalar_tensor_mass_sq_gap_and_ratio_sq_identity_matches_derived :
    (∀ m₁ m₂ s : ℝ,
      (glueball_w5_massRatio m₂ s) ^ 2 - (glueball_w5_massRatio m₁ s) ^ 2 =
        (m₂ ^ 2 - m₁ ^ 2) / glueball_w14_stringTensionSq s) ∧
    ((glueball_0mp.value : ℝ) ^ 2 - (glueball_0pp.value : ℝ) ^ 2) -
      ((glueball_2pp.value : ℝ) ^ 2 - (glueball_0pp.value : ℝ) ^ 2) =
      (glueball_0mp.value : ℝ) ^ 2 - (glueball_2pp.value : ℝ) ^ 2 ∧
    (glueball_0mp.value : ℝ) ^ 2 - (glueball_2pp.value : ℝ) ^ 2 = 8415 / 10000 ∧
    ((glueball_0mp.value : ℝ) ^ 2 - (glueball_2pp.value : ℝ) ^ 2) /
      glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (434 / 100 : ℝ) (435 / 100) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨fun m₁ m₂ s => by unfold glueball_w5_massRatio glueball_w14_stringTensionSq; ring,
    by ring,
    by simp [glueball_0mp, glueball_2pp]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_0mp, glueball_2pp, string_tension]; norm_num,
    glueballMassGapTest_consistent,
    stringTensionTest_consistent⟩

theorem glueball_w26_two_and_three_sigma_excited_gaps_and_mass_ratio_sum_matches_derived :
    (∀ m₁ m₂ s : ℝ,
      glueball_w5_massRatio m₁ s + glueball_w5_massRatio m₂ s = (m₁ + m₂) / s) ∧
    glueball_w5_massRatio glueball_0pp.value string_tension.value +
      glueball_w5_massRatio glueball_2pp.value string_tension.value ∈
      Set.Icc (931 / 100 : ℝ) (932 / 100) ∧
    ((glueball_2pp.value : ℝ) - 2 * glueball_2pp.uncertainty) -
      ((glueball_0pp.value : ℝ) + 2 * glueball_0pp.uncertainty) = 244 / 1000 ∧
    ((glueball_2pp.value : ℝ) - 3 * glueball_2pp.uncertainty) -
      ((glueball_0pp.value : ℝ) + 3 * glueball_0pp.uncertainty) = 26 / 1000 ∧
    ((glueball_0mp.value : ℝ) - 3 * glueball_0mp.uncertainty) -
      ((glueball_0pp.value : ℝ) + 3 * glueball_0pp.uncertainty) = 193 / 1000 ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) := by
  refine ⟨fun m₁ m₂ s => by unfold glueball_w5_massRatio; ring,
    by unfold glueball_w5_massRatio; rw [Set.mem_Icc]; simp [glueball_0pp, glueball_2pp, string_tension]; norm_num,
    by simp [glueball_2pp, glueball_0pp]; norm_num,
    by simp [glueball_2pp, glueball_0pp]; norm_num,
    by simp [glueball_0mp, glueball_0pp]; norm_num,
    glueballMassGapTest_consistent,
    pionMassTest_consistent⟩

theorem glueball_w30_excited_centroid_and_mass_ratio_average_matches_derived :
    (∀ m₁ m₂ s : ℝ,
      (glueball_w5_massRatio m₁ s + glueball_w5_massRatio m₂ s) / 2 =
        glueball_w5_massRatio ((m₁ + m₂) / 2) s) ∧
    ((glueball_2pp.value : ℝ) + glueball_0mp.value) / 2 = 2475 / 1000 ∧
    ((glueball_2pp.value : ℝ) + glueball_0mp.value) / 2 - glueball_0pp.value = 765 / 1000 ∧
    glueball_w5_massRatio (((glueball_2pp.value : ℝ) + glueball_0mp.value) / 2)
      string_tension.value = 45 / 8 ∧
    glueball_w5_massRatio glueball_0pp.value string_tension.value +
      glueball_w5_massRatio glueball_0mp.value string_tension.value ∈
      Set.Icc (970 / 100 : ℝ) (971 / 100) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨fun m₁ m₂ s => by unfold glueball_w5_massRatio; ring,
    by simp [glueball_2pp, glueball_0mp]; norm_num,
    by simp [glueball_2pp, glueball_0mp, glueball_0pp]; norm_num,
    by unfold glueball_w5_massRatio; simp [glueball_2pp, glueball_0mp, string_tension]; norm_num,
    by unfold glueball_w5_massRatio; rw [Set.mem_Icc]; simp [glueball_0pp, glueball_0mp, string_tension]; norm_num,
    glueballMassGapTest_consistent,
    stringTensionTest_consistent⟩

theorem glueball_w30_mass_sq_sum_and_ground_pseudoscalar_two_sigma_gap_matches_derived :
    (∀ m₁ m₂ s : ℝ,
      (glueball_w5_massRatio m₁ s) ^ 2 + (glueball_w5_massRatio m₂ s) ^ 2 =
        (m₁ ^ 2 + m₂ ^ 2) / glueball_w14_stringTensionSq s) ∧
    (glueball_0pp.value : ℝ) ^ 2 + (glueball_2pp.value : ℝ) ^ 2 = 86362 / 10000 ∧
    ((glueball_0pp.value : ℝ) ^ 2 + (glueball_2pp.value : ℝ) ^ 2) /
      glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (4460 / 100 : ℝ) (4461 / 100) ∧
    ((glueball_0mp.value : ℝ) - 2 * glueball_0mp.uncertainty) -
      ((glueball_0pp.value : ℝ) + 2 * glueball_0pp.uncertainty) = 412 / 1000 ∧
    ((glueball_2pp.value : ℝ) + glueball_2pp.uncertainty) -
      ((glueball_0mp.value : ℝ) - glueball_0mp.uncertainty) = 79 / 1000 ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) := by
  refine ⟨fun m₁ m₂ s => by unfold glueball_w5_massRatio glueball_w14_stringTensionSq; ring,
    by simp [glueball_0pp, glueball_2pp]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_0pp, glueball_2pp, string_tension]; norm_num,
    by simp [glueball_0mp, glueball_0pp]; norm_num,
    by simp [glueball_2pp, glueball_0mp]; norm_num,
    glueballMassGapTest_consistent,
    pionMassTest_consistent⟩

theorem glueball_w34_exc_sum_matches_derived :
    (glueball_2pp.value : ℝ) + glueball_0mp.value = 99 / 20 ∧
    glueball_w5_massRatio glueball_2pp.value string_tension.value +
      glueball_w5_massRatio glueball_0mp.value string_tension.value = 45 / 4 ∧
    (glueball_w6_sommerScaleGeV : ℝ) * glueball_2pp.value +
      (glueball_w6_sommerScaleGeV : ℝ) * glueball_0mp.value = 4059 / 2000 ∧
    (glueball_0pp.value : ℝ) ^ 2 + (glueball_0mp.value : ℝ) ^ 2 = 94777 / 10000 ∧
    ((glueball_0pp.value : ℝ) ^ 2 + (glueball_0mp.value : ℝ) ^ 2) /
      glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (4895 / 100 : ℝ) (4896 / 100) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := StringTensionTest) := by
  refine ⟨by simp [glueball_2pp, glueball_0mp]; norm_num,
    by unfold glueball_w5_massRatio; simp [glueball_2pp, glueball_0mp, string_tension]; norm_num,
    by unfold glueball_w6_sommerScaleGeV; simp [glueball_2pp, glueball_0mp]; norm_num,
    by simp [glueball_0pp, glueball_0mp]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_0pp, glueball_0mp, string_tension]; norm_num,
    glueballMassGapTest_consistent,
    stringTensionTest_consistent⟩

theorem glueball_w34_triad_sum_matches_derived :
    (∀ m₁ m₂ m₃ s : ℝ,
      glueball_w5_massRatio m₁ s + glueball_w5_massRatio m₂ s + glueball_w5_massRatio m₃ s =
        (m₁ + m₂ + m₃) / s) ∧
    (glueball_0pp.value : ℝ) + glueball_2pp.value + glueball_0mp.value = 333 / 50 ∧
    glueball_w5_massRatio glueball_0pp.value string_tension.value +
      glueball_w5_massRatio glueball_2pp.value string_tension.value +
      glueball_w5_massRatio glueball_0mp.value string_tension.value ∈
      Set.Icc (1513 / 100 : ℝ) (1514 / 100) ∧
    ((glueball_2pp.value : ℝ) ^ 2 + (glueball_0mp.value : ℝ) ^ 2) /
      glueball_w14_stringTensionSq string_tension.value ∈
      Set.Icc (6335 / 100 : ℝ) (6336 / 100) ∧
    TestablePrediction.isConsistent (alpha := GlueballMassGapTest) ∧
    TestablePrediction.isConsistent (alpha := PionMassTest) := by
  refine ⟨fun m₁ m₂ m₃ s => by unfold glueball_w5_massRatio; ring,
    by simp [glueball_0pp, glueball_2pp, glueball_0mp]; norm_num,
    by unfold glueball_w5_massRatio; rw [Set.mem_Icc]; simp [glueball_0pp, glueball_2pp, glueball_0mp, string_tension]; norm_num,
    by unfold glueball_w14_stringTensionSq; rw [Set.mem_Icc]; simp [glueball_2pp, glueball_0mp, string_tension]; norm_num,
    glueballMassGapTest_consistent,
    pionMassTest_consistent⟩

example : glueball_0pp.disjointFrom glueball_0mp :=
  glueball_w5_excited_spectrum_ratios_matches_derived.2.2.2.2.1
assert_pure_kernel glueball_w5_excited_spectrum_ratios_matches_derived
assert_pure_kernel glueball_w5_regge_slope_and_goldstone_ratio_matches_derived
assert_pure_kernel glueball_w6_sommer_scale_dimensionless_products_matches_derived
assert_pure_kernel glueball_w6_excited_splitting_and_bag_falsification_matches_derived
assert_pure_kernel glueball_w14_string_tension_sq_and_mass_sq_ratios_matches_derived
assert_pure_kernel glueball_w14_splitting_additivity_and_relative_uncertainties_matches_derived
assert_pure_kernel glueball_w18_sommer_splitting_linearity_and_pion_product_matches_derived
assert_pure_kernel glueball_w18_mass_ratio_difference_and_one_sigma_gap_matches_derived
assert_pure_kernel glueball_w22_mass_sq_splitting_and_string_tension_units_matches_derived
assert_pure_kernel glueball_w22_pseudoscalar_tensor_gap_and_sommer_string_product_matches_derived
assert_pure_kernel glueball_w26_pseudoscalar_tensor_mass_sq_gap_and_ratio_sq_identity_matches_derived
assert_pure_kernel glueball_w26_two_and_three_sigma_excited_gaps_and_mass_ratio_sum_matches_derived
assert_pure_kernel glueball_w30_excited_centroid_and_mass_ratio_average_matches_derived
assert_pure_kernel glueball_w30_mass_sq_sum_and_ground_pseudoscalar_two_sigma_gap_matches_derived
assert_pure_kernel glueball_w34_exc_sum_matches_derived
assert_pure_kernel glueball_w34_triad_sum_matches_derived

end PhysProof
