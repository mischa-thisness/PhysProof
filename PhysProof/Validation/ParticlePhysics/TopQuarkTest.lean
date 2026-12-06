import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.ParticlePhysics.HiggsTest
import PhysProof.Util.AssertPureKernel

/-! Top Quark Mass Validation — Top quark mass from CMS and ATLAS — heaviest fundamental particle with Yukawa ≈ 1. -/

set_option linter.style.longLine false
namespace PhysProof

def top_mass_cms : Measurement where
  experimentName := "Top quark mass (ATLAS+CMS 7+8 TeV combination, 2024)"
  source := "ATLAS and CMS Collaborations, Phys. Rev. Lett. 132, 261902 (2024), Table 1 col 1"
  doi := "10.1103/PhysRevLett.132.261902"
  year := 2024
  value := 17252 / 100
  uncertainty := 33 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def top_mass_atlas : Measurement where
  experimentName := "Top quark mass (CMS-only 7+8 TeV combination, PRL 132, 261902 Table 1 col 3)"
  source := "ATLAS and CMS Collaborations, Phys. Rev. Lett. 132, 261902 (2024), arXiv:2402.08713 Table 1 col 3 (CMS-only 7+8 TeV combination: 172.52 ± 0.14 (stat) ± 0.39 (syst) = 172.52 ± 0.42 GeV)"
  doi := "10.1103/PhysRevLett.132.261902"
  year := 2024
  value := 17252 / 100
  uncertainty := 42 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def top_mass_atlas_7_8_tev : Measurement where
  experimentName := "Top quark mass (ATLAS-only 7+8 TeV combination, PRL 132, 261902 Table 1 col 2)"
  source := "ATLAS and CMS Collaborations, Phys. Rev. Lett. 132, 261902 (2024), arXiv:2402.08713 Table 1 col 2"
  doi := "10.1103/PhysRevLett.132.261902"
  year := 2024
  value := 17271 / 100
  uncertainty := 48 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def top_mass_world : Measurement where
  experimentName := "Top quark mass (PDG 2024 world average)"
  source := "PDG 2024, Navas et al., Phys. Rev. D 110, 030001"
  doi := "10.1103/PhysRevD.110.030001"
  year := 2024
  value := 17257 / 100
  uncertainty := 29 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

theorem top_mass_positive :
    (0 : ℝ) < (top_mass_world.value : ℝ) - top_mass_world.uncertainty := by
  simp [top_mass_world]; norm_num

theorem top_mass_cms_atlas_consistent :
    top_mass_cms.consistentWith (Set.Icc (172 : ℝ) 173) ∧
    top_mass_atlas.consistentWith (Set.Icc (172 : ℝ) 173) := by
  constructor
  · apply Measurement.consistentWith_Icc
    · simp [top_mass_cms]; norm_num
    · simp [top_mass_cms]; norm_num
  · apply Measurement.consistentWith_Icc
    · simp [top_mass_atlas]; norm_num
    · simp [top_mass_atlas]; norm_num

theorem top_mass_atlas_7_8_tev_consistent :
    top_mass_atlas_7_8_tev.consistentWith (Set.Icc (172 : ℝ) 174) ∧
    top_mass_atlas_7_8_tev.consistentWith (Set.Icc (150 : ℝ) 200) := by
  constructor
  · apply Measurement.consistentWith_Icc <;> (simp [top_mass_atlas_7_8_tev]; norm_num)
  · apply Measurement.consistentWith_Icc <;> (simp [top_mass_atlas_7_8_tev]; norm_num)

theorem top_mass_all_four_overlap :
    ∃ m : ℝ,
      m ∈ top_mass_cms.interval ∧
      m ∈ top_mass_atlas.interval ∧
      m ∈ top_mass_atlas_7_8_tev.interval ∧
      m ∈ top_mass_world.interval := by
  refine ⟨17252 / 100, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Measurement.interval, Set.mem_Icc,
        top_mass_cms, top_mass_atlas, top_mass_atlas_7_8_tev, top_mass_world]
      norm_num

theorem top_mass_sanity_lower :
    (170 : ℝ) < (top_mass_world.value : ℝ) := by
  simp [top_mass_world]; norm_num

theorem top_mass_sanity_upper :
    (top_mass_world.value : ℝ) < 175 := by
  simp [top_mass_world]; norm_num

theorem top_heavier_than_w :
    (805 / 10 : ℝ) < (top_mass_world.value : ℝ) - top_mass_world.uncertainty := by
  simp [top_mass_world]; norm_num

theorem top_yukawa_near_unity :
    (top_mass_world.value : ℝ) / (24622 / 100 : ℝ) ∈ Set.Icc (69/100 : ℝ) (72/100) := by
  simp [top_mass_world]
  constructor <;> norm_num

theorem top_yukawa_divisor_locked : (24622 / 100 : ℚ) = higgs_vev.value := by
  norm_num [higgs_vev]

noncomputable def topYukawaSq_derived : ℝ :=
  2 * Real.sqrt 2 * fermiConstant_GeVm2 * ((top_mass_world.value : ℝ)) ^ 2

theorem topYukawaSq_derived_mem_band :
    topYukawaSq_derived ∈ Set.Icc (982/1000 : ℝ) (983/1000) := by
  unfold topYukawaSq_derived fermiConstant_GeVm2
  have h2lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2hi : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  simp only [top_mass_world]
  refine ⟨?_, ?_⟩ <;> push_cast <;> nlinarith [h2lo, h2hi]

theorem top_yukawa_matches_derived_via_fermi :
    (top_mass_world.value : ℝ) / (higgs_vev.value : ℝ) ∈ Set.Icc (69/100 : ℝ) (72/100) ∧
    topYukawaSq_derived ∈ Set.Icc (982/1000 : ℝ) (983/1000) := by
  refine ⟨?_, topYukawaSq_derived_mem_band⟩
  have h := top_yukawa_near_unity
  rw [show ((higgs_vev.value : ℝ)) = (24622 / 100 : ℝ) by norm_num [higgs_vev]]
  exact h

theorem technicolor_light_top_violates :
    ¬ (top_mass_world.consistentWith (Set.Icc (0 : ℝ) 100)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff top_mass_world 0 100).mp hc
  simp [top_mass_world] at this
  linarith [this.2]

theorem technicolor_light_top_falsified (T : Prop)
    (hT : T → top_mass_world.consistentWith (Set.Icc (0 : ℝ) 100)) : ¬ T :=
  Measurement.falsifies hT technicolor_light_top_violates

inductive TopQuarkMassTest : Type

noncomputable instance : TestablePrediction TopQuarkMassTest where
  theoreticalBound := Set.Icc 150 200
  measurement := top_mass_world

theorem topQuarkMassTest_consistent :
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) := by
  change top_mass_world.consistentWith (Set.Icc 150 200)
  apply Measurement.consistentWith_Icc
  · simp [top_mass_world]; norm_num
  · simp [top_mass_world]; norm_num

theorem top_quark_long_chain_yukawa_hierarchy_falsifier :
    (top_mass_cms.consistentWith (Set.Icc (172 : ℝ) 173) ∧
     top_mass_atlas.consistentWith (Set.Icc (172 : ℝ) 173)) ∧
    (805 / 10 : ℝ) < (top_mass_world.value : ℝ) -
      (top_mass_world.uncertainty : ℝ) ∧
    (top_mass_world.value : ℝ) / (24622 / 100 : ℝ) ∈
      Set.Icc (69 / 100 : ℝ) (72 / 100) ∧
    ¬ top_mass_world.consistentWith (Set.Icc (0 : ℝ) 100) :=
  ⟨top_mass_cms_atlas_consistent,
   top_heavier_than_w,
   top_yukawa_near_unity,
   technicolor_light_top_violates⟩

theorem top_quark_lhc_combinations_matches_derived :
    2 * Real.sqrt 2 * fermiConstant_GeVm2 * ((top_mass_cms.value : ℝ)) ^ 2 ∈
      Set.Icc (981/1000 : ℝ) (983/1000) ∧
    (top_mass_cms.consistentWith (Set.Icc (172 : ℝ) 173) ∧
     top_mass_atlas.consistentWith (Set.Icc (172 : ℝ) 173)) ∧
    (top_mass_atlas_7_8_tev.consistentWith (Set.Icc (172 : ℝ) 174) ∧
     top_mass_atlas_7_8_tev.consistentWith (Set.Icc (150 : ℝ) 200)) ∧
    (∃ m : ℝ,
      m ∈ top_mass_cms.interval ∧
      m ∈ top_mass_atlas.interval ∧
      m ∈ top_mass_atlas_7_8_tev.interval ∧
      m ∈ top_mass_world.interval) := by
  refine ⟨?_, top_mass_cms_atlas_consistent,
          top_mass_atlas_7_8_tev_consistent, top_mass_all_four_overlap⟩
  unfold fermiConstant_GeVm2
  have h2lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2hi : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from
      (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_le_sqrt (by norm_num)
  simp only [top_mass_cms, Set.mem_Icc]
  push_cast
  constructor <;> linarith

assert_no_sorry top_quark_lhc_combinations_matches_derived

theorem top_quark_yukawa_vev_identity_matches_derived :
    2 * ((top_mass_world.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 ∈
      Set.Icc (982/1000 : ℝ) (983/1000) ∧
    (24622 / 100 : ℚ) = higgs_vev.value ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) := by
  refine ⟨?_, top_yukawa_divisor_locked, topQuarkMassTest_consistent⟩
  simp only [top_mass_world, higgs_vev, Set.mem_Icc]
  norm_num

assert_no_sorry top_quark_yukawa_vev_identity_matches_derived

example :
    2 * ((top_mass_world.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 ∈
      Set.Icc (982/1000 : ℝ) (983/1000) :=
  top_quark_yukawa_vev_identity_matches_derived.1

theorem top_w7_atlas_run1_yukawa_and_consistency_matches_derived :
    2 * Real.sqrt 2 * fermiConstant_GeVm2 * ((top_mass_atlas_7_8_tev.value : ℝ)) ^ 2 ∈
      Set.Icc (983 / 1000 : ℝ) (985 / 1000) ∧
    2 * ((top_mass_atlas_7_8_tev.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 ∈
      Set.Icc (983 / 1000 : ℝ) (985 / 1000) ∧
    (top_mass_atlas_7_8_tev.consistentWith (Set.Icc (172 : ℝ) 174) ∧
     top_mass_atlas_7_8_tev.consistentWith (Set.Icc (150 : ℝ) 200)) ∧
    (∃ m : ℝ,
      m ∈ top_mass_cms.interval ∧
      m ∈ top_mass_atlas.interval ∧
      m ∈ top_mass_atlas_7_8_tev.interval ∧
      m ∈ top_mass_world.interval) := by
  refine ⟨?_, ?_, top_mass_atlas_7_8_tev_consistent, top_mass_all_four_overlap⟩
  · unfold fermiConstant_GeVm2
    have h2lo : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have h2hi : Real.sqrt 2 ≤ 14143 / 10000 := by
      rw [show (14143 / 10000 : ℝ) = Real.sqrt ((14143 / 10000) ^ 2) from
        (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    simp only [top_mass_atlas_7_8_tev, Set.mem_Icc]
    push_cast
    constructor <;> linarith
  · simp only [top_mass_atlas_7_8_tev, higgs_vev, Set.mem_Icc]
    norm_num

assert_no_sorry top_w7_atlas_run1_yukawa_and_consistency_matches_derived
assert_pure_kernel top_w7_atlas_run1_yukawa_and_consistency_matches_derived

theorem top_w7_top_to_higgs_mass_ratio_matches_derived :
    (2 * ((top_mass_world.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2) /
      (4 * ((higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2))) =
      (top_mass_world.value : ℝ) ^ 2 / (higgs_mass_combined.value : ℝ) ^ 2 ∧
    (top_mass_world.value : ℝ) ^ 2 / (higgs_mass_combined.value : ℝ) ^ 2 ∈
      Set.Icc (189 / 100 : ℝ) (191 / 100) ∧
    topYukawaSq_derived ∈ Set.Icc (982 / 1000 : ℝ) (983 / 1000) ∧
    (higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2) ∈
      Set.Icc (129 / 1000 : ℝ) (130 / 1000) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_, ?_, topYukawaSq_derived_mem_band, higgs_quartic_lambda_derived,
          topQuarkMassTest_consistent, higgsMassTest_consistent⟩
  · simp only [top_mass_world, higgs_vev, higgs_mass_combined]
    norm_num
  · simp only [top_mass_world, higgs_mass_combined, Set.mem_Icc]
    norm_num

assert_no_sorry top_w7_top_to_higgs_mass_ratio_matches_derived
assert_pure_kernel top_w7_top_to_higgs_mass_ratio_matches_derived

theorem top_w9_inverse_variance_combination_and_yukawa_spread_matches_derived :
    let m_iv : ℝ :=
      ((top_mass_atlas.value : ℝ) * (top_mass_atlas_7_8_tev.uncertainty : ℝ) ^ 2 +
        (top_mass_atlas_7_8_tev.value : ℝ) * (top_mass_atlas.uncertainty : ℝ) ^ 2) /
        ((top_mass_atlas.uncertainty : ℝ) ^ 2 + (top_mass_atlas_7_8_tev.uncertainty : ℝ) ^ 2)
    m_iv = 1950407 / 11300 ∧
    m_iv ∈ top_mass_cms.interval ∧
    m_iv ∈ top_mass_atlas.interval ∧
    m_iv ∈ top_mass_atlas_7_8_tev.interval ∧
    m_iv ∈ top_mass_world.interval ∧
    |m_iv - (top_mass_world.value : ℝ)| < 4 / 100 ∧
    2 * ((top_mass_atlas_7_8_tev.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 -
      2 * ((top_mass_cms.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 ∈
      Set.Icc (21 / 10000 : ℝ) (22 / 10000) := by
  intro m_iv
  have hm : m_iv = 1950407 / 11300 := by
    dsimp [m_iv]
    simp only [top_mass_atlas, top_mass_atlas_7_8_tev]
    norm_num
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hm]; simp only [Measurement.interval, Set.mem_Icc, top_mass_cms]; constructor <;> norm_num
  · rw [hm]; simp only [Measurement.interval, Set.mem_Icc, top_mass_atlas]; constructor <;> norm_num
  · rw [hm]; simp only [Measurement.interval, Set.mem_Icc, top_mass_atlas_7_8_tev]; constructor <;> norm_num
  · rw [hm]; simp only [Measurement.interval, Set.mem_Icc, top_mass_world]; constructor <;> norm_num
  · rw [hm, abs_lt]; simp only [top_mass_world]; constructor <;> norm_num
  · simp only [top_mass_atlas_7_8_tev, top_mass_cms, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num

theorem top_w9_electroweak_vacuum_beta_lambda_top_dominance_matches_derived :
    let yt2 : ℝ := 2 * ((top_mass_world.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2
    let lam : ℝ := (higgs_mass_combined.value : ℝ) ^ 2 / (2 * (higgs_vev.value : ℝ) ^ 2)
    24 * lam ^ 2 + 12 * lam * yt2 - 6 * yt2 ^ 2 =
      6 * ((higgs_mass_combined.value : ℝ) ^ 4 +
        2 * (higgs_mass_combined.value : ℝ) ^ 2 * (top_mass_world.value : ℝ) ^ 2 -
        4 * (top_mass_world.value : ℝ) ^ 4) / (higgs_vev.value : ℝ) ^ 4 ∧
    24 * lam ^ 2 + 12 * lam * yt2 - 6 * yt2 ^ 2 ∈
      Set.Icc (-387 / 100 : ℝ) (-386 / 100) ∧
    0 < 24 * lam ^ 2 + 12 * lam * (2 * ((80 : ℝ) / (higgs_vev.value : ℝ)) ^ 2) -
      6 * (2 * ((80 : ℝ) / (higgs_vev.value : ℝ)) ^ 2) ^ 2 ∧
    ¬ top_mass_world.consistentWith (Set.Icc (0 : ℝ) 100) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) := by
  intro yt2 lam
  refine ⟨?_, ?_, ?_, technicolor_light_top_violates, topQuarkMassTest_consistent⟩
  · dsimp [yt2, lam]
    simp only [top_mass_world, higgs_vev, higgs_mass_combined]
    norm_num
  · dsimp [yt2, lam]
    simp only [top_mass_world, higgs_vev, higgs_mass_combined, Set.mem_Icc]
    constructor <;> norm_num
  · dsimp [lam]
    simp only [higgs_vev, higgs_mass_combined]
    norm_num

assert_no_sorry top_w9_inverse_variance_combination_and_yukawa_spread_matches_derived
assert_no_sorry top_w9_electroweak_vacuum_beta_lambda_top_dominance_matches_derived
assert_pure_kernel top_w9_inverse_variance_combination_and_yukawa_spread_matches_derived
assert_pure_kernel top_w9_electroweak_vacuum_beta_lambda_top_dominance_matches_derived

example :
    (top_mass_world.value : ℝ) ^ 2 / (higgs_mass_combined.value : ℝ) ^ 2 ∈
      Set.Icc (189 / 100 : ℝ) (191 / 100) :=
  top_w7_top_to_higgs_mass_ratio_matches_derived.2.1

theorem top_s992_cms_only_yukawa_and_stat_syst_quadrature_matches_derived :
    (∀ m_t v : ℝ, 2 * (m_t / v) ^ 2 = 2 * m_t ^ 2 / v ^ 2) ∧
    2 * ((top_mass_cms.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 =
      2 * ((top_mass_atlas.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 ∧
    2 * ((top_mass_cms.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2 ∈
      Set.Icc (981 / 1000 : ℝ) (983 / 1000) ∧
    (14 / 100 : ℝ) ^ 2 + (30 / 100 : ℝ) ^ 2 - (top_mass_cms.uncertainty : ℝ) ^ 2 =
      7 / 10000 ∧
    (25 / 100 : ℝ) ^ 2 + (41 / 100 : ℝ) ^ 2 -
      (top_mass_atlas_7_8_tev.uncertainty : ℝ) ^ 2 = 2 / 10000 ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨fun m_t v => by ring, ?_, ?_, ?_, ?_,
    topQuarkMassTest_consistent, higgsMassTest_consistent⟩
  · simp only [top_mass_cms, top_mass_atlas]
  · simp only [top_mass_cms, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [top_mass_cms]
    norm_num
  · simp only [top_mass_atlas_7_8_tev]
    norm_num

theorem top_s992_top_w_mass_ratio_and_phase_space_suppression_matches_derived :
    (∀ r : ℝ, (1 - r) ^ 2 * (1 + 2 * r) = 1 - 3 * r ^ 2 + 2 * r ^ 3) ∧
    let r_tw : ℝ := ((805 / 10 : ℝ) / (top_mass_world.value : ℝ)) ^ 2
    r_tw ∈ Set.Icc (217 / 1000 : ℝ) (218 / 1000) ∧
    (1 - r_tw) ^ 2 * (1 + 2 * r_tw) ∈ Set.Icc (878 / 1000 : ℝ) (879 / 1000) ∧
    (top_mass_world.value : ℝ) / (805 / 10 : ℝ) ∈
      Set.Icc (214 / 100 : ℝ) (215 / 100) ∧
    (805 / 10 : ℝ) < (top_mass_world.value : ℝ) - top_mass_world.uncertainty ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨fun r => by ring, ?_⟩
  intro r_tw
  refine ⟨?_, ?_, ?_, top_heavier_than_w, topQuarkMassTest_consistent, higgsMassTest_consistent⟩
  · dsimp [r_tw]
    simp only [top_mass_world, Set.mem_Icc]
    constructor <;> norm_num
  · dsimp [r_tw]
    simp only [top_mass_world, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [top_mass_world, Set.mem_Icc]
    constructor <;> norm_num

noncomputable def top_w19_longitudinalHelicityFraction (r : ℝ) : ℝ :=
  1 / (1 + 2 * r)

noncomputable def top_w19_leftHandedHelicityFraction (r : ℝ) : ℝ :=
  2 * r / (1 + 2 * r)

noncomputable def top_w19_topHiggsMassSqDiff (m_t m_H : ℝ) : ℝ :=
  m_t ^ 2 - m_H ^ 2

theorem top_w19_w_boson_helicity_fractions_in_top_decay_matches_derived :
    (∀ r : ℝ, 1 + 2 * r ≠ 0 →
      top_w19_longitudinalHelicityFraction r + top_w19_leftHandedHelicityFraction r = 1) ∧
    (∀ r : ℝ, r ≠ 0 → 1 + 2 * r ≠ 0 →
      top_w19_longitudinalHelicityFraction r / top_w19_leftHandedHelicityFraction r =
        1 / (2 * r)) ∧
    let r_tw : ℝ := ((805 / 10 : ℝ) / (top_mass_world.value : ℝ)) ^ 2
    top_w19_longitudinalHelicityFraction r_tw ∈ Set.Icc (696 / 1000 : ℝ) (697 / 1000) ∧
    top_w19_leftHandedHelicityFraction r_tw ∈ Set.Icc (303 / 1000 : ℝ) (304 / 1000) ∧
    top_w19_leftHandedHelicityFraction r_tw < top_w19_longitudinalHelicityFraction r_tw ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_, ?_, ?_⟩
  · intro r hr
    unfold top_w19_longitudinalHelicityFraction top_w19_leftHandedHelicityFraction
    field_simp
  · intro r hr1 hr2
    unfold top_w19_longitudinalHelicityFraction top_w19_leftHandedHelicityFraction
    field_simp
  · intro r_tw
    refine ⟨?_, ?_, ?_, topQuarkMassTest_consistent, higgsMassTest_consistent⟩
    · dsimp [r_tw]; unfold top_w19_longitudinalHelicityFraction
      simp only [top_mass_world, Set.mem_Icc]; constructor <;> norm_num
    · dsimp [r_tw]; unfold top_w19_leftHandedHelicityFraction
      simp only [top_mass_world, Set.mem_Icc]; constructor <;> norm_num
    · dsimp [r_tw]; unfold top_w19_leftHandedHelicityFraction top_w19_longitudinalHelicityFraction
      simp only [top_mass_world]; norm_num

theorem top_w19_veltman_quadratic_divergence_balance_and_lhc_precision_gain_matches_derived :
    (∀ m_t m_H v : ℝ, v ≠ 0 →
      (2 * (m_t / v) ^ 2 - 4 * (m_H ^ 2 / (2 * v ^ 2))) * v ^ 2 =
        2 * top_w19_topHiggsMassSqDiff m_t m_H) ∧
    top_w19_topHiggsMassSqDiff top_mass_world.value higgs_mass_combined.value =
      140928424 / 10000 ∧
    top_w19_topHiggsMassSqDiff top_mass_world.value higgs_mass_combined.value ∈
      Set.Icc (14092 : ℝ) 14093 ∧
    (top_mass_atlas.uncertainty : ℝ) ^ 2 - (top_mass_cms.uncertainty : ℝ) ^ 2 = 27 / 400 ∧
    (top_mass_atlas_7_8_tev.uncertainty : ℝ) ^ 2 - (top_mass_cms.uncertainty : ℝ) ^ 2 =
      243 / 2000 ∧
    ((top_mass_world.uncertainty : ℝ) ^ 2 < (top_mass_cms.uncertainty : ℝ) ^ 2 ∧
     (top_mass_cms.uncertainty : ℝ) ^ 2 < (top_mass_atlas.uncertainty : ℝ) ^ 2 ∧
     (top_mass_atlas.uncertainty : ℝ) ^ 2 < (top_mass_atlas_7_8_tev.uncertainty : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩,
    topQuarkMassTest_consistent, higgsMassTest_consistent⟩
  · intro m_t m_H v hv
    unfold top_w19_topHiggsMassSqDiff
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    rw [div_pow]
    linear_combination (2 * m_t ^ 2 - 2 * m_H ^ 2) * (div_mul_cancel₀ 1 hv2)
  · unfold top_w19_topHiggsMassSqDiff
    simp only [top_mass_world, higgs_mass_combined]; push_cast; norm_num
  · unfold top_w19_topHiggsMassSqDiff
    simp only [top_mass_world, higgs_mass_combined, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num
  · simp only [top_mass_atlas, top_mass_cms]; norm_num
  · simp only [top_mass_atlas_7_8_tev, top_mass_cms]; norm_num
  · simp only [top_mass_world, top_mass_cms]; norm_num
  · simp only [top_mass_cms, top_mass_atlas]; norm_num
  · simp only [top_mass_atlas, top_mass_atlas_7_8_tev]; norm_num

noncomputable def top_w23_helicityAsymmetry (r : ℝ) : ℝ :=
  (1 - 2 * r) / (1 + 2 * r)

noncomputable def top_w23_oneLoopTopYukawaBetaCoeff (y_t_sq : ℝ) : ℝ :=
  (9 / 2) * y_t_sq

theorem top_w23_helicity_asymmetry_and_w_recoil_kinematics_matches_derived :
    (∀ r : ℝ, 1 + 2 * r ≠ 0 →
      top_w19_longitudinalHelicityFraction r - top_w19_leftHandedHelicityFraction r =
        top_w23_helicityAsymmetry r) ∧
    (∀ r : ℝ, 1 + 2 * r ≠ 0 →
      top_w19_longitudinalHelicityFraction r ^ 2 - top_w19_leftHandedHelicityFraction r ^ 2 =
        top_w23_helicityAsymmetry r) ∧
    (∀ m_t r : ℝ, m_t * (1 + r) / 2 + m_t * (1 - r) / 2 = m_t) ∧
    let r_tw : ℝ := ((805 / 10 : ℝ) / (top_mass_world.value : ℝ)) ^ 2
    top_w23_helicityAsymmetry r_tw ∈ Set.Icc (393 / 1000 : ℝ) (394 / 1000) ∧
    (top_mass_world.value : ℝ) * (1 - r_tw) / 2 ∈ Set.Icc (675 / 10 : ℝ) (676 / 10) ∧
    (top_mass_world.value : ℝ) * (1 + r_tw) / 2 ∈ Set.Icc (1050 / 10 : ℝ) (1051 / 10) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_, ?_, fun m_t r => by ring, ?_⟩
  · intro r hr
    unfold top_w19_longitudinalHelicityFraction top_w19_leftHandedHelicityFraction
      top_w23_helicityAsymmetry
    field_simp
  · intro r hr
    unfold top_w19_longitudinalHelicityFraction top_w19_leftHandedHelicityFraction
      top_w23_helicityAsymmetry
    field_simp
    ring
  · intro r_tw
    refine ⟨?_, ?_, ?_, topQuarkMassTest_consistent, higgsMassTest_consistent⟩
    · dsimp [r_tw]; unfold top_w23_helicityAsymmetry
      simp only [top_mass_world, Set.mem_Icc]; constructor <;> norm_num
    · dsimp [r_tw]; simp only [top_mass_world, Set.mem_Icc]; constructor <;> norm_num
    · dsimp [r_tw]; simp only [top_mass_world, Set.mem_Icc]; constructor <;> norm_num

theorem top_w23_yukawa_anomalous_dimension_and_top_higgs_linear_splitting_matches_derived :
    (∀ m_t v : ℝ, top_w23_oneLoopTopYukawaBetaCoeff (2 * (m_t / v) ^ 2) =
      9 * m_t ^ 2 / v ^ 2) ∧
    (∀ m_t m_H : ℝ, top_w19_topHiggsMassSqDiff m_t m_H = (m_t - m_H) * (m_t + m_H)) ∧
    top_w23_oneLoopTopYukawaBetaCoeff
      (2 * ((top_mass_world.value : ℝ) / (higgs_vev.value : ℝ)) ^ 2) ∈
      Set.Icc (442 / 100 : ℝ) (443 / 100) ∧
    (top_mass_world.value : ℝ) - higgs_mass_combined.value = 4732 / 100 ∧
    (top_mass_world.value : ℝ) + higgs_mass_combined.value = 29782 / 100 ∧
    (top_mass_world.value : ℝ) / higgs_mass_combined.value = 17257 / 12525 ∧
    (top_mass_world.value : ℝ) / higgs_mass_combined.value ∈
      Set.Icc (137 / 100 : ℝ) (138 / 100) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨fun m_t v => by unfold top_w23_oneLoopTopYukawaBetaCoeff; ring,
    fun m_t m_H => by unfold top_w19_topHiggsMassSqDiff; ring,
    ?_, ?_, ?_, ?_, ?_, topQuarkMassTest_consistent, higgsMassTest_consistent⟩
  · unfold top_w23_oneLoopTopYukawaBetaCoeff
    simp only [top_mass_world, higgs_vev, Set.mem_Icc]
    constructor <;> norm_num
  · simp only [top_mass_world, higgs_mass_combined]; push_cast; norm_num
  · simp only [top_mass_world, higgs_mass_combined]; push_cast; norm_num
  · simp only [top_mass_world, higgs_mass_combined]; push_cast; norm_num
  · simp only [top_mass_world, higgs_mass_combined, Set.mem_Icc]
    constructor <;> push_cast <;> norm_num

theorem top_s1006_helicity_product_identity_and_cms_atlas_window_slacks_matches_derived :
    (∀ r : ℝ, 1 + 2 * r ≠ 0 →
      top_w19_longitudinalHelicityFraction r * top_w19_leftHandedHelicityFraction r =
        2 * r / (1 + 2 * r) ^ 2) ∧
    (∀ r : ℝ, 1 + 2 * r ≠ 0 →
      top_w23_helicityAsymmetry r ^ 2 +
        4 * top_w19_longitudinalHelicityFraction r * top_w19_leftHandedHelicityFraction r = 1) ∧
    (top_mass_world.value - top_mass_world.uncertainty) - 170 = 57 / 25 ∧
    175 - (top_mass_world.value + top_mass_world.uncertainty) = 107 / 50 ∧
    (top_mass_cms.value - top_mass_cms.uncertainty) - 170 = 219 / 100 ∧
    175 - (top_mass_cms.value + top_mass_cms.uncertainty) = 43 / 20 ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_, ?_,
          by norm_num [top_mass_world],
          by norm_num [top_mass_world],
          by norm_num [top_mass_cms],
          by norm_num [top_mass_cms],
          topQuarkMassTest_consistent,
          higgsMassTest_consistent⟩
  · intro r hr
    unfold top_w19_longitudinalHelicityFraction top_w19_leftHandedHelicityFraction
    field_simp [hr]
  · intro r hr
    unfold top_w23_helicityAsymmetry top_w19_longitudinalHelicityFraction
      top_w19_leftHandedHelicityFraction
    field_simp [hr]
    ring

theorem top_s1006_atlas_run1_vs_run2_shift_and_top_vev_difference_matches_derived :
    top_mass_atlas_7_8_tev.value - top_mass_atlas.value = 19 / 100 ∧
    top_mass_atlas_7_8_tev.uncertainty - top_mass_atlas.uncertainty = 3 / 50 ∧
    top_mass_world.value - top_mass_cms.value = 1 / 20 ∧
    higgs_vev.value - top_mass_world.value = 1473 / 20 ∧
    higgs_vev.value + top_mass_world.value = 41879 / 100 ∧
    higgs_vev.value ^ 2 - top_mass_world.value ^ 2 =
      (higgs_vev.value - top_mass_world.value) * (higgs_vev.value + top_mass_world.value) ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨by norm_num [top_mass_atlas_7_8_tev, top_mass_atlas],
          by norm_num [top_mass_atlas_7_8_tev, top_mass_atlas],
          by norm_num [top_mass_world, top_mass_cms],
          by norm_num [higgs_vev, top_mass_world],
          by norm_num [higgs_vev, top_mass_world],
          by ring,
          topQuarkMassTest_consistent,
          higgsMassTest_consistent⟩

theorem top_s1010_helicity_ratio_matches_derived :
    (∀ r : ℝ, 1 + 2 * r ≠ 0 → r ≠ 0 →
      top_w19_longitudinalHelicityFraction r / top_w19_leftHandedHelicityFraction r =
        1 / (2 * r)) ∧
    (∀ r : ℝ, 1 + 2 * r ≠ 0 →
      (1 + top_w23_helicityAsymmetry r) * (2 * r) = 1 - top_w23_helicityAsymmetry r) ∧
    ((top_mass_world.value - top_mass_world.uncertainty) - 170) +
      (175 - (top_mass_world.value + top_mass_world.uncertainty)) = 221 / 50 ∧
    ((top_mass_cms.value - top_mass_cms.uncertainty) - 170) +
      (175 - (top_mass_cms.value + top_mass_cms.uncertainty)) = 217 / 50 ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨?_, ?_,
          by norm_num [top_mass_world],
          by norm_num [top_mass_cms],
          topQuarkMassTest_consistent,
          higgsMassTest_consistent⟩
  · intro r hr hr0
    unfold top_w19_longitudinalHelicityFraction top_w19_leftHandedHelicityFraction
    field_simp [hr, hr0]
  · intro r hr
    unfold top_w23_helicityAsymmetry
    field_simp [hr]
    ring

theorem top_s1010_atlas_cms_slacks_matches_derived :
    (top_mass_atlas.value - top_mass_atlas.uncertainty) - 170 = 21 / 10 ∧
    175 - (top_mass_atlas.value + top_mass_atlas.uncertainty) = 103 / 50 ∧
    (top_mass_atlas_7_8_tev.value - top_mass_atlas_7_8_tev.uncertainty) - 170 = 223 / 100 ∧
    175 - (top_mass_atlas_7_8_tev.value + top_mass_atlas_7_8_tev.uncertainty) = 181 / 100 ∧
    top_mass_world.value / higgs_vev.value = 17257 / 24622 ∧
    TestablePrediction.isConsistent (alpha := TopQuarkMassTest) ∧
    TestablePrediction.isConsistent (alpha := HiggsMassTest) := by
  refine ⟨by norm_num [top_mass_atlas],
          by norm_num [top_mass_atlas],
          by norm_num [top_mass_atlas_7_8_tev],
          by norm_num [top_mass_atlas_7_8_tev],
          by norm_num [top_mass_world, higgs_vev],
          topQuarkMassTest_consistent,
          higgsMassTest_consistent⟩

assert_no_sorry top_s992_cms_only_yukawa_and_stat_syst_quadrature_matches_derived
assert_no_sorry top_s992_top_w_mass_ratio_and_phase_space_suppression_matches_derived
assert_no_sorry top_w19_w_boson_helicity_fractions_in_top_decay_matches_derived
assert_no_sorry top_w19_veltman_quadratic_divergence_balance_and_lhc_precision_gain_matches_derived
assert_no_sorry top_w23_helicity_asymmetry_and_w_recoil_kinematics_matches_derived
assert_no_sorry top_w23_yukawa_anomalous_dimension_and_top_higgs_linear_splitting_matches_derived
assert_no_sorry top_s1006_helicity_product_identity_and_cms_atlas_window_slacks_matches_derived
assert_no_sorry top_s1006_atlas_run1_vs_run2_shift_and_top_vev_difference_matches_derived
assert_no_sorry top_s1010_helicity_ratio_matches_derived
assert_no_sorry top_s1010_atlas_cms_slacks_matches_derived
assert_pure_kernel top_s992_cms_only_yukawa_and_stat_syst_quadrature_matches_derived
assert_pure_kernel top_s992_top_w_mass_ratio_and_phase_space_suppression_matches_derived
assert_pure_kernel top_w19_w_boson_helicity_fractions_in_top_decay_matches_derived
assert_pure_kernel top_w19_veltman_quadratic_divergence_balance_and_lhc_precision_gain_matches_derived
assert_pure_kernel top_w23_helicity_asymmetry_and_w_recoil_kinematics_matches_derived
assert_pure_kernel top_w23_yukawa_anomalous_dimension_and_top_higgs_linear_splitting_matches_derived
assert_pure_kernel top_s1006_helicity_product_identity_and_cms_atlas_window_slacks_matches_derived
assert_pure_kernel top_s1006_atlas_run1_vs_run2_shift_and_top_vev_difference_matches_derived
assert_pure_kernel top_s1010_helicity_ratio_matches_derived
assert_pure_kernel top_s1010_atlas_cms_slacks_matches_derived

end PhysProof
