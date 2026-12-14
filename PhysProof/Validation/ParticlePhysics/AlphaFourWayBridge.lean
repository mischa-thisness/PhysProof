import PhysProof.Validation.ParticlePhysics.ElectronGMinus2Test
import PhysProof.Validation.ParticlePhysics.AlphaFromElectronGMinus2
import PhysProof.Validation.ParticlePhysics.LambShiftTest
import PhysProof.Validation.CondensedMatter.CasimirQHETest
import PhysProof.Util.AssertPureKernel

/-! Fine-Structure Constant Four-Way Bridge — Dual-branch 5-loop QED, Rb/Cs recoil, NIST calculable-capacitor QHE and muonium Lamb shift cannot close the 5.49 sigma recoil clash. -/

set_option linter.style.longLine false
namespace PhysProof
namespace AlphaFourWayBridge

open ConditionalCsRecoilQED

def a1_10_ahkn2019 : Measurement where
  experimentName := "Universal tenth-order QED coefficient A1(10), AHKN 2019"
  source := "Aoyama, Kinoshita & Nio, Atoms 7, 28 (2019); quoted in Volkov, Phys. Rev. D 110, 036001 (2024), arXiv:2404.00649"
  doi := "10.3390/atoms7010028"
  year := 2019
  value := 6737 / 1000
  uncertainty := 159 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def a1_10_volkov2024 : Measurement where
  experimentName := "Universal tenth-order QED coefficient A1(10), Volkov 2024"
  source := "Volkov, Phys. Rev. D 110, 036001 (2024), arXiv:2404.00649"
  doi := "10.1103/PhysRevD.110.036001"
  year := 2024
  value := 5891 / 1000
  uncertainty := 61 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def a1_10_setV_ahkn2024 : Measurement where
  experimentName := "Tenth-order QED Set V (no lepton loops) contribution, AHKN 2024 recalculation"
  source := "Aoyama, Hayakawa, Hirayama & Nio, Phys. Rev. D 111, L031902 (2025), arXiv:2412.06473"
  doi := "10.1103/PhysRevD.111.L031902"
  year := 2025
  value := 6800 / 1000
  uncertainty := 128 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def a1_10_leptonLoops_ahkn : Measurement where
  experimentName := "Tenth-order QED contribution of diagrams with lepton loops (Sets I-IV, VI), AHKN"
  source := "Aoyama, Kinoshita & Nio, Atoms 7, 28 (2019); quoted in Volkov, Phys. Rev. D 110, 036001 (2024)"
  doi := "10.3390/atoms7010028"
  year := 2019
  value := -933 / 1000
  uncertainty := 17 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def a2_10_muon : Measurement where
  experimentName := "Tenth-order mass-dependent QED coefficient A2(10)(m_e/m_mu)"
  source := "Aoyama, Hayakawa, Kinoshita & Nio, Phys. Rev. D 91, 033006 (2015), arXiv:1412.8284"
  doi := "10.1103/PhysRevD.91.033006"
  year := 2015
  value := -382 / 100000
  uncertainty := 39 / 100000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha_inv_ae_volkov2024 : Measurement where
  experimentName := "Inverse fine-structure constant alpha^-1 from Fan 2023 a_e + Volkov 2024 5-loop QED"
  source := "Volkov, Phys. Rev. D 110, 036001 (2024) using Fan et al., Phys. Rev. Lett. 130, 071801 (2023)"
  doi := "10.1103/PhysRevD.110.036001"
  year := 2024
  value := 1370359991595 / 10000000000
  uncertainty := 155 / 10000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def alpha_inv_qhe_nist1998 : Measurement where
  experimentName := "Inverse fine-structure constant from NIST calculable capacitor and quantized Hall resistance"
  source := "Jeffery et al., Metrologia 35, 83-96 (1998)"
  doi := "10.1088/0026-1394/35/2/3"
  year := 1998
  value := 1370360037 / 10000000
  uncertainty := 33 / 10000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def muonium_lamb_shift_ohayon2022 : Measurement where
  experimentName := "Muonium n=2 Lamb shift, microwave spectroscopy (PSI Mu-MASS)"
  source := "Ohayon et al., Phys. Rev. Lett. 128, 011802 (2022), arXiv:2108.12891"
  doi := "10.1103/PhysRevLett.128.011802"
  year := 2022
  value := 10472 / 10
  uncertainty := 25 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def muonium_lamb_shift_theory : Measurement where
  experimentName := "Muonium n=2 Lamb shift, bound-state QED theory value"
  source := "Theory value quoted in Ohayon et al., Phys. Rev. Lett. 128, 011802 (2022), Table I"
  doi := "10.1103/PhysRevLett.128.011802"
  year := 2022
  value := 1047284 / 1000
  uncertainty := 2 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def c5AKN2019 : ℚ := a1_10_ahkn2019.value + a2_10_muon.value

def c5Volkov2024 : ℚ := a1_10_volkov2024.value + a2_10_muon.value

def c5AHKN2024 : ℚ := a1_10_setV_ahkn2024.value + a1_10_leptonLoops_ahkn.value + a2_10_muon.value

theorem c5_branch_values :
    c5AKN2019 = 673318 / 100000 ∧
    c5Volkov2024 = 588718 / 100000 ∧
    c5AHKN2024 = 586318 / 100000 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [c5AKN2019, c5Volkov2024, c5AHKN2024, a1_10_ahkn2019, a1_10_volkov2024,
      a1_10_setV_ahkn2024, a1_10_leptonLoops_ahkn, a2_10_muon]

theorem c5_branches_match_alpha_inversion_series :
    (c5AKN2019 : ℝ) = AlphaFromElectronG2.fiveLoopAKN2019 + AlphaFromElectronG2.massDependent10 ∧
    (c5Volkov2024 : ℝ) = AlphaFromElectronG2.fiveLoopVolkov2024 + AlphaFromElectronG2.massDependent10 := by
  simp only [c5AKN2019, c5Volkov2024, a1_10_ahkn2019, a1_10_volkov2024, a2_10_muon,
    AlphaFromElectronG2.fiveLoopAKN2019, AlphaFromElectronG2.fiveLoopVolkov2024,
    AlphaFromElectronG2.massDependent10]
  constructor <;> norm_num

theorem a1_10_ahkn2019_volkov2024_tension_between_4_9_and_5_sigma :
    ((49 : ℚ) / 10) ^ 2 * (a1_10_ahkn2019.uncertainty ^ 2 + a1_10_volkov2024.uncertainty ^ 2) <
      (a1_10_ahkn2019.value - a1_10_volkov2024.value) ^ 2 ∧
    (a1_10_ahkn2019.value - a1_10_volkov2024.value) ^ 2 <
      (5 : ℚ) ^ 2 * (a1_10_ahkn2019.uncertainty ^ 2 + a1_10_volkov2024.uncertainty ^ 2) := by
  constructor <;> norm_num [a1_10_ahkn2019, a1_10_volkov2024]

theorem ahkn2024_setV_fix_agrees_with_volkov2024 :
    a1_10_setV_ahkn2024.value + a1_10_leptonLoops_ahkn.value = 5867 / 1000 ∧
    (a1_10_volkov2024.value - (a1_10_setV_ahkn2024.value + a1_10_leptonLoops_ahkn.value)) ^ 2 <
      ((1 : ℚ) / 4) ^ 2 * (a1_10_setV_ahkn2024.uncertainty ^ 2 +
        a1_10_leptonLoops_ahkn.uncertainty ^ 2 + a1_10_volkov2024.uncertainty ^ 2) := by
  constructor <;> norm_num [a1_10_setV_ahkn2024, a1_10_leptonLoops_ahkn, a1_10_volkov2024]

theorem five_loop_branch_shift_small_against_recoil_gap :
    alpha_inv_ae_akn2019.value - alpha_inv_ae_volkov2024.value = 68 / 10000000000 ∧
    2 * (alpha_inv_ae_akn2019.value - alpha_inv_ae_volkov2024.value) <
      alpha_inv_ae_akn2019.uncertainty ∧
    23 * (alpha_inv_ae_akn2019.value - alpha_inv_ae_volkov2024.value) <
      alpha_inv_rb2020.value - alpha_inv_cs2018.value := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [alpha_inv_ae_akn2019, alpha_inv_ae_volkov2024, alpha_inv_rb2020, alpha_inv_cs2018]

theorem volkov_branch_bracketed_by_recoil_clash :
    (alpha_inv_cs2018.value : ℝ) < alpha_inv_ae_volkov2024.value ∧
    (alpha_inv_ae_volkov2024.value : ℝ) < alpha_inv_rb2020.value ∧
    alpha_inv_cs2018.disjointFrom alpha_inv_ae_volkov2024 ∧
    alpha_inv_ae_volkov2024.disjointFrom alpha_inv_rb2020 ∧
    ((364 : ℚ) / 100) ^ 2 * (alpha_inv_ae_volkov2024.uncertainty ^ 2 + alpha_inv_cs2018.uncertainty ^ 2) <
      (alpha_inv_ae_volkov2024.value - alpha_inv_cs2018.value) ^ 2 ∧
    ((244 : ℚ) / 100) ^ 2 * (alpha_inv_rb2020.uncertainty ^ 2 + alpha_inv_ae_volkov2024.uncertainty ^ 2) <
      (alpha_inv_rb2020.value - alpha_inv_ae_volkov2024.value) ^ 2 := by
  refine ⟨by norm_num [alpha_inv_cs2018, alpha_inv_ae_volkov2024],
    by norm_num [alpha_inv_ae_volkov2024, alpha_inv_rb2020],
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [alpha_inv_cs2018, alpha_inv_ae_volkov2024]),
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [alpha_inv_ae_volkov2024, alpha_inv_rb2020]),
    by norm_num [alpha_inv_ae_volkov2024, alpha_inv_cs2018],
    by norm_num [alpha_inv_rb2020, alpha_inv_ae_volkov2024]⟩

theorem akn_branch_disjoint_from_both_recoils :
    alpha_inv_cs2018.disjointFrom alpha_inv_ae_akn2019 ∧
    alpha_inv_ae_akn2019.disjointFrom alpha_inv_rb2020 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [alpha_inv_cs2018, alpha_inv_ae_akn2019]),
   Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [alpha_inv_ae_akn2019, alpha_inv_rb2020])⟩

theorem no_alpha_linearly_consistent_with_both_recoils (a : ℝ) :
    ¬ (|a - (alpha_inv_cs2018.value : ℝ)| ≤
          (alpha_inv_cs2018.uncertainty : ℝ) + alpha_inv_ae_akn2019.uncertainty ∧
        |a - (alpha_inv_rb2020.value : ℝ)| ≤
          (alpha_inv_rb2020.uncertainty : ℝ) + alpha_inv_ae_akn2019.uncertainty) := by
  rintro ⟨h1, h2⟩
  rw [abs_le] at h1 h2
  simp only [alpha_inv_cs2018, alpha_inv_rb2020, alpha_inv_ae_akn2019] at h1 h2
  push_cast at h1 h2
  linarith [h1.2, h2.1]

theorem five_loop_swap_cannot_reconcile_either_recoil :
    10 * (alpha_inv_ae_akn2019.value - alpha_inv_ae_volkov2024.value) <
      (alpha_inv_ae_volkov2024.value - alpha_inv_cs2018.value) -
        (alpha_inv_ae_volkov2024.uncertainty + alpha_inv_cs2018.uncertainty) ∧
    alpha_inv_ae_akn2019.value - alpha_inv_ae_volkov2024.value <
      (alpha_inv_rb2020.value - alpha_inv_ae_akn2019.value) -
        (alpha_inv_rb2020.uncertainty + alpha_inv_ae_akn2019.uncertainty) := by
  constructor <;>
    norm_num [alpha_inv_ae_akn2019, alpha_inv_ae_volkov2024, alpha_inv_cs2018, alpha_inv_rb2020]

theorem five_loop_branch_resolves_recoil_clash_refuted (T : Prop)
    (hT : T → ∃ a : ℝ, |a - (alpha_inv_cs2018.value : ℝ)| ≤
          (alpha_inv_cs2018.uncertainty : ℝ) + alpha_inv_ae_akn2019.uncertainty ∧
        |a - (alpha_inv_rb2020.value : ℝ)| ≤
          (alpha_inv_rb2020.uncertainty : ℝ) + alpha_inv_ae_akn2019.uncertainty) : ¬ T := by
  intro ht
  obtain ⟨a, ha⟩ := hT ht
  exact no_alpha_linearly_consistent_with_both_recoils a ha

theorem qhe_uncertainty_three_hundred_times_rb :
    alpha_inv_qhe_nist1998.uncertainty = 300 * alpha_inv_rb2020.uncertainty ∧
    alpha_inv_qhe_nist1998.uncertainty / alpha_inv_qhe_nist1998.value ∈
      Set.Icc (24 / 1000000000 : ℚ) (25 / 1000000000) := by
  refine ⟨by norm_num [alpha_inv_qhe_nist1998, alpha_inv_rb2020], ?_⟩
  norm_num [Set.mem_Icc, alpha_inv_qhe_nist1998]

theorem qhe_cannot_arbitrate_recoil_clash :
    alpha_inv_cs2018.value ∈ Set.Icc (alpha_inv_qhe_nist1998.value - 2 * alpha_inv_qhe_nist1998.uncertainty)
      (alpha_inv_qhe_nist1998.value + 2 * alpha_inv_qhe_nist1998.uncertainty) ∧
    alpha_inv_rb2020.value ∈ Set.Icc (alpha_inv_qhe_nist1998.value - 2 * alpha_inv_qhe_nist1998.uncertainty)
      (alpha_inv_qhe_nist1998.value + 2 * alpha_inv_qhe_nist1998.uncertainty) ∧
    20 * (alpha_inv_rb2020.value - alpha_inv_cs2018.value) < alpha_inv_qhe_nist1998.uncertainty := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [Set.mem_Icc, alpha_inv_cs2018, alpha_inv_rb2020, alpha_inv_qhe_nist1998]

theorem qhe_pull_against_ae_between_1_3_and_1_4_sigma :
    ((13 : ℚ) / 10) ^ 2 * (alpha_inv_qhe_nist1998.uncertainty ^ 2 + alpha_inv_ae_akn2019.uncertainty ^ 2) <
      (alpha_inv_qhe_nist1998.value - alpha_inv_ae_akn2019.value) ^ 2 ∧
    (alpha_inv_qhe_nist1998.value - alpha_inv_ae_akn2019.value) ^ 2 <
      ((14 : ℚ) / 10) ^ 2 * (alpha_inv_qhe_nist1998.uncertainty ^ 2 + alpha_inv_ae_akn2019.uncertainty ^ 2) := by
  constructor <;> norm_num [alpha_inv_qhe_nist1998, alpha_inv_ae_akn2019]

theorem codata2018_alias_understates_qhe_uncertainty :
    150 * HistoricalCODATA2018QHEAlias.qhe_alpha_inverse.uncertainty <
      alpha_inv_qhe_nist1998.uncertainty := by
  norm_num [HistoricalCODATA2018QHEAlias.qhe_alpha_inverse, alpha_inv_qhe_nist1998]

inductive QHECalculableCapacitorAlphaTest : Type

noncomputable instance : TestablePrediction QHECalculableCapacitorAlphaTest where
  theoreticalBound := Set.Icc (1370359900 / 10000000 : ℝ) (1370360100 / 10000000)
  measurement := alpha_inv_qhe_nist1998

instance : PriorRegimeOf QHECalculableCapacitorAlphaTest where
  priorRegime := .DirectPriorFree
  priorNote := "NIST-1998 calculable-capacitor + quantized-Hall alpha^-1 = 137.0360037(33) (24 ppb), independent of QED and atom recoil, against the a_e-derived alpha^-1 window +-1e-5; replaces the quarantined CODATA-2018 alias."

theorem qheCalculableCapacitorAlphaTest_consistent :
    TestablePrediction.isConsistent (alpha := QHECalculableCapacitorAlphaTest) := by
  change alpha_inv_qhe_nist1998.consistentWith
    (Set.Icc (1370359900 / 10000000 : ℝ) (1370360100 / 10000000))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [alpha_inv_qhe_nist1998]

theorem ae_branches_inside_qhe_test_window :
    (alpha_inv_ae_akn2019.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := QHECalculableCapacitorAlphaTest) ∧
    (alpha_inv_ae_volkov2024.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := QHECalculableCapacitorAlphaTest) := by
  constructor
  · change (alpha_inv_ae_akn2019.value : ℝ) ∈
      Set.Icc (1370359900 / 10000000 : ℝ) (1370360100 / 10000000)
    norm_num [Set.mem_Icc, alpha_inv_ae_akn2019]
  · change (alpha_inv_ae_volkov2024.value : ℝ) ∈
      Set.Icc (1370359900 / 10000000 : ℝ) (1370360100 / 10000000)
    norm_num [Set.mem_Icc, alpha_inv_ae_volkov2024]

theorem muonium_lamb_theory_inside_measurement :
    (muonium_lamb_shift_theory.value : ℝ) ∈ muonium_lamb_shift_ohayon2022.interval ∧
    (muonium_lamb_shift_theory.value - muonium_lamb_shift_ohayon2022.value) ^ 2 <
      ((1 : ℚ) / 10) ^ 2 * (muonium_lamb_shift_ohayon2022.uncertainty ^ 2 +
        muonium_lamb_shift_theory.uncertainty ^ 2) := by
  constructor
  · rw [Measurement.interval, Set.mem_Icc]
    norm_num [muonium_lamb_shift_theory, muonium_lamb_shift_ohayon2022]
  · norm_num [muonium_lamb_shift_theory, muonium_lamb_shift_ohayon2022]

theorem muonium_lamb_not_hydrogen_lamb :
    muonium_lamb_shift_ohayon2022.disjointFrom lamb_shift_2s_2p ∧
    (16 : ℚ) * (muonium_lamb_shift_ohayon2022.uncertainty ^ 2 + lamb_shift_2s_2p.uncertainty ^ 2) <
      (lamb_shift_2s_2p.value - muonium_lamb_shift_ohayon2022.value) ^ 2 :=
  ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
      (by norm_num [muonium_lamb_shift_ohayon2022, lamb_shift_2s_2p]),
   by norm_num [muonium_lamb_shift_ohayon2022, lamb_shift_2s_2p]⟩

theorem muonium_lamb_inconsistent_with_hydrogen_band :
    ¬ muonium_lamb_shift_ohayon2022.consistentWith (Set.Icc (10578 / 10 : ℝ) (10579 / 10)) := by
  intro h
  have hc := (Measurement.consistentWith_Icc_iff _ _ _).mp h
  norm_num [muonium_lamb_shift_ohayon2022] at hc

theorem muonium_lamb_equals_hydrogen_lamb_refuted (T : Prop)
    (hT : T → muonium_lamb_shift_ohayon2022.consistentWith (Set.Icc (10578 / 10 : ℝ) (10579 / 10))) :
    ¬ T :=
  Measurement.falsifies hT muonium_lamb_inconsistent_with_hydrogen_band

inductive MuoniumLambShiftTest : Type

noncomputable instance : TestablePrediction MuoniumLambShiftTest where
  theoreticalBound := Set.Icc (1043284 / 1000 : ℝ) (1051284 / 1000)
  measurement := muonium_lamb_shift_ohayon2022

instance : PriorRegimeOf MuoniumLambShiftTest where
  priorRegime := .DirectPriorFree
  priorNote := "PSI Mu-MASS 2022 muonium 2S-2P Lamb shift 1047.2(2.5) MHz against bound-state QED 1047.284(2) MHz +- 4 MHz; distinct observable from the Meyer 2000 muonium 1S-2S interval."

theorem muoniumLambShiftTest_consistent :
    TestablePrediction.isConsistent (alpha := MuoniumLambShiftTest) := by
  change muonium_lamb_shift_ohayon2022.consistentWith
    (Set.Icc (1043284 / 1000 : ℝ) (1051284 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [muonium_lamb_shift_ohayon2022]

theorem alpha_four_way_bridge_verdict :
    (∀ a : ℝ, ¬ (|a - (alpha_inv_cs2018.value : ℝ)| ≤
          (alpha_inv_cs2018.uncertainty : ℝ) + alpha_inv_ae_akn2019.uncertainty ∧
        |a - (alpha_inv_rb2020.value : ℝ)| ≤
          (alpha_inv_rb2020.uncertainty : ℝ) + alpha_inv_ae_akn2019.uncertainty)) ∧
    23 * (alpha_inv_ae_akn2019.value - alpha_inv_ae_volkov2024.value) <
      alpha_inv_rb2020.value - alpha_inv_cs2018.value ∧
    20 * (alpha_inv_rb2020.value - alpha_inv_cs2018.value) < alpha_inv_qhe_nist1998.uncertainty ∧
    muonium_lamb_shift_ohayon2022.disjointFrom lamb_shift_2s_2p ∧
    TestablePrediction.isConsistent (alpha := QHECalculableCapacitorAlphaTest) ∧
    TestablePrediction.isConsistent (alpha := MuoniumLambShiftTest) :=
  ⟨no_alpha_linearly_consistent_with_both_recoils,
   five_loop_branch_shift_small_against_recoil_gap.2.2,
   qhe_cannot_arbitrate_recoil_clash.2.2,
   muonium_lamb_not_hydrogen_lamb.1,
   qheCalculableCapacitorAlphaTest_consistent,
   muoniumLambShiftTest_consistent⟩

assert_pure_kernel c5_branch_values
assert_pure_kernel c5_branches_match_alpha_inversion_series
assert_pure_kernel a1_10_ahkn2019_volkov2024_tension_between_4_9_and_5_sigma
assert_pure_kernel ahkn2024_setV_fix_agrees_with_volkov2024
assert_pure_kernel five_loop_branch_shift_small_against_recoil_gap
assert_pure_kernel volkov_branch_bracketed_by_recoil_clash
assert_pure_kernel akn_branch_disjoint_from_both_recoils
assert_pure_kernel no_alpha_linearly_consistent_with_both_recoils
assert_pure_kernel five_loop_swap_cannot_reconcile_either_recoil
assert_pure_kernel five_loop_branch_resolves_recoil_clash_refuted
assert_pure_kernel qhe_uncertainty_three_hundred_times_rb
assert_pure_kernel qhe_cannot_arbitrate_recoil_clash
assert_pure_kernel qhe_pull_against_ae_between_1_3_and_1_4_sigma
assert_pure_kernel codata2018_alias_understates_qhe_uncertainty
assert_pure_kernel qheCalculableCapacitorAlphaTest_consistent
assert_pure_kernel ae_branches_inside_qhe_test_window
assert_pure_kernel muonium_lamb_theory_inside_measurement
assert_pure_kernel muonium_lamb_not_hydrogen_lamb
assert_pure_kernel muonium_lamb_inconsistent_with_hydrogen_band
assert_pure_kernel muonium_lamb_equals_hydrogen_lamb_refuted
assert_pure_kernel muoniumLambShiftTest_consistent
assert_pure_kernel alpha_four_way_bridge_verdict

end AlphaFourWayBridge
end PhysProof
