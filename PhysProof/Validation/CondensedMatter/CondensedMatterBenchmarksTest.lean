import PhysProof.Validation.TestablePrediction
import PhysProof.Physics.CondensedMatter.BCSGapRatio
import PhysProof.Physics.CondensedMatter.JosephsonRelation
import PhysProof.Validation.CondensedMatter.GrapheneQHETest
import PhysProof.Util.AssertPureKernel

/-! Condensed-Matter Benchmarks — Josephson, von Klitzing, BCS — Four condensed-matter benchmarks: the Josephson constant K_J and von Klitzing constant R_K. -/

set_option linter.style.longLine false
namespace PhysProof

def josephson_constant_KJ_2019 : Measurement where
  experimentName := "Josephson constant K_J (2019 SI definition)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022, RMP 97, 025002); BIPM SI Brochure (9th ed., 2019)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 4835978484 / 10000
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := ⟨-2, -1, 2, 1, 0, 0, 0⟩

def von_klitzing_constant_RK_2019 : Measurement where
  experimentName := "von Klitzing constant R_K (2019 SI definition)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022, RMP 97, 025002); BIPM SI Brochure (9th ed., 2019)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 2581280745 / 100000
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := ⟨2, 1, -3, -2, 0, 0, 0⟩

def bcs_ratio_tin : Measurement where
  experimentName := "Energy gap ratio 2Δ(0)/k_B T_c of tin along the C2 axis (ultrasonic attenuation)"
  source := "Bezuglyi, Galkin & Korolyuk, Sov. Phys. JETP 12, 4 (1961)"
  doi := ""
  year := 1961
  value := 35 / 10
  uncertainty := 2 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bcs_ratio_aluminum : Measurement where
  experimentName := "Mean BCS gap ratio 2Δ(0)/k_B T_c of 21 aluminum tunnel junctions (± is the r.m.s. scatter)"
  source := "Blackford & March, Can. J. Phys. 46, 141 (1968)"
  doi := "10.1139/p68-021"
  year := 1968
  value := 353 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem josephson_KJ_value :
    (josephson_constant_KJ_2019.value : ℝ) = 4835978484 / 10000 := by
  simp [josephson_constant_KJ_2019]

theorem von_klitzing_RK_value :
    (von_klitzing_constant_RK_2019.value : ℝ) = 2581280745 / 100000 := by
  simp [von_klitzing_constant_RK_2019]

theorem bcs_ratio_tin_value :
    (bcs_ratio_tin.value : ℝ) = 35 / 10 := by
  simp [bcs_ratio_tin]

theorem bcs_ratio_aluminum_value :
    (bcs_ratio_aluminum.value : ℝ) = 353 / 100 := by
  simp [bcs_ratio_aluminum]

theorem josephson_KJ_positive :
    (0 : ℝ) < (josephson_constant_KJ_2019.value : ℝ) := by
  simp [josephson_constant_KJ_2019]

theorem von_klitzing_RK_positive :
    (0 : ℝ) < (von_klitzing_constant_RK_2019.value : ℝ) := by
  simp [von_klitzing_constant_RK_2019]

theorem bcs_ratio_tin_positive :
    (0 : ℝ) < (bcs_ratio_tin.value : ℝ) := by
  simp [bcs_ratio_tin]

theorem bcs_ratio_aluminum_positive :
    (0 : ℝ) < (bcs_ratio_aluminum.value : ℝ) := by
  simp [bcs_ratio_aluminum]

inductive JosephsonKJTest : Type
inductive VonKlitzingRKTest : Type
inductive BCSRatioTinTest : Type
inductive BCSRatioAluminumTest : Type

noncomputable instance : TestablePrediction JosephsonKJTest where
  theoreticalBound := Set.Icc (4835978483 / 10000) (4835978485 / 10000)
  measurement := josephson_constant_KJ_2019

noncomputable instance : TestablePrediction VonKlitzingRKTest where
  theoreticalBound := Set.Icc (258128074 / 10000) (258128075 / 10000)
  measurement := von_klitzing_constant_RK_2019

noncomputable instance : TestablePrediction BCSRatioTinTest where
  theoreticalBound := Set.Icc (3 : ℝ) 4
  measurement := bcs_ratio_tin

noncomputable instance : TestablePrediction BCSRatioAluminumTest where
  theoreticalBound := Set.Icc (3 : ℝ) 4
  measurement := bcs_ratio_aluminum

theorem josephsonKJTest_consistent :
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) := by
  change josephson_constant_KJ_2019.consistentWith
    (Set.Icc (4835978483 / 10000 : ℝ) (4835978485 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [josephson_constant_KJ_2019] <;> norm_num

theorem vonKlitzingRKTest_consistent :
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) := by
  change von_klitzing_constant_RK_2019.consistentWith
    (Set.Icc (258128074 / 10000 : ℝ) (258128075 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [von_klitzing_constant_RK_2019] <;> norm_num

theorem bcsRatioTinTest_consistent :
    bcs_ratio_tin.consistentWith (Set.Icc (3 : ℝ) 4) := by
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bcs_ratio_tin] <;> norm_num

theorem bcsRatioAluminumTest_consistent :
    bcs_ratio_aluminum.consistentWith (Set.Icc (3 : ℝ) 4) := by
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bcs_ratio_aluminum] <;> norm_num

theorem high_tc_cuprate_strong_coupling_falsified :
    ¬ ∃ (r : ℝ), r ∈ Set.Icc (58 / 10 : ℝ) (62 / 10) ∧
                  r ∈ Set.Icc (3 : ℝ) 4 := by
  rintro ⟨r, ⟨h_cuprate_lo, _⟩, ⟨_, h_bcs_hi⟩⟩
  linarith

theorem cuprate_bcs_band_disjoint :
    Disjoint (Set.Icc (58 / 10 : ℝ) (62 / 10))
             (Set.Icc (3 : ℝ) 4) := by
  rw [Set.disjoint_left]
  rintro r ⟨h_cuprate_lo, _⟩ ⟨_, h_bcs_hi⟩
  linarith

theorem pre2019_KJ_excluded :
    ¬ ((4835978525 / 10000 : ℝ) ∈
         Set.Icc (4835978483 / 10000 : ℝ) (4835978485 / 10000)) := by
  rintro ⟨_, hhi⟩
  linarith

theorem bcs_weak_coupling_band_matches_derived :
    bcsGapRatio ∈ Set.Icc (3 : ℝ) 4 ∧
    (bcs_ratio_tin.value : ℝ) ∈ Set.Icc (3 : ℝ) 4 ∧
    (bcs_ratio_aluminum.value : ℝ) ∈ Set.Icc (3 : ℝ) 4 ∧
    Disjoint (Set.Icc (58 / 10 : ℝ) (62 / 10)) (Set.Icc (3 : ℝ) 4) := by
  refine ⟨?_, ?_, ?_, cuprate_bcs_band_disjoint⟩
  · have h := bcsGapRatio_mem_band
    rw [Set.mem_Icc] at h ⊢
    exact ⟨h.1, by linarith [h.2]⟩
  · rw [bcs_ratio_tin_value]
    constructor <;> norm_num
  · rw [bcs_ratio_aluminum_value]
    constructor <;> norm_num

theorem josephson_KJ_band_matches_derived :
    josephsonConstantGHzPerVolt ∈
      Set.Icc (4835978483 / 10000 : ℝ) (4835978485 / 10000) ∧
    (josephson_constant_KJ_2019.value : ℝ) ∈
      Set.Icc (4835978483 / 10000 : ℝ) (4835978485 / 10000) := by
  constructor
  · unfold josephsonConstantGHzPerVolt
    constructor <;> norm_num
  · constructor <;> simp [josephson_constant_KJ_2019] <;> norm_num

theorem von_klitzing_RK_band_matches_derived :
    ((662607015 * 10 ^ 14 : ℝ) / 1602176634 ^ 2) ∈
      Set.Icc (258128074 / 10000 : ℝ) (258128075 / 10000) ∧
    (von_klitzing_constant_RK_2019.value : ℝ) ∈
      Set.Icc (258128074 / 10000 : ℝ) (258128075 / 10000) := by
  constructor
  · constructor <;> norm_num
  · constructor <;> simp [von_klitzing_constant_RK_2019] <;> norm_num

theorem graphene_plateaus_pin_RK :
    2 * graphene_rxy_nu2.value = von_klitzing_constant_RK_2019.value ∧
    10 * graphene_rxy_nu10.value = von_klitzing_constant_RK_2019.value ∧
    |6 * graphene_rxy_nu6.value - von_klitzing_constant_RK_2019.value| < 3 / 100 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [graphene_rxy_nu2, von_klitzing_constant_RK_2019]; norm_num
  · simp only [graphene_rxy_nu10, von_klitzing_constant_RK_2019]; norm_num
  · simp only [graphene_rxy_nu6, von_klitzing_constant_RK_2019]
    rw [abs_lt]
    constructor <;> norm_num

theorem von_klitzing_RK_literal_is_floor :
    (von_klitzing_constant_RK_2019.value : ℝ) ≤ vonKlitzingConstantOhm ∧
    vonKlitzingConstantOhm < (von_klitzing_constant_RK_2019.value : ℝ) + 1 / 10 ^ 5 := by
  unfold vonKlitzingConstantOhm
  constructor <;> · simp only [von_klitzing_constant_RK_2019]; push_cast; norm_num

theorem josephson_KJ_literal_is_floor :
    (josephson_constant_KJ_2019.value : ℝ) ≤ josephsonConstantGHzPerVolt ∧
    josephsonConstantGHzPerVolt < (josephson_constant_KJ_2019.value : ℝ) + 1 / 10 ^ 4 := by
  unfold josephsonConstantGHzPerVolt
  constructor <;> · simp only [josephson_constant_KJ_2019]; push_cast; norm_num

noncomputable def cmbench_w7_quantumMetrologyProduct : ℝ :=
  josephsonConstantGHzPerVolt ^ 2 * vonKlitzingConstantOhm

noncomputable def cmbench_w7_bcsGapRatioDeviation (m : Measurement) : ℝ :=
  |bcsGapRatio - (m.value : ℝ)|

theorem cmbench_w7_quantum_metrology_triangle_matches_derived :
    cmbench_w7_quantumMetrologyProduct = 4 * 10 ^ 24 / 662607015 ∧
    josephsonConstantGHzPerVolt * fluxQuantumFemtoWeber = 10 ^ 6 ∧
    josephsonConstantGHzPerVolt ∈
      TestablePrediction.theoreticalBound (alpha := JosephsonKJTest) ∧
    vonKlitzingConstantOhm ∈
      TestablePrediction.theoreticalBound (alpha := VonKlitzingRKTest) ∧
    ((von_klitzing_constant_RK_2019.value : ℝ) ≤ vonKlitzingConstantOhm ∧
      vonKlitzingConstantOhm < (von_klitzing_constant_RK_2019.value : ℝ) + 1 / 10 ^ 5) ∧
    ((josephson_constant_KJ_2019.value : ℝ) ≤ josephsonConstantGHzPerVolt ∧
      josephsonConstantGHzPerVolt < (josephson_constant_KJ_2019.value : ℝ) + 1 / 10 ^ 4) ∧
    2 * graphene_rxy_nu2.value = von_klitzing_constant_RK_2019.value ∧
    10 * graphene_rxy_nu10.value = von_klitzing_constant_RK_2019.value ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) ∧
    (4835978525 / 10000 : ℝ) ∉
      TestablePrediction.theoreticalBound (alpha := JosephsonKJTest) := by
  refine ⟨josephsonConstant_sq_mul_vonKlitzing,
    josephsonConstant_mul_fluxQuantum,
    josephson_KJ_band_matches_derived.1,
    ?_,
    von_klitzing_RK_literal_is_floor,
    josephson_KJ_literal_is_floor,
    graphene_plateaus_pin_RK.1,
    graphene_plateaus_pin_RK.2.1,
    josephsonKJTest_consistent,
    vonKlitzingRKTest_consistent,
    pre2019_KJ_excluded⟩
  change vonKlitzingConstantOhm ∈ Set.Icc (258128074 / 10000 : ℝ) (258128075 / 10000)
  unfold vonKlitzingConstantOhm
  exact von_klitzing_RK_band_matches_derived.1

theorem cmbench_w7_bcs_tin_al_precise_enclosure_matches_derived :
    bcsGapRatio * Real.exp Real.eulerMascheroniConstant = 2 * Real.pi ∧
    bcsGapRatio ∈ Set.Icc (352 / 100 : ℝ) (354 / 100) ∧
    bcsGapRatio ∈ bcs_ratio_tin.interval ∧
    bcsGapRatio ∈ bcs_ratio_aluminum.interval ∧
    cmbench_w7_bcsGapRatioDeviation bcs_ratio_tin ≤ 4 / 100 ∧
    cmbench_w7_bcsGapRatioDeviation bcs_ratio_aluminum ≤ 1 / 100 ∧
    TestablePrediction.isConsistent (alpha := BCSRatioTinTest) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioAluminumTest) ∧
    Disjoint (Set.Icc (58 / 10 : ℝ) (62 / 10))
             (TestablePrediction.theoreticalBound (alpha := BCSRatioTinTest)) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  refine ⟨bcsGapRatio_mul_exp_eulerMascheroni, bcsGapRatio_mem_precise_band,
    ?_, ?_, ?_, ?_, bcsRatioTinTest_consistent, bcsRatioAluminumTest_consistent,
    cuprate_bcs_band_disjoint⟩
  · simp only [Measurement.interval, bcs_ratio_tin, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hbcs.1, hbcs.2]
  · simp only [Measurement.interval, bcs_ratio_aluminum, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hbcs.1, hbcs.2]
  · unfold cmbench_w7_bcsGapRatioDeviation
    simp only [bcs_ratio_tin]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hbcs.1, hbcs.2]
  · unfold cmbench_w7_bcsGapRatioDeviation
    simp only [bcs_ratio_aluminum]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hbcs.1, hbcs.2]

example : bcsGapRatio ∈ bcs_ratio_tin.interval :=
  cmbench_w7_bcs_tin_al_precise_enclosure_matches_derived.2.2.1

example : cmbench_w7_quantumMetrologyProduct = 4 * 10 ^ 24 / 662607015 :=
  cmbench_w7_quantum_metrology_triangle_matches_derived.1

noncomputable def cmbench_w12_elementaryConductanceQuantum_S : ℝ :=
  2 / vonKlitzingConstantOhm

noncomputable def cmbench_w12_bcsSingleQuasiparticleRatio : ℝ :=
  bcsGapRatio / 2

theorem cmbench_w12_conductance_quantum_and_si_duality_matches_derived :
    cmbench_w12_elementaryConductanceQuantum_S * vonKlitzingConstantOhm = 2 ∧
    cmbench_w12_elementaryConductanceQuantum_S =
      (2 * 1602176634 ^ 2 : ℝ) / (662607015 * 10 ^ 14) ∧
    cmbench_w12_elementaryConductanceQuantum_S ∈
      Set.Icc (774809 / 10 ^ 10 : ℝ) (774810 / 10 ^ 10) ∧
    josephsonConstantGHzPerVolt / vonKlitzingConstantOhm ∈
      Set.Icc (187348 / 10000 : ℝ) (187349 / 10000) ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) ∧
    (4835978525 / 10000 : ℝ) ∉
      TestablePrediction.theoreticalBound (alpha := JosephsonKJTest) := by
  refine ⟨?_, ?_, ?_, ?_, josephsonKJTest_consistent, vonKlitzingRKTest_consistent,
    pre2019_KJ_excluded⟩
  · unfold cmbench_w12_elementaryConductanceQuantum_S vonKlitzingConstantOhm
    norm_num
  · unfold cmbench_w12_elementaryConductanceQuantum_S vonKlitzingConstantOhm
    norm_num
  · unfold cmbench_w12_elementaryConductanceQuantum_S vonKlitzingConstantOhm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · unfold josephsonConstantGHzPerVolt vonKlitzingConstantOhm
    rw [Set.mem_Icc]
    constructor <;> norm_num

theorem cmbench_w12_bcs_quasiparticle_ratio_matches_derived :
    2 * cmbench_w12_bcsSingleQuasiparticleRatio = bcsGapRatio ∧
    cmbench_w12_bcsSingleQuasiparticleRatio * Real.exp Real.eulerMascheroniConstant = Real.pi ∧
    cmbench_w12_bcsSingleQuasiparticleRatio ∈ Set.Icc (176 / 100 : ℝ) (177 / 100) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioTinTest) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioAluminumTest) := by
  have hmul := bcsGapRatio_mul_exp_eulerMascheroni
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  refine ⟨?_, ?_, ?_, bcsRatioTinTest_consistent, bcsRatioAluminumTest_consistent⟩
  · unfold cmbench_w12_bcsSingleQuasiparticleRatio
    ring
  · unfold cmbench_w12_bcsSingleQuasiparticleRatio
    linarith [hmul]
  · unfold cmbench_w12_bcsSingleQuasiparticleRatio
    rw [Set.mem_Icc]
    constructor <;> linarith [hbcs.1, hbcs.2]

theorem cmbench_w15_si_charge_reconstruction_and_graphene_ratios_matches_derived :
    josephsonConstantGHzPerVolt * vonKlitzingConstantOhm = 2 * 10 ^ 19 / 1602176634 ∧
    cmbench_w12_elementaryConductanceQuantum_S / josephsonConstantGHzPerVolt =
      1602176634 / 10 ^ 19 ∧
    cmbench_w12_elementaryConductanceQuantum_S * fluxQuantumFemtoWeber =
      1602176634 / 10 ^ 13 ∧
    graphene_rxy_nu2.value / graphene_rxy_nu10.value = 5 ∧
    |6 * graphene_rxy_nu6.value - von_klitzing_constant_RK_2019.value| < 3 / 100 ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) := by
  refine ⟨?_, ?_, ?_, ?_, graphene_plateaus_pin_RK.2.2,
    josephsonKJTest_consistent, vonKlitzingRKTest_consistent⟩
  · unfold josephsonConstantGHzPerVolt vonKlitzingConstantOhm
    norm_num
  · unfold cmbench_w12_elementaryConductanceQuantum_S vonKlitzingConstantOhm
      josephsonConstantGHzPerVolt
    norm_num
  · unfold cmbench_w12_elementaryConductanceQuantum_S vonKlitzingConstantOhm
      fluxQuantumFemtoWeber
    norm_num
  · simp only [graphene_rxy_nu2, graphene_rxy_nu10]
    norm_num

noncomputable def cmbench_w20_planckConstantFromMetrology_Js : ℝ :=
  4 / (cmbench_w7_quantumMetrologyProduct * 10 ^ 18)

theorem cmbench_w20_planck_constant_reconstruction_and_klitzing_channel_ladder_matches_derived :
    cmbench_w20_planckConstantFromMetrology_Js = 662607015 / 10 ^ 42 ∧
    (fluxQuantumFemtoWeber / 10 ^ 15) *
      (cmbench_w12_elementaryConductanceQuantum_S / (josephsonConstantGHzPerVolt * 10 ^ 9)) =
      cmbench_w20_planckConstantFromMetrology_Js / 2 ∧
    5 * (graphene_rxy_nu10.value : ℝ) = (graphene_rxy_nu2.value : ℝ) ∧
    vonKlitzingConstantOhm - 2 * (graphene_rxy_nu2.value : ℝ) ∈
      Set.Icc (0 : ℝ) (1 / 10 ^ 5) ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) := by
  have hrk := von_klitzing_RK_literal_is_floor
  refine ⟨?_, ?_, ?_, ?_, josephsonKJTest_consistent, vonKlitzingRKTest_consistent⟩
  · unfold cmbench_w20_planckConstantFromMetrology_Js cmbench_w7_quantumMetrologyProduct
      josephsonConstantGHzPerVolt vonKlitzingConstantOhm
    norm_num
  · unfold cmbench_w20_planckConstantFromMetrology_Js cmbench_w7_quantumMetrologyProduct
      cmbench_w12_elementaryConductanceQuantum_S josephsonConstantGHzPerVolt
      vonKlitzingConstantOhm fluxQuantumFemtoWeber
    norm_num
  · simp [graphene_rxy_nu10, graphene_rxy_nu2]; norm_num
  · simp only [graphene_rxy_nu2, von_klitzing_constant_RK_2019, Set.mem_Icc] at hrk ⊢
    push_cast at hrk ⊢
    exact ⟨by linarith [hrk.1], by linarith [hrk.2]⟩

noncomputable def cmbench_w24_singleChannelConductanceQuantum_S : ℝ :=
  1 / vonKlitzingConstantOhm

noncomputable def cmbench_w24_bcsSquaredGapRatio : ℝ :=
  bcsGapRatio ^ 2

theorem cmbench_w24_single_channel_conductance_and_metrology_flux_ratio_matches_derived :
    cmbench_w12_elementaryConductanceQuantum_S =
      2 * cmbench_w24_singleChannelConductanceQuantum_S ∧
    cmbench_w24_singleChannelConductanceQuantum_S * vonKlitzingConstantOhm = 1 ∧
    cmbench_w24_singleChannelConductanceQuantum_S * vonKlitzingConstantOhm *
      (fluxQuantumFemtoWeber * josephsonConstantGHzPerVolt / 10 ^ 6) = 1 ∧
    cmbench_w24_singleChannelConductanceQuantum_S ∈
      Set.Icc (38740 / 10 ^ 9 : ℝ) (38741 / 10 ^ 9) ∧
    (graphene_rxy_nu10.value : ℝ) / (graphene_rxy_nu2.value : ℝ) = 1 / 5 ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, josephsonKJTest_consistent, vonKlitzingRKTest_consistent⟩
  · unfold cmbench_w12_elementaryConductanceQuantum_S cmbench_w24_singleChannelConductanceQuantum_S
    ring
  · unfold cmbench_w24_singleChannelConductanceQuantum_S vonKlitzingConstantOhm
    norm_num
  · unfold cmbench_w24_singleChannelConductanceQuantum_S vonKlitzingConstantOhm
      fluxQuantumFemtoWeber josephsonConstantGHzPerVolt
    norm_num
  · unfold cmbench_w24_singleChannelConductanceQuantum_S vonKlitzingConstantOhm
    rw [Set.mem_Icc]
    constructor <;> norm_num
  · simp [graphene_rxy_nu10, graphene_rxy_nu2]; norm_num

theorem cmbench_w24_bcs_squared_gap_ratio_matches_derived :
    cmbench_w24_bcsSquaredGapRatio = 4 * cmbench_w12_bcsSingleQuasiparticleRatio ^ 2 ∧
    cmbench_w24_bcsSquaredGapRatio ∈ Set.Icc (1239 / 100 : ℝ) (1254 / 100) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioTinTest) ∧
    TestablePrediction.isConsistent (alpha := BCSRatioAluminumTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  refine ⟨?_, ?_, bcsRatioTinTest_consistent, bcsRatioAluminumTest_consistent⟩
  · unfold cmbench_w24_bcsSquaredGapRatio cmbench_w12_bcsSingleQuasiparticleRatio
    ring
  · unfold cmbench_w24_bcsSquaredGapRatio
    rw [Set.mem_Icc]
    constructor <;> nlinarith [hbcs.1, hbcs.2]

example : cmbench_w12_elementaryConductanceQuantum_S * vonKlitzingConstantOhm = 2 :=
  cmbench_w12_conductance_quantum_and_si_duality_matches_derived.1

example : 2 * cmbench_w12_bcsSingleQuasiparticleRatio = bcsGapRatio :=
  cmbench_w12_bcs_quasiparticle_ratio_matches_derived.1

example : cmbench_w20_planckConstantFromMetrology_Js = 662607015 / 10 ^ 42 :=
  cmbench_w20_planck_constant_reconstruction_and_klitzing_channel_ladder_matches_derived.1

noncomputable def cmbench_w28_grapheneChannelConductance_S (N : ℕ) : ℝ :=
  (4 * (N : ℝ) + 2) * cmbench_w24_singleChannelConductanceQuantum_S

theorem cmbench_w28_graphene_channel_conductance_and_metrology_reciprocity_matches_derived :
    (∀ N : ℕ,
      cmbench_w28_grapheneChannelConductance_S N =
        (2 * (N : ℝ) + 1) * cmbench_w12_elementaryConductanceQuantum_S ∧
      cmbench_w28_grapheneChannelConductance_S N * vonKlitzingConstantOhm =
        4 * (N : ℝ) + 2) ∧
    cmbench_w28_grapheneChannelConductance_S 0 =
      cmbench_w12_elementaryConductanceQuantum_S ∧
    cmbench_w28_grapheneChannelConductance_S 2 =
      5 * cmbench_w12_elementaryConductanceQuantum_S ∧
    cmbench_w28_grapheneChannelConductance_S 2 /
      cmbench_w28_grapheneChannelConductance_S 0 =
      (graphene_rxy_nu2.value : ℝ) / (graphene_rxy_nu10.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) := by
  have hrk : vonKlitzingConstantOhm ≠ 0 := by
    unfold vonKlitzingConstantOhm; norm_num
  refine ⟨?_, ?_, ?_, ?_, josephsonKJTest_consistent, vonKlitzingRKTest_consistent⟩
  · intro N
    unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w24_singleChannelConductanceQuantum_S
      cmbench_w12_elementaryConductanceQuantum_S
    refine ⟨by ring, ?_⟩
    field_simp [hrk]
  · unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w24_singleChannelConductanceQuantum_S
      cmbench_w12_elementaryConductanceQuantum_S
    push_cast
    ring
  · unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w24_singleChannelConductanceQuantum_S
      cmbench_w12_elementaryConductanceQuantum_S
    push_cast
    ring
  · unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w24_singleChannelConductanceQuantum_S vonKlitzingConstantOhm
    simp only [graphene_rxy_nu2, graphene_rxy_nu10]
    norm_num

theorem cmbench_w32_dirac_ratio_matches_derived :
    (∀ N : ℕ,
      cmbench_w28_grapheneChannelConductance_S N /
        cmbench_w12_elementaryConductanceQuantum_S = 2 * (N : ℝ) + 1 ∧
      cmbench_w28_grapheneChannelConductance_S N /
        cmbench_w24_singleChannelConductanceQuantum_S = 4 * (N : ℝ) + 2) ∧
    cmbench_w28_grapheneChannelConductance_S 0 /
      cmbench_w28_grapheneChannelConductance_S 1 = 1 / 3 ∧
    cmbench_w28_grapheneChannelConductance_S 1 /
      cmbench_w28_grapheneChannelConductance_S 2 = 3 / 5 ∧
    TestablePrediction.isConsistent (alpha := JosephsonKJTest) ∧
    TestablePrediction.isConsistent (alpha := VonKlitzingRKTest) := by
  have hrk : vonKlitzingConstantOhm ≠ 0 := by
    unfold vonKlitzingConstantOhm; norm_num
  refine ⟨?_, ?_, ?_, josephsonKJTest_consistent, vonKlitzingRKTest_consistent⟩
  · intro N
    unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w12_elementaryConductanceQuantum_S
      cmbench_w24_singleChannelConductanceQuantum_S
    refine ⟨?_, ?_⟩
    · field_simp [hrk]
      ring
    · field_simp [hrk]
  · unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w24_singleChannelConductanceQuantum_S vonKlitzingConstantOhm
    norm_num
  · unfold cmbench_w28_grapheneChannelConductance_S
      cmbench_w24_singleChannelConductanceQuantum_S vonKlitzingConstantOhm
    norm_num

assert_pure_kernel bcs_weak_coupling_band_matches_derived
assert_pure_kernel josephson_KJ_band_matches_derived
assert_pure_kernel von_klitzing_RK_band_matches_derived
assert_pure_kernel cmbench_w7_quantum_metrology_triangle_matches_derived
assert_pure_kernel cmbench_w7_bcs_tin_al_precise_enclosure_matches_derived
assert_pure_kernel cmbench_w12_conductance_quantum_and_si_duality_matches_derived
assert_pure_kernel cmbench_w12_bcs_quasiparticle_ratio_matches_derived
assert_pure_kernel cmbench_w15_si_charge_reconstruction_and_graphene_ratios_matches_derived
assert_pure_kernel cmbench_w20_planck_constant_reconstruction_and_klitzing_channel_ladder_matches_derived
assert_pure_kernel cmbench_w24_single_channel_conductance_and_metrology_flux_ratio_matches_derived
assert_pure_kernel cmbench_w24_bcs_squared_gap_ratio_matches_derived
assert_pure_kernel cmbench_w28_graphene_channel_conductance_and_metrology_reciprocity_matches_derived
assert_pure_kernel cmbench_w32_dirac_ratio_matches_derived

end PhysProof
