import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Physics.CondensedMatter.BCSGapRatio

/-! Superconductor BCS Validation — BCS gap ratio and critical temperatures — quantum macroscopic coherence. -/

set_option linter.style.longLine false
namespace PhysProof

def bcs_gap_ratio : Measurement where
  experimentName := "BCS gap ratio 2Delta/kT_c (conventional)"
  source := "Townsend & Sutton, Phys. Rev. 128, 591 (1962)"
  doi := "10.1103/PhysRev.128.591"
  year := 1962
  value := 353 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def london_penetration_al : Measurement where
  experimentName := "London penetration depth (aluminum)"
  source := "Tinkham, Introduction to Superconductivity, 2nd ed. (Dover, 2004), ISBN 978-0486435039"
  doi := ""
  year := 2004
  value := 50
  uncertainty := 5
  uncertainty_nonneg := by norm_num
  dimension := Dimension.length_

def nb_critical_temp : Measurement where
  experimentName := "Niobium critical temperature T_c"
  source := "PDG/CRC Handbook"
  doi := ""
  year := 2024
  value := 925 / 100
  uncertainty := 2 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def ybco_critical_temp : Measurement where
  experimentName := "YBCO critical temperature T_c"
  source := "Wu et al., PRL 58, 908 (1987)"
  doi := "10.1103/PhysRevLett.58.908"
  year := 1987
  value := 92
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem bcs_gap_ratio_consistent :
    bcs_gap_ratio.consistentWith (Set.Icc (350/100 : ℝ) (356/100)) := by
  apply Measurement.consistentWith_Icc
  · simp [bcs_gap_ratio]; norm_num
  · simp [bcs_gap_ratio]; norm_num

theorem bcs_gap_ratio_near_universal :
    (bcs_gap_ratio.value : ℝ) ∈ Set.Icc (350/100 : ℝ) (356/100) := by
  simp [bcs_gap_ratio]; norm_num

theorem bcs_gap_ratio_matches_derived :
    bcsGapRatio ∈ Set.Icc ((3 : ℝ)) ((252 : ℝ) / 65) ∧
    Set.Icc (350 / 100 : ℝ) (356 / 100) ⊆ Set.Icc ((3 : ℝ)) ((252 : ℝ) / 65) ∧
    (bcs_gap_ratio.value : ℝ) ∈ Set.Icc ((3 : ℝ)) ((252 : ℝ) / 65) := by
  refine ⟨bcsGapRatio_mem_band, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · have h := bcs_gap_ratio_near_universal
    rw [Set.mem_Icc] at h ⊢
    exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem bcs_gap_ratio_prediction_mem_measurement :
    bcsGapRatio ∈ bcs_gap_ratio.interval := by
  have h := bcsGapRatio_mem_precise_band
  norm_num [Measurement.interval, bcs_gap_ratio, Set.mem_Icc] at *
  constructor <;> linarith [h.1, h.2]

theorem bcs_gap_ratio_prediction_error :
    |bcsGapRatio - (bcs_gap_ratio.value : ℝ)| ≤ (1 / 100 : ℝ) := by
  have h := bcsGapRatio_mem_precise_band
  rw [abs_le]
  norm_num [bcs_gap_ratio] at *
  constructor <;> linarith [h.1, h.2]

theorem bcs_gap_ratio_shifted_prediction_rejected :
    bcsGapRatio + (1 / 10 : ℝ) ∉ bcs_gap_ratio.interval := by
  intro h
  have hlo := bcsGapRatio_mem_precise_band.1
  norm_num [Measurement.interval, bcs_gap_ratio, Set.mem_Icc] at h
  linarith [h.2]

assert_pure_kernel bcs_gap_ratio_prediction_mem_measurement
assert_pure_kernel bcs_gap_ratio_prediction_error
assert_pure_kernel bcs_gap_ratio_shifted_prediction_rejected

example : |bcsGapRatio - (353 / 100 : ℝ)| ≤ (1 / 100 : ℝ) := by
  simpa [bcs_gap_ratio] using bcs_gap_ratio_prediction_error

theorem london_penetration_al_consistent :
    london_penetration_al.consistentWith (Set.Icc (30 : ℝ) 70) := by
  apply Measurement.consistentWith_Icc
  · simp [london_penetration_al]; norm_num
  · simp [london_penetration_al]; norm_num

theorem nb_is_conventional :
    nb_critical_temp.consistentWith (Set.Icc (9 : ℝ) 10) := by
  apply Measurement.consistentWith_Icc
  · simp [nb_critical_temp]; norm_num
  · simp [nb_critical_temp]; norm_num

theorem ybco_above_nitrogen :
    (ybco_critical_temp.value : ℝ) - ybco_critical_temp.uncertainty > 77 := by
  simp [ybco_critical_temp]; norm_num

theorem ybco_critical_temp_consistent :
    ybco_critical_temp.consistentWith (Set.Icc (85 : ℝ) 100) := by
  apply Measurement.consistentWith_Icc
  · simp [ybco_critical_temp]; norm_num
  · simp [ybco_critical_temp]; norm_num

theorem ybco_exceeds_bcs_limit_violates :
    ¬ (ybco_critical_temp.consistentWith (Set.Icc (0 : ℝ) 40)) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff ybco_critical_temp 0 40).mp hc
  simp [ybco_critical_temp] at this
  linarith

theorem ybco_exceeds_bcs_limit_falsified (T : Prop)
    (hT : T → ybco_critical_temp.consistentWith (Set.Icc (0 : ℝ) 40)) : ¬ T :=
  Measurement.falsifies hT ybco_exceeds_bcs_limit_violates

theorem high_tc_low_tc_disjoint : nb_critical_temp.disjointFrom ybco_critical_temp :=
  Measurement.disjointFrom_of_upper_lt_lower nb_critical_temp ybco_critical_temp
    (by simp [nb_critical_temp, ybco_critical_temp]; norm_num)

inductive BCSGapRatioTest : Type

noncomputable instance : TestablePrediction BCSGapRatioTest where
  theoreticalBound := Set.Icc (350/100 : ℝ) (356/100)
  measurement := bcs_gap_ratio

theorem bcsGapRatioTest_consistent :
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) := by
  change bcs_gap_ratio.consistentWith (Set.Icc (350/100 : ℝ) (356/100))
  apply Measurement.consistentWith_Icc
  · simp [bcs_gap_ratio]; norm_num
  · simp [bcs_gap_ratio]; norm_num

inductive NbCriticalTempTest : Type

noncomputable instance : TestablePrediction NbCriticalTempTest where
  theoreticalBound := Set.Icc (9 : ℝ) 10
  measurement := nb_critical_temp

theorem nbCriticalTempTest_consistent :
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) :=
  nb_is_conventional

inductive LondonPenetrationAlTest : Type

noncomputable instance : TestablePrediction LondonPenetrationAlTest where
  theoreticalBound := Set.Icc (30 : ℝ) 70
  measurement := london_penetration_al

theorem londonPenetrationAlTest_consistent :
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) :=
  london_penetration_al_consistent

inductive YBCOCriticalTempTest : Type

noncomputable instance : TestablePrediction YBCOCriticalTempTest where
  theoreticalBound := Set.Icc (85 : ℝ) 100
  measurement := ybco_critical_temp

theorem ybcoCriticalTempTest_consistent :
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) :=
  ybco_critical_temp_consistent

theorem superconductor_long_chain_bcs_vs_cuprate :
    bcs_gap_ratio.consistentWith (Set.Icc (350/100 : ℝ) (356/100)) ∧
    nb_critical_temp.consistentWith (Set.Icc (9 : ℝ) 10) ∧
    (ybco_critical_temp.value : ℝ) -
      (ybco_critical_temp.uncertainty : ℝ) > 77 ∧
    nb_critical_temp.disjointFrom ybco_critical_temp ∧
    ¬ ybco_critical_temp.consistentWith (Set.Icc (0 : ℝ) 40) :=
  ⟨bcs_gap_ratio_consistent,
   nb_is_conventional,
   ybco_above_nitrogen,
   high_tc_low_tc_disjoint,
   ybco_exceeds_bcs_limit_violates⟩

noncomputable def sc_val_bcsDoubleGap_K (Tc : ℝ) : ℝ :=
  bcsGapRatio * Tc

theorem sc_val_bcs_precise_enclosure_matches_derived :
    bcsGapRatio ∈ Set.Icc (352 / 100 : ℝ) (354 / 100) ∧
    bcsGapRatio ∈ bcs_gap_ratio.interval ∧
    |bcsGapRatio - (bcs_gap_ratio.value : ℝ)| ≤ (1 / 100 : ℝ) ∧
    bcsGapRatio + (1 / 10 : ℝ) ∉ bcs_gap_ratio.interval ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) :=
  ⟨bcsGapRatio_mem_precise_band,
   bcs_gap_ratio_prediction_mem_measurement,
   bcs_gap_ratio_prediction_error,
   bcs_gap_ratio_shifted_prediction_rejected,
   bcsGapRatioTest_consistent⟩

theorem sc_val_nb_ybco_gap_scale_matches_derived :
    (∀ Tc ∈ nb_critical_temp.interval,
      sc_val_bcsDoubleGap_K Tc ∈ Set.Icc (32 : ℝ) 34) ∧
    nb_critical_temp.disjointFrom ybco_critical_temp ∧
    ¬ ybco_critical_temp.consistentWith (Set.Icc (0 : ℝ) 40) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  refine ⟨?_, high_tc_low_tc_disjoint, ybco_exceeds_bcs_limit_violates,
    nbCriticalTempTest_consistent, ybcoCriticalTempTest_consistent,
    londonPenetrationAlTest_consistent⟩
  intro Tc hTc
  simp only [Measurement.interval, nb_critical_temp, sc_val_bcsDoubleGap_K,
    Set.mem_Icc] at hTc ⊢
  push_cast at hTc
  constructor <;> nlinarith [hbcs.1, hbcs.2, hTc.1, hTc.2]

example : bcsGapRatio ∈ bcs_gap_ratio.interval :=
  sc_val_bcs_precise_enclosure_matches_derived.2.1

example : sc_val_bcsDoubleGap_K (nb_critical_temp.value : ℝ) ∈ Set.Icc (32 : ℝ) 34 := by
  apply sc_val_nb_ybco_gap_scale_matches_derived.1
  exact Measurement.value_mem_interval nb_critical_temp

noncomputable def sc_w7_bcsSingleGapRatio : ℝ :=
  bcsGapRatio / 2

noncomputable def sc_w7_bcsSingleGap_K (Tc : ℝ) : ℝ :=
  sc_w7_bcsSingleGapRatio * Tc

noncomputable def sc_w7_londonInverseSq_nm2 (lambda_nm : ℝ) : ℝ :=
  1 / lambda_nm ^ 2

theorem sc_w7_bcs_single_gap_and_euler_identity_matches_derived :
    sc_w7_bcsSingleGapRatio * Real.exp Real.eulerMascheroniConstant = Real.pi ∧
    (∀ Tc : ℝ, 2 * sc_w7_bcsSingleGap_K Tc = sc_val_bcsDoubleGap_K Tc) ∧
    sc_w7_bcsSingleGapRatio ∈ Set.Icc (176 / 100 : ℝ) (177 / 100) ∧
    (∀ Tc ∈ nb_critical_temp.interval,
      sc_w7_bcsSingleGap_K Tc ∈ Set.Icc (162 / 10 : ℝ) (165 / 10)) ∧
    bcsGapRatio ∈ TestablePrediction.theoreticalBound (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) := by
  have hmul := bcsGapRatio_mul_exp_eulerMascheroni
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  refine ⟨?_, ?_, ?_, ?_, ?_, bcsGapRatioTest_consistent, nbCriticalTempTest_consistent⟩
  · unfold sc_w7_bcsSingleGapRatio
    linarith [hmul]
  · intro Tc
    unfold sc_w7_bcsSingleGap_K sc_w7_bcsSingleGapRatio sc_val_bcsDoubleGap_K
    ring
  · unfold sc_w7_bcsSingleGapRatio
    rw [Set.mem_Icc]
    constructor <;> linarith [hbcs.1, hbcs.2]
  · intro Tc hTc
    simp only [Measurement.interval, nb_critical_temp, sc_w7_bcsSingleGap_K,
      sc_w7_bcsSingleGapRatio, Set.mem_Icc] at hTc ⊢
    push_cast at hTc
    constructor <;> nlinarith [hbcs.1, hbcs.2, hTc.1, hTc.2]
  · change bcsGapRatio ∈ Set.Icc (350 / 100 : ℝ) (356 / 100)
    rw [Set.mem_Icc]
    constructor <;> linarith [hbcs.1, hbcs.2]

theorem sc_w7_london_stiffness_and_ybco_scale_matches_derived :
    (∀ Tc_ybco ∈ ybco_critical_temp.interval,
      sc_val_bcsDoubleGap_K Tc_ybco ∈ Set.Icc (320 : ℝ) 330) ∧
    (∀ Tc_nb ∈ nb_critical_temp.interval, ∀ Tc_ybco ∈ ybco_critical_temp.interval,
      9 * sc_val_bcsDoubleGap_K Tc_nb < sc_val_bcsDoubleGap_K Tc_ybco) ∧
    (∀ lam ∈ london_penetration_al.interval,
      sc_w7_londonInverseSq_nm2 lam ∈ Set.Icc (1 / 3025 : ℝ) (1 / 2025)) ∧
    Set.Icc (1 / 3025 : ℝ) (1 / 2025) ⊆ Set.Icc (1 / 4900 : ℝ) (1 / 900) ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) ∧
    (ybco_critical_temp.value : ℝ) - ybco_critical_temp.uncertainty > 77 := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hybco : ∀ Tc_ybco ∈ ybco_critical_temp.interval,
      sc_val_bcsDoubleGap_K Tc_ybco ∈ Set.Icc (320 : ℝ) 330 := by
    intro Tc_ybco hTc
    simp only [Measurement.interval, ybco_critical_temp, sc_val_bcsDoubleGap_K,
      Set.mem_Icc] at hTc ⊢
    push_cast at hTc
    constructor <;> nlinarith [hbcs.1, hbcs.2, hTc.1, hTc.2]
  refine ⟨hybco, ?_, ?_, ?_, londonPenetrationAlTest_consistent,
    ybcoCriticalTempTest_consistent, ybco_above_nitrogen⟩
  · intro Tc_nb hnb Tc_ybco hy
    have h1 := sc_val_nb_ybco_gap_scale_matches_derived.1 Tc_nb hnb
    have h2 := hybco Tc_ybco hy
    rw [Set.mem_Icc] at h1 h2
    linarith [h1.2, h2.1]
  · intro lam hlam
    simp only [Measurement.interval, london_penetration_al, sc_w7_londonInverseSq_nm2,
      Set.mem_Icc] at hlam ⊢
    push_cast at hlam
    have hlam_pos : (0 : ℝ) < lam ^ 2 := by nlinarith [hlam.1]
    have hsq_lo : (2025 : ℝ) ≤ lam ^ 2 := by nlinarith [hlam.1]
    have hsq_hi : lam ^ 2 ≤ (3025 : ℝ) := by nlinarith [hlam.1, hlam.2]
    constructor
    · rw [div_le_div_iff₀ (by norm_num) hlam_pos]
      linarith
    · rw [div_le_div_iff₀ hlam_pos (by norm_num)]
      linarith
  · intro x hx
    rw [Set.mem_Icc] at hx ⊢
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

example : sc_w7_bcsSingleGapRatio * Real.exp Real.eulerMascheroniConstant = Real.pi :=
  sc_w7_bcs_single_gap_and_euler_identity_matches_derived.1

example : sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) ∈
    Set.Icc (1 / 3025 : ℝ) (1 / 2025) := by
  apply sc_w7_london_stiffness_and_ybco_scale_matches_derived.2.2.1
  exact Measurement.value_mem_interval london_penetration_al

noncomputable def sc_w12_bcsInferredTc_K (doubleGap_K : ℝ) : ℝ :=
  doubleGap_K / bcsGapRatio

noncomputable def sc_w12_ybcoOverNbTcRatio : ℝ :=
  (ybco_critical_temp.value : ℝ) / (nb_critical_temp.value : ℝ)

noncomputable def sc_w12_nitrogenMargin_K (Tc : ℝ) : ℝ :=
  Tc - 77

theorem sc_w12_bcs_gap_inversion_and_tc_ratio_matches_derived :
    (∀ Tc : ℝ, sc_w12_bcsInferredTc_K (sc_val_bcsDoubleGap_K Tc) = Tc) ∧
    sc_w12_bcsInferredTc_K (3265 / 100) ∈ Set.Icc (922 / 100 : ℝ) (928 / 100) ∧
    sc_w12_bcsInferredTc_K (3265 / 100) ∈
      TestablePrediction.theoreticalBound (alpha := NbCriticalTempTest) ∧
    sc_val_bcsDoubleGap_K (ybco_critical_temp.value : ℝ) /
      sc_val_bcsDoubleGap_K (nb_critical_temp.value : ℝ) = sc_w12_ybcoOverNbTcRatio ∧
    sc_w12_ybcoOverNbTcRatio ∈ Set.Icc (994 / 100 : ℝ) (995 / 100) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hbcs_pos : (0 : ℝ) < bcsGapRatio := by linarith [hbcs.1]
  have hinferred : sc_w12_bcsInferredTc_K (3265 / 100) ∈ Set.Icc (922 / 100 : ℝ) (928 / 100) := by
    unfold sc_w12_bcsInferredTc_K
    rw [Set.mem_Icc]
    constructor
    · rw [le_div_iff₀ hbcs_pos]; linarith [hbcs.2]
    · rw [div_le_iff₀ hbcs_pos]; linarith [hbcs.1]
  refine ⟨?_, hinferred, ?_, ?_, ?_, bcsGapRatioTest_consistent, nbCriticalTempTest_consistent⟩
  · intro Tc
    unfold sc_w12_bcsInferredTc_K sc_val_bcsDoubleGap_K
    exact mul_div_cancel_left₀ Tc (ne_of_gt hbcs_pos)
  · change sc_w12_bcsInferredTc_K (3265 / 100) ∈ Set.Icc (9 : ℝ) 10
    rw [Set.mem_Icc] at hinferred ⊢
    constructor <;> linarith [hinferred.1, hinferred.2]
  · unfold sc_val_bcsDoubleGap_K sc_w12_ybcoOverNbTcRatio
    exact mul_div_mul_left (ybco_critical_temp.value : ℝ) (nb_critical_temp.value : ℝ)
      (ne_of_gt hbcs_pos)
  · unfold sc_w12_ybcoOverNbTcRatio
    simp only [ybco_critical_temp, nb_critical_temp, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem sc_w12_ybco_nitrogen_margin_and_london_stiffness_ratio_matches_derived :
    (∀ Tc ∈ ybco_critical_temp.interval,
      sc_w7_bcsSingleGap_K Tc ∈ Set.Icc (160 : ℝ) 165 ∧
      sc_w12_nitrogenMargin_K Tc ∈ Set.Icc (14 : ℝ) 16) ∧
    (∀ lam ∈ london_penetration_al.interval,
      lam ^ 2 * sc_w7_londonInverseSq_nm2 lam = 1) ∧
    sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) = 1 / 2500 ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) ∧
    ¬ ybco_critical_temp.consistentWith (Set.Icc (0 : ℝ) 40) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  refine ⟨?_, ?_, ?_, londonPenetrationAlTest_consistent, ybcoCriticalTempTest_consistent,
    ybco_exceeds_bcs_limit_violates⟩
  · intro Tc hTc
    simp only [Measurement.interval, ybco_critical_temp, sc_w7_bcsSingleGap_K,
      sc_w7_bcsSingleGapRatio, sc_w12_nitrogenMargin_K, Set.mem_Icc] at hTc ⊢
    push_cast at hTc
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [hbcs.1, hbcs.2, hTc.1, hTc.2]
  · intro lam hlam
    simp only [Measurement.interval, london_penetration_al, sc_w7_londonInverseSq_nm2,
      Set.mem_Icc] at hlam ⊢
    push_cast at hlam
    have hpos : (0 : ℝ) < lam ^ 2 := by nlinarith [hlam.1]
    exact mul_one_div_cancel (ne_of_gt hpos)
  · unfold sc_w7_londonInverseSq_nm2
    simp only [london_penetration_al]
    norm_num

example : sc_w12_bcsInferredTc_K (sc_val_bcsDoubleGap_K 9.25) = 9.25 :=
  sc_w12_bcs_gap_inversion_and_tc_ratio_matches_derived.1 9.25

example : sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) = 1 / 2500 :=
  sc_w12_ybco_nitrogen_margin_and_london_stiffness_ratio_matches_derived.2.2.1

noncomputable def sc_w16_bcsCondensationScale_K2 (Tc : ℝ) : ℝ :=
  (sc_w7_bcsSingleGap_K Tc) ^ 2

noncomputable def sc_w16_londonStiffnessRatio (lam1 lam2 : ℝ) : ℝ :=
  sc_w7_londonInverseSq_nm2 lam1 / sc_w7_londonInverseSq_nm2 lam2

theorem sc_w16_bcs_condensation_scale_and_nb_ybco_ratio_matches_derived :
    (∀ Tc : ℝ,
      4 * sc_w16_bcsCondensationScale_K2 Tc = (sc_val_bcsDoubleGap_K Tc) ^ 2 ∧
      sc_w16_bcsCondensationScale_K2 Tc = (bcsGapRatio ^ 2 / 4) * Tc ^ 2) ∧
    bcsGapRatio ^ 2 / 4 ∈ Set.Icc (309 / 100 : ℝ) (314 / 100) ∧
    sc_w16_bcsCondensationScale_K2 (nb_critical_temp.value : ℝ) ∈
      Set.Icc (265 : ℝ) 269 ∧
    sc_w16_bcsCondensationScale_K2 (ybco_critical_temp.value : ℝ) /
      sc_w16_bcsCondensationScale_K2 (nb_critical_temp.value : ℝ) =
      sc_w12_ybcoOverNbTcRatio ^ 2 ∧
    sc_w12_ybcoOverNbTcRatio ^ 2 ∈ Set.Icc (989 / 10 : ℝ) (990 / 10) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hbcs_ne : bcsGapRatio ≠ 0 := by linarith [hbcs.1]
  refine ⟨?_, ?_, ?_, ?_, ?_,
    bcsGapRatioTest_consistent, nbCriticalTempTest_consistent, ybcoCriticalTempTest_consistent⟩
  · intro Tc
    unfold sc_w16_bcsCondensationScale_K2 sc_w7_bcsSingleGap_K
      sc_w7_bcsSingleGapRatio sc_val_bcsDoubleGap_K
    exact ⟨by ring, by ring⟩
  · rw [Set.mem_Icc]
    constructor <;> nlinarith [hbcs.1, hbcs.2]
  · unfold sc_w16_bcsCondensationScale_K2 sc_w7_bcsSingleGap_K sc_w7_bcsSingleGapRatio
    simp only [nb_critical_temp, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hbcs.1, hbcs.2]
  · unfold sc_w16_bcsCondensationScale_K2 sc_w7_bcsSingleGap_K
      sc_w7_bcsSingleGapRatio sc_w12_ybcoOverNbTcRatio
    have hnb_ne : (nb_critical_temp.value : ℝ) ≠ 0 := by
      simp [nb_critical_temp]
    field_simp [hbcs_ne, hnb_ne]
  · unfold sc_w12_ybcoOverNbTcRatio
    simp only [ybco_critical_temp, nb_critical_temp, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

theorem sc_w16_london_stiffness_scaling_and_bcs_residual_matches_derived :
    (∀ lam1 lam2 : ℝ, lam1 ≠ 0 → lam2 ≠ 0 →
      sc_w16_londonStiffnessRatio lam1 lam2 = (lam2 / lam1) ^ 2) ∧
    sc_w16_londonStiffnessRatio
      ((london_penetration_al.value : ℝ) - london_penetration_al.uncertainty)
      ((london_penetration_al.value : ℝ) + london_penetration_al.uncertainty) = 121 / 81 ∧
    (∀ lam ∈ london_penetration_al.interval,
      sc_w16_londonStiffnessRatio lam (london_penetration_al.value : ℝ) ∈
        Set.Icc (100 / 121 : ℝ) (100 / 81)) ∧
    |bcsGapRatio - (bcs_gap_ratio.value : ℝ)| ≤ 1 / 100 ∧
    |bcsGapRatio - (bcs_gap_ratio.value : ℝ)| ≤ (bcs_gap_ratio.uncertainty : ℝ) / 2 ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hrel : ∀ lam1 lam2 : ℝ, lam1 ≠ 0 → lam2 ≠ 0 →
      sc_w16_londonStiffnessRatio lam1 lam2 = (lam2 / lam1) ^ 2 := by
    intro lam1 lam2 h1 h2
    unfold sc_w16_londonStiffnessRatio sc_w7_londonInverseSq_nm2
    field_simp [h1, h2]
  refine ⟨hrel, ?_, ?_, bcs_gap_ratio_prediction_error, ?_,
    londonPenetrationAlTest_consistent, bcsGapRatioTest_consistent⟩
  · unfold sc_w16_londonStiffnessRatio sc_w7_londonInverseSq_nm2
    simp [london_penetration_al]; norm_num
  · intro lam hlam
    simp only [Measurement.interval, london_penetration_al, Set.mem_Icc] at hlam ⊢
    push_cast at hlam ⊢
    have hlam_ne : lam ≠ 0 := by linarith [hlam.1]
    have hlam2_pos : (0 : ℝ) < lam ^ 2 := by nlinarith [hlam.1]
    have hlam2_lo : (2025 : ℝ) ≤ lam ^ 2 := by nlinarith [hlam.1]
    have hlam2_hi : lam ^ 2 ≤ 3025 := by nlinarith [hlam.1, hlam.2]
    rw [hrel lam 50 hlam_ne (by norm_num), div_pow]
    constructor
    · rw [le_div_iff₀ hlam2_pos]; linarith [hlam2_hi]
    · rw [div_le_iff₀ hlam2_pos]; linarith [hlam2_lo]
  · simp only [bcs_gap_ratio]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hbcs.1, hbcs.2]

noncomputable def sc_w20_bcsInferredTcFromSingleGap_K (singleGap_K : ℝ) : ℝ :=
  singleGap_K / sc_w7_bcsSingleGapRatio

noncomputable def sc_w20_londonSurfaceScreeningRatio (x_nm lam_nm : ℝ) : ℝ :=
  x_nm / lam_nm

theorem sc_w20_bcs_single_gap_inversion_and_nb_condensation_sweeps_matches_derived :
    (∀ Tc : ℝ,
      sc_w20_bcsInferredTcFromSingleGap_K (sc_w7_bcsSingleGap_K Tc) = Tc ∧
      sc_w20_bcsInferredTcFromSingleGap_K Tc = 2 * sc_w12_bcsInferredTc_K Tc) ∧
    (∀ Tc ∈ nb_critical_temp.interval,
      sc_w16_bcsCondensationScale_K2 Tc ∈ Set.Icc (262 : ℝ) 272) ∧
    (ybco_critical_temp.value : ℝ) - (nb_critical_temp.value : ℝ) = 331 / 4 ∧
    sc_w12_nitrogenMargin_K (nb_critical_temp.value : ℝ) = -271 / 4 ∧
    sc_w12_nitrogenMargin_K (ybco_critical_temp.value : ℝ) = 15 ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hbcs_ne : bcsGapRatio ≠ 0 := by linarith [hbcs.1]
  refine ⟨?_, ?_, ?_, ?_, ?_,
    bcsGapRatioTest_consistent, nbCriticalTempTest_consistent, ybcoCriticalTempTest_consistent⟩
  · intro Tc
    unfold sc_w20_bcsInferredTcFromSingleGap_K sc_w7_bcsSingleGap_K
      sc_w7_bcsSingleGapRatio sc_w12_bcsInferredTc_K
    constructor
    · field_simp [hbcs_ne]
    · field_simp [hbcs_ne]
  · intro Tc hTc
    simp only [Measurement.interval, nb_critical_temp, sc_w16_bcsCondensationScale_K2,
      sc_w7_bcsSingleGap_K, sc_w7_bcsSingleGapRatio, Set.mem_Icc] at hTc ⊢
    push_cast at hTc
    have hlo1 : (2024 / 125 : ℝ) ≤ bcsGapRatio / 2 * Tc := by nlinarith [hbcs.1, hTc.1]
    have hhi1 : bcsGapRatio / 2 * Tc ≤ 16461 / 1000 := by nlinarith [hbcs.2, hTc.2]
    constructor <;> nlinarith [hlo1, hhi1]
  · simp [ybco_critical_temp, nb_critical_temp]; norm_num
  · unfold sc_w12_nitrogenMargin_K; simp [nb_critical_temp]; norm_num
  · unfold sc_w12_nitrogenMargin_K; simp [ybco_critical_temp]; norm_num

theorem sc_w20_london_screening_attenuation_and_bcs_exp_gamma_product_matches_derived :
    (∀ x_nm lam_nm : ℝ,
      (sc_w20_londonSurfaceScreeningRatio x_nm lam_nm) ^ 2 =
        x_nm ^ 2 * sc_w7_londonInverseSq_nm2 lam_nm) ∧
    (∀ lam ∈ london_penetration_al.interval,
      sc_w20_londonSurfaceScreeningRatio (london_penetration_al.value : ℝ) lam ∈
        Set.Icc (10 / 11 : ℝ) (10 / 9) ∧
      (sc_w20_londonSurfaceScreeningRatio (london_penetration_al.value : ℝ) lam) ^ 2 =
        sc_w16_londonStiffnessRatio lam (london_penetration_al.value : ℝ)) ∧
    (∀ Tc : ℝ,
      sc_val_bcsDoubleGap_K Tc * Real.exp Real.eulerMascheroniConstant = 2 * Real.pi * Tc ∧
      sc_w7_bcsSingleGap_K Tc * Real.exp Real.eulerMascheroniConstant = Real.pi * Tc) ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) := by
  have hmul := bcsGapRatio_mul_exp_eulerMascheroni
  refine ⟨?_, ?_, ?_, londonPenetrationAlTest_consistent, bcsGapRatioTest_consistent⟩
  · intro x_nm lam_nm
    unfold sc_w20_londonSurfaceScreeningRatio sc_w7_londonInverseSq_nm2
    ring
  · intro lam hlam
    simp only [Measurement.interval, london_penetration_al,
      sc_w20_londonSurfaceScreeningRatio, sc_w16_londonStiffnessRatio,
      sc_w7_londonInverseSq_nm2, Set.mem_Icc] at hlam ⊢
    push_cast at hlam ⊢
    have hlam_pos : (0 : ℝ) < lam := by linarith [hlam.1]
    have hlam_ne : lam ≠ 0 := ne_of_gt hlam_pos
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [le_div_iff₀ hlam_pos]; linarith [hlam.2]
    · rw [div_le_iff₀ hlam_pos]; linarith [hlam.1]
    · field_simp [hlam_ne]
  · intro Tc
    unfold sc_val_bcsDoubleGap_K sc_w7_bcsSingleGap_K sc_w7_bcsSingleGapRatio
    exact ⟨by linear_combination Tc * hmul, by linear_combination (Tc / 2) * hmul⟩

noncomputable def sc_w24_ybcoOverNbCondensationRatio : ℝ :=
  sc_w16_bcsCondensationScale_K2 (ybco_critical_temp.value : ℝ) /
    sc_w16_bcsCondensationScale_K2 (nb_critical_temp.value : ℝ)

noncomputable def sc_w24_londonRelativeUncertainty : ℝ :=
  (london_penetration_al.uncertainty : ℝ) / (london_penetration_al.value : ℝ)

theorem sc_w24_condensation_scale_ratio_and_nitrogen_fraction_matches_derived :
    (∀ T1 T2 : ℝ, T2 ≠ 0 →
      sc_w16_bcsCondensationScale_K2 T1 / sc_w16_bcsCondensationScale_K2 T2 = (T1 / T2) ^ 2) ∧
    sc_w24_ybcoOverNbCondensationRatio = sc_w12_ybcoOverNbTcRatio ^ 2 ∧
    sc_w24_ybcoOverNbCondensationRatio = 135424 / 1369 ∧
    sc_w24_ybcoOverNbCondensationRatio ∈ Set.Icc (989 / 10 : ℝ) (990 / 10) ∧
    sc_w12_nitrogenMargin_K (ybco_critical_temp.value : ℝ) / (ybco_critical_temp.value : ℝ) =
      15 / 92 ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hbcs_ne : bcsGapRatio ≠ 0 := by linarith [hbcs.1]
  have hscale : ∀ T1 T2 : ℝ, T2 ≠ 0 →
      sc_w16_bcsCondensationScale_K2 T1 / sc_w16_bcsCondensationScale_K2 T2 = (T1 / T2) ^ 2 := by
    intro T1 T2 hT2
    unfold sc_w16_bcsCondensationScale_K2 sc_w7_bcsSingleGap_K sc_w7_bcsSingleGapRatio
    field_simp [hbcs_ne, hT2]
  have hnb_ne : (nb_critical_temp.value : ℝ) ≠ 0 := by
    simp [nb_critical_temp]
  have hrat_sq : sc_w24_ybcoOverNbCondensationRatio = sc_w12_ybcoOverNbTcRatio ^ 2 := by
    unfold sc_w24_ybcoOverNbCondensationRatio sc_w12_ybcoOverNbTcRatio
    exact hscale (ybco_critical_temp.value : ℝ) (nb_critical_temp.value : ℝ) hnb_ne
  have hrat_val : sc_w24_ybcoOverNbCondensationRatio = 135424 / 1369 := by
    rw [hrat_sq]
    unfold sc_w12_ybcoOverNbTcRatio
    simp [ybco_critical_temp, nb_critical_temp]
    norm_num
  refine ⟨hscale, hrat_sq, hrat_val, ?_, ?_,
    nbCriticalTempTest_consistent, ybcoCriticalTempTest_consistent⟩
  · rw [hrat_val, Set.mem_Icc]; constructor <;> norm_num
  · unfold sc_w12_nitrogenMargin_K
    simp [ybco_critical_temp]; norm_num

theorem sc_w24_london_stiffness_reciprocity_and_al_half_depth_matches_derived :
    (∀ lam1 lam2 : ℝ, lam1 ≠ 0 → lam2 ≠ 0 →
      sc_w16_londonStiffnessRatio lam1 lam2 * sc_w16_londonStiffnessRatio lam2 lam1 = 1) ∧
    sc_w20_londonSurfaceScreeningRatio
      ((london_penetration_al.value : ℝ) / 2) (london_penetration_al.value : ℝ) = 1 / 2 ∧
    sc_w24_londonRelativeUncertainty = 1 / 10 ∧
    (sc_w7_londonInverseSq_nm2 45 - sc_w7_londonInverseSq_nm2 55) /
      sc_w7_londonInverseSq_nm2 50 = 4000 / 9801 ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) := by
  refine ⟨?_, ?_, ?_, ?_, londonPenetrationAlTest_consistent, bcsGapRatioTest_consistent⟩
  · intro lam1 lam2 h1 h2
    unfold sc_w16_londonStiffnessRatio sc_w7_londonInverseSq_nm2
    field_simp [h1, h2]
  · unfold sc_w20_londonSurfaceScreeningRatio
    simp [london_penetration_al]; norm_num
  · unfold sc_w24_londonRelativeUncertainty
    simp [london_penetration_al]; norm_num
  · unfold sc_w7_londonInverseSq_nm2; norm_num

example : 4 * sc_w16_bcsCondensationScale_K2 9.25 = (sc_val_bcsDoubleGap_K 9.25) ^ 2 :=
  (sc_w16_bcs_condensation_scale_and_nb_ybco_ratio_matches_derived.1 9.25).1

example : sc_w16_londonStiffnessRatio
    ((london_penetration_al.value : ℝ) - london_penetration_al.uncertainty)
    ((london_penetration_al.value : ℝ) + london_penetration_al.uncertainty) = 121 / 81 :=
  sc_w16_london_stiffness_scaling_and_bcs_residual_matches_derived.2.1

example : sc_w20_bcsInferredTcFromSingleGap_K (sc_w7_bcsSingleGap_K 9.25) = 9.25 :=
  (sc_w20_bcs_single_gap_inversion_and_nb_condensation_sweeps_matches_derived.1 9.25).1

noncomputable def sc_w28_bcsGapDifference_K (T1 T2 : ℝ) : ℝ :=
  sc_val_bcsDoubleGap_K T1 - sc_val_bcsDoubleGap_K T2

noncomputable def sc_w28_londonMeanEndpointStiffness_nm2 : ℝ :=
  (sc_w7_londonInverseSq_nm2 45 + sc_w7_londonInverseSq_nm2 55) / 2

theorem sc_w28_bcs_gap_difference_linearity_and_ybco_nb_gap_separation_matches_derived :
    (∀ T1 T2 : ℝ,
      sc_w28_bcsGapDifference_K T1 T2 = bcsGapRatio * (T1 - T2) ∧
      sc_w12_bcsInferredTc_K (sc_w28_bcsGapDifference_K T1 T2) = T1 - T2) ∧
    sc_w28_bcsGapDifference_K
      (ybco_critical_temp.value : ℝ) (nb_critical_temp.value : ℝ) ∈
      Set.Icc (291 : ℝ) 293 ∧
    (nb_critical_temp.uncertainty : ℝ) / (nb_critical_temp.value : ℝ) = 2 / 925 ∧
    (ybco_critical_temp.uncertainty : ℝ) / (ybco_critical_temp.value : ℝ) = 1 / 92 ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hbcs_ne : bcsGapRatio ≠ 0 := by linarith [hbcs.1]
  refine ⟨?_, ?_, ?_, ?_,
    bcsGapRatioTest_consistent, nbCriticalTempTest_consistent, ybcoCriticalTempTest_consistent⟩
  · intro T1 T2
    unfold sc_w28_bcsGapDifference_K sc_val_bcsDoubleGap_K sc_w12_bcsInferredTc_K
    refine ⟨by ring, ?_⟩
    field_simp [hbcs_ne]
  · unfold sc_w28_bcsGapDifference_K sc_val_bcsDoubleGap_K
    simp only [ybco_critical_temp, nb_critical_temp, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hbcs.1, hbcs.2]
  · simp only [nb_critical_temp]; norm_num
  · simp only [ybco_critical_temp]; norm_num

theorem sc_w28_london_stiffness_convexity_bias_and_bcs_relative_uncertainty_matches_derived :
    sc_w28_londonMeanEndpointStiffness_nm2 = 101 / 245025 ∧
    sc_w28_londonMeanEndpointStiffness_nm2 /
      sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) = 10100 / 9801 ∧
    sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) <
      sc_w28_londonMeanEndpointStiffness_nm2 ∧
    (bcs_gap_ratio.uncertainty : ℝ) / (bcs_gap_ratio.value : ℝ) = 2 / 353 ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) := by
  refine ⟨?_, ?_, ?_, ?_, londonPenetrationAlTest_consistent, bcsGapRatioTest_consistent⟩
  · unfold sc_w28_londonMeanEndpointStiffness_nm2 sc_w7_londonInverseSq_nm2; norm_num
  · unfold sc_w28_londonMeanEndpointStiffness_nm2 sc_w7_londonInverseSq_nm2
    simp [london_penetration_al]; norm_num
  · unfold sc_w28_londonMeanEndpointStiffness_nm2 sc_w7_londonInverseSq_nm2
    simp [london_penetration_al]; norm_num
  · simp [bcs_gap_ratio]; norm_num

theorem sc_w32_single_gap_diff_matches_derived :
    (∀ T1 T2 : ℝ,
      sc_w7_bcsSingleGap_K T1 - sc_w7_bcsSingleGap_K T2 =
        sc_w28_bcsGapDifference_K T1 T2 / 2 ∧
      sc_w20_bcsInferredTcFromSingleGap_K
        (sc_w7_bcsSingleGap_K T1 - sc_w7_bcsSingleGap_K T2) = T1 - T2) ∧
    sc_w7_bcsSingleGap_K (ybco_critical_temp.value : ℝ) -
      sc_w7_bcsSingleGap_K (nb_critical_temp.value : ℝ) ∈
      Set.Icc (145 : ℝ) 147 ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) ∧
    TestablePrediction.isConsistent (alpha := NbCriticalTempTest) ∧
    TestablePrediction.isConsistent (alpha := YBCOCriticalTempTest) := by
  have hbcs := bcsGapRatio_mem_precise_band
  rw [Set.mem_Icc] at hbcs
  have hbcs_ne : bcsGapRatio ≠ 0 := by linarith [hbcs.1]
  refine ⟨?_, ?_,
    bcsGapRatioTest_consistent, nbCriticalTempTest_consistent, ybcoCriticalTempTest_consistent⟩
  · intro T1 T2
    unfold sc_w20_bcsInferredTcFromSingleGap_K sc_w7_bcsSingleGap_K
      sc_w7_bcsSingleGapRatio sc_w28_bcsGapDifference_K sc_val_bcsDoubleGap_K
    refine ⟨by ring, ?_⟩
    field_simp [hbcs_ne]
  · unfold sc_w7_bcsSingleGap_K sc_w7_bcsSingleGapRatio
    simp only [ybco_critical_temp, nb_critical_temp, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hbcs.1, hbcs.2]

theorem sc_w32_london_convexity_matches_derived :
    sc_w28_londonMeanEndpointStiffness_nm2 -
      sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) = 299 / 24502500 ∧
    (sc_w28_londonMeanEndpointStiffness_nm2 -
      sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ)) /
      sc_w7_londonInverseSq_nm2 (london_penetration_al.value : ℝ) = 299 / 9801 ∧
    (299 / 9801 : ℝ) ∈ Set.Icc (305 / 10000 : ℝ) (306 / 10000) ∧
    TestablePrediction.isConsistent (alpha := LondonPenetrationAlTest) ∧
    TestablePrediction.isConsistent (alpha := BCSGapRatioTest) := by
  refine ⟨?_, ?_, ?_, londonPenetrationAlTest_consistent, bcsGapRatioTest_consistent⟩
  · unfold sc_w28_londonMeanEndpointStiffness_nm2 sc_w7_londonInverseSq_nm2
    simp [london_penetration_al]; norm_num
  · unfold sc_w28_londonMeanEndpointStiffness_nm2 sc_w7_londonInverseSq_nm2
    simp [london_penetration_al]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

assert_pure_kernel bcs_gap_ratio_matches_derived
assert_pure_kernel sc_val_bcs_precise_enclosure_matches_derived
assert_pure_kernel sc_val_nb_ybco_gap_scale_matches_derived
assert_pure_kernel sc_w7_bcs_single_gap_and_euler_identity_matches_derived
assert_pure_kernel sc_w7_london_stiffness_and_ybco_scale_matches_derived
assert_pure_kernel sc_w12_bcs_gap_inversion_and_tc_ratio_matches_derived
assert_pure_kernel sc_w12_ybco_nitrogen_margin_and_london_stiffness_ratio_matches_derived
assert_pure_kernel sc_w16_bcs_condensation_scale_and_nb_ybco_ratio_matches_derived
assert_pure_kernel sc_w16_london_stiffness_scaling_and_bcs_residual_matches_derived
assert_pure_kernel sc_w20_bcs_single_gap_inversion_and_nb_condensation_sweeps_matches_derived
assert_pure_kernel sc_w20_london_screening_attenuation_and_bcs_exp_gamma_product_matches_derived
assert_pure_kernel sc_w24_condensation_scale_ratio_and_nitrogen_fraction_matches_derived
assert_pure_kernel sc_w24_london_stiffness_reciprocity_and_al_half_depth_matches_derived
assert_pure_kernel sc_w28_bcs_gap_difference_linearity_and_ybco_nb_gap_separation_matches_derived
assert_pure_kernel sc_w28_london_stiffness_convexity_bias_and_bcs_relative_uncertainty_matches_derived
assert_pure_kernel sc_w32_single_gap_diff_matches_derived
assert_pure_kernel sc_w32_london_convexity_matches_derived

end PhysProof
