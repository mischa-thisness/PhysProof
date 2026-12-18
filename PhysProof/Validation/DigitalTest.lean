import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Digital Physics & Spacetime Noise — Validates digital spacetime models against Holometer null result and Planck length data. -/

set_option linter.style.longLine false
namespace PhysProof

def planck_length_codata : Measurement where
  experimentName := "Planck length l_p (CODATA 2022)"
  source := "Mohr, Newell, Taylor & Tiesinga (CODATA 2022), Rev. Mod. Phys. 97, 025002 (2025)"
  doi := "10.1103/RevModPhys.97.025002"
  year := 2025
  value := 1616255
  uncertainty := 18
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def holometer_null_result : Measurement where
  experimentName := "Fermilab Holometer Null Result"
  source := "Chou et al., Phys. Rev. Lett. 117, 111102 (2016)"
  doi := "10.1103/PhysRevLett.117.111102"
  year := 2016
  value := 0
  uncertainty := 1
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem planck_length_positive :
    (0 : ℝ) < (planck_length_codata.value : ℝ) := by
  simp [planck_length_codata]

inductive PlanckLengthTest : Type

noncomputable instance : TestablePrediction PlanckLengthTest where
  theoreticalBound := Set.Icc (1600000 : ℝ) 1700000
  measurement := planck_length_codata

theorem planckLengthTest_consistent :
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  change planck_length_codata.consistentWith (Set.Icc (1600000 : ℝ) 1700000)
  apply Measurement.consistentWith_Icc
  · norm_num [planck_length_codata]
  · norm_num [planck_length_codata]

inductive HolographicNoiseTest : Type

noncomputable instance : TestablePrediction HolographicNoiseTest where
  theoreticalBound := Set.Icc (-1 : ℝ) 1
  measurement := holometer_null_result

theorem holometer_consistency :
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) := by
  change holometer_null_result.consistentWith (Set.Icc (-1 : ℝ) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> simp [holometer_null_result]

theorem planck_length_band_matches_derived :
    ((662607015/10^42 : ℝ) * (66743/10^15)) / (2 * Real.pi * (299792458 : ℝ)^3) ∈
      Set.Icc ((1600000/10^41 : ℝ)^2) ((1700000/10^41 : ℝ)^2) := by
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]

theorem planck_length_1sigma_matches_derived :
    ((662607015/10^42 : ℝ) * (66743/10^15)) / (2 * Real.pi * (299792458 : ℝ)^3) ∈
      Set.Icc ((1616237/10^41 : ℝ)^2) ((1616273/10^41 : ℝ)^2) := by
  rw [Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_lt_d6]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_gt_d6]

def hogan_holographic_noise_prediction : Measurement where
  experimentName := "Hogan holographic shear-noise prediction (normalized)"
  source := "Chou et al., Phys. Rev. Lett. 117, 111102 (2016); model: Hogan, arXiv:0905.4803"
  doi := "10.1103/PhysRevLett.117.111102"
  year := 2016
  value := 23/5
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem hogan_holographic_noise_model_excluded :
    holometer_null_result.disjointFrom hogan_holographic_noise_prediction := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  norm_num [holometer_null_result, hogan_holographic_noise_prediction]

theorem hogan_exclusion_exceeds_3sigma :
    (holometer_null_result.value : ℝ) + 3 * holometer_null_result.uncertainty <
      (hogan_holographic_noise_prediction.value : ℝ) := by
  norm_num [holometer_null_result, hogan_holographic_noise_prediction]

theorem hogan_prediction_not_consistent_with_null_band :
    ¬ hogan_holographic_noise_prediction.consistentWith (Set.Icc (-1 : ℝ) 1) := by
  intro h
  have h1 := ((Measurement.consistentWith_Icc_iff _ _ _).mp h).2
  norm_num [hogan_holographic_noise_prediction] at h1

noncomputable def digital_val_planckLengthSqSI : ℝ :=
  ((662607015 / 10 ^ 42 : ℝ) * (66743 / 10 ^ 15)) /
    (2 * Real.pi * (299792458 : ℝ) ^ 3)

theorem digital_val_planck_scale_rescaled_matches_derived :
    digital_val_planckLengthSqSI ∈
      Set.Icc
        ((((planck_length_codata.value : ℝ) - (planck_length_codata.uncertainty : ℝ)) /
          10 ^ 41) ^ 2)
        ((((planck_length_codata.value : ℝ) + (planck_length_codata.uncertainty : ℝ)) /
          10 ^ 41) ^ 2) ∧
    digital_val_planckLengthSqSI ∈
      Set.Icc ((1600000 / 10 ^ 41 : ℝ) ^ 2) ((1700000 / 10 ^ 41 : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  have hlo_eq :
      ((planck_length_codata.value : ℝ) - (planck_length_codata.uncertainty : ℝ)) / 10 ^ 41 =
        1616237 / 10 ^ 41 := by
    simp [planck_length_codata]
    norm_num
  have hhi_eq :
      ((planck_length_codata.value : ℝ) + (planck_length_codata.uncertainty : ℝ)) / 10 ^ 41 =
        1616273 / 10 ^ 41 := by
    simp [planck_length_codata]
    norm_num
  refine ⟨?_, planck_length_band_matches_derived, planckLengthTest_consistent⟩
  rw [hlo_eq, hhi_eq]
  exact planck_length_1sigma_matches_derived

theorem digital_val_holometer_hogan_exclusion_matches_derived :
    (hogan_holographic_noise_prediction.value - holometer_null_result.value) /
      holometer_null_result.uncertainty = 23 / 5 ∧
    (holometer_null_result.value : ℝ) + 3 * holometer_null_result.uncertainty <
      (hogan_holographic_noise_prediction.value : ℝ) ∧
    holometer_null_result.disjointFrom hogan_holographic_noise_prediction ∧
    ¬ hogan_holographic_noise_prediction.consistentWith
      (TestablePrediction.theoreticalBound (alpha := HolographicNoiseTest)) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) := by
  refine ⟨by norm_num [hogan_holographic_noise_prediction, holometer_null_result],
    hogan_exclusion_exceeds_3sigma,
    hogan_holographic_noise_model_excluded,
    hogan_prediction_not_consistent_with_null_band,
    holometer_consistency⟩

noncomputable def digital_s987_planckTimeSqSI : ℝ :=
  digital_val_planckLengthSqSI / (299792458 : ℝ) ^ 2

noncomputable def digital_s987_holographicShearVarianceSq (armLength_m : ℝ) : ℝ :=
  digital_val_planckLengthSqSI * armLength_m ^ 2

theorem digital_s987_planck_time_squared_matches_derived :
    digital_s987_planckTimeSqSI * (299792458 : ℝ) ^ 2 = digital_val_planckLengthSqSI ∧
    digital_s987_planckTimeSqSI ∈
      Set.Icc ((1616237 / (10 ^ 41 * 299792458) : ℝ) ^ 2)
              ((1616273 / (10 ^ 41 * 299792458) : ℝ) ^ 2) ∧
    digital_s987_planckTimeSqSI ∈
      Set.Icc ((53 / 10 ^ 45 : ℝ) ^ 2) ((54 / 10 ^ 45 : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  have h1s := planck_length_1sigma_matches_derived
  rw [Set.mem_Icc] at h1s
  have hdiv_lo :
      ((1616237 / (10 ^ 41 * 299792458) : ℝ) ^ 2) ≤ digital_s987_planckTimeSqSI := by
    unfold digital_s987_planckTimeSqSI digital_val_planckLengthSqSI
    have h := div_le_div_of_nonneg_right h1s.1 (by positivity : (0 : ℝ) ≤ (299792458 : ℝ) ^ 2)
    linarith
  have hdiv_hi :
      digital_s987_planckTimeSqSI ≤ ((1616273 / (10 ^ 41 * 299792458) : ℝ) ^ 2) := by
    unfold digital_s987_planckTimeSqSI digital_val_planckLengthSqSI
    have h := div_le_div_of_nonneg_right h1s.2 (by positivity : (0 : ℝ) ≤ (299792458 : ℝ) ^ 2)
    linarith
  refine ⟨by unfold digital_s987_planckTimeSqSI; ring, ⟨hdiv_lo, hdiv_hi⟩, ?_,
    planckLengthTest_consistent⟩
  rw [Set.mem_Icc]
  constructor <;> linarith

theorem digital_s987_holometer_arm_variance_and_quadrature_matches_derived :
    digital_s987_holographicShearVarianceSq 40 ∈
      Set.Icc ((6464948 / 10 ^ 40 : ℝ) ^ 2) ((6465092 / 10 ^ 40 : ℝ) ^ 2) ∧
    (∀ x ∈ holometer_null_result.interval,
      (18 / 5 : ℝ) ≤ (hogan_holographic_noise_prediction.value : ℝ) - x) ∧
    ((hogan_holographic_noise_prediction.value : ℝ) -
      (holometer_null_result.value : ℝ)) ^ 2 =
      (23 / 5 : ℝ) ^ 2 *
        ((holometer_null_result.uncertainty : ℝ) ^ 2 +
         (hogan_holographic_noise_prediction.uncertainty : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) := by
  have h1s := planck_length_1sigma_matches_derived
  rw [Set.mem_Icc] at h1s
  refine ⟨?_, ?_,
          by norm_num [hogan_holographic_noise_prediction, holometer_null_result],
          holometer_consistency⟩
  · unfold digital_s987_holographicShearVarianceSq digital_val_planckLengthSqSI
    rw [Set.mem_Icc]
    constructor <;> linarith [h1s.1, h1s.2]
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [holometer_null_result, hogan_holographic_noise_prediction] at hx ⊢
    norm_num at hx ⊢
    linarith [hx.2]

noncomputable def digital_s991_planckSphereAreaSI : ℝ :=
  4 * Real.pi * digital_val_planckLengthSqSI

theorem digital_s991_planck_sphere_area_pi_cancellation_matches_derived :
    digital_s991_planckSphereAreaSI =
      2 * ((662607015 / 10 ^ 42 : ℝ) * (66743 / 10 ^ 15)) / (299792458 : ℝ) ^ 3 ∧
    digital_s991_planckSphereAreaSI ∈
      Set.Icc (32826 / 10 ^ 73 : ℝ) (32827 / 10 ^ 73) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  have hcancel :
      digital_s991_planckSphereAreaSI =
        2 * ((662607015 / 10 ^ 42 : ℝ) * (66743 / 10 ^ 15)) / (299792458 : ℝ) ^ 3 := by
    have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
    unfold digital_s991_planckSphereAreaSI digital_val_planckLengthSqSI
    field_simp [hpi]
    ring
  refine ⟨hcancel, ?_, planckLengthTest_consistent⟩
  rw [hcancel, Set.mem_Icc]
  norm_num

theorem digital_s991_holometer_arm_scaling_and_snr_margin_matches_derived :
    (∀ k L : ℝ,
      digital_s987_holographicShearVarianceSq (k * L) =
        k ^ 2 * digital_s987_holographicShearVarianceSq L) ∧
    (∀ L : ℝ,
      digital_s987_holographicShearVarianceSq L =
        L ^ 2 * (299792458 : ℝ) ^ 2 * digital_s987_planckTimeSqSI) ∧
    ((holometer_null_result.value : ℝ) + 3 * holometer_null_result.uncertainty <
       (hogan_holographic_noise_prediction.value : ℝ) ∧
     (hogan_holographic_noise_prediction.value : ℝ) <
       (holometer_null_result.value : ℝ) + 5 * holometer_null_result.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_,
          ⟨hogan_exclusion_exceeds_3sigma,
           by norm_num [holometer_null_result, hogan_holographic_noise_prediction]⟩,
          holometer_consistency,
          planckLengthTest_consistent⟩
  · intro k L
    unfold digital_s987_holographicShearVarianceSq
    ring
  · intro L
    unfold digital_s987_holographicShearVarianceSq digital_s987_planckTimeSqSI
    ring

noncomputable def digital_s995_bekensteinNatAreaSI : ℝ :=
  4 * digital_val_planckLengthSqSI

theorem digital_s995_bekenstein_nat_area_and_codata_precision_matches_derived :
    digital_s991_planckSphereAreaSI = Real.pi * digital_s995_bekensteinNatAreaSI ∧
    digital_s995_bekensteinNatAreaSI =
      4 * (299792458 : ℝ) ^ 2 * digital_s987_planckTimeSqSI ∧
    ((planck_length_codata.value : ℝ) * 10 ^ (-41 : ℤ)) ^ 2 ∈
      Set.Icc (261228 / 10 ^ 75 : ℝ) (261229 / 10 ^ 75) ∧
    planck_length_codata.uncertainty / planck_length_codata.value = 18 / 1616255 ∧
    (18 / 1616255 : ℚ) ∈ Set.Icc (111 / 10 ^ 7 : ℚ) (112 / 10 ^ 7) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_,
          by rw [Set.mem_Icc]; norm_num [planck_length_codata],
          by norm_num [planck_length_codata],
          by rw [Set.mem_Icc]; norm_num,
          planckLengthTest_consistent⟩
  · unfold digital_s991_planckSphereAreaSI digital_s995_bekensteinNatAreaSI
    ring
  · unfold digital_s995_bekensteinNatAreaSI digital_s987_planckTimeSqSI
    have hc : (299792458 : ℝ) ≠ 0 := by norm_num
    field_simp [hc]

theorem digital_s995_holometer_arm_difference_and_hogan_chi_sq_matches_derived :
    (∀ L₁ L₂ : ℝ,
      digital_s987_holographicShearVarianceSq L₁ -
        digital_s987_holographicShearVarianceSq L₂ =
      (L₁ - L₂) * (L₁ + L₂) * digital_val_planckLengthSqSI) ∧
    digital_s987_holographicShearVarianceSq 40 -
      digital_s987_holographicShearVarianceSq 20 =
        1200 * digital_val_planckLengthSqSI ∧
    ((hogan_holographic_noise_prediction.value : ℝ) - holometer_null_result.value) ^ 2 /
      (holometer_null_result.uncertainty : ℝ) ^ 2 = 529 / 25 ∧
    (529 / 25 : ℝ) ∈ Set.Icc (21 : ℝ) 22 ∧
    (∀ x ∈ holometer_null_result.interval,
      (hogan_holographic_noise_prediction.value : ℝ) - x ∈ Set.Icc (18 / 5 : ℝ) (28 / 5)) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_,
          by norm_num [hogan_holographic_noise_prediction, holometer_null_result],
          by rw [Set.mem_Icc]; norm_num,
          ?_,
          holometer_consistency,
          planckLengthTest_consistent⟩
  · intro L₁ L₂
    unfold digital_s987_holographicShearVarianceSq
    ring
  · unfold digital_s987_holographicShearVarianceSq
    ring
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [holometer_null_result] at hx
    norm_num at hx
    rw [Set.mem_Icc]
    simp only [hogan_holographic_noise_prediction]
    norm_num
    constructor <;> linarith [hx.1, hx.2]

noncomputable def digital_s999_bekensteinEntropyNats (A : ℝ) : ℝ :=
  A / digital_s995_bekensteinNatAreaSI

noncomputable def digital_s999_roundTripLightTimeSqSI (L : ℝ) : ℝ :=
  (2 * L / 299792458) ^ 2

theorem digital_s999_bekenstein_nat_entropy_from_area_and_codata_snr_matches_derived :
    (∀ A₁ A₂ : ℝ,
      digital_s999_bekensteinEntropyNats (A₁ + A₂) =
        digital_s999_bekensteinEntropyNats A₁ + digital_s999_bekensteinEntropyNats A₂) ∧
    (∀ k : ℝ, digital_val_planckLengthSqSI ≠ 0 →
      digital_s999_bekensteinEntropyNats (k ^ 2 * digital_s991_planckSphereAreaSI) =
        k ^ 2 * Real.pi) ∧
    planck_length_codata.value / planck_length_codata.uncertainty = 1616255 / 18 ∧
    (1616255 / 18 : ℚ) ∈ Set.Icc (89791 : ℚ) 89792 ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_,
          by norm_num [planck_length_codata],
          by rw [Set.mem_Icc]; norm_num,
          planckLengthTest_consistent⟩
  · intro A₁ A₂
    unfold digital_s999_bekensteinEntropyNats
    ring
  · intro k hlp
    unfold digital_s999_bekensteinEntropyNats digital_s991_planckSphereAreaSI
      digital_s995_bekensteinNatAreaSI
    field_simp [hlp]

theorem digital_s999_holometer_round_trip_light_time_and_hogan_ratio_matches_derived :
    (∀ L : ℝ,
      4 * digital_s987_holographicShearVarianceSq L =
        L ^ 2 * digital_s995_bekensteinNatAreaSI) ∧
    (∀ L : ℝ,
      4 * digital_s987_holographicShearVarianceSq L =
        digital_s999_roundTripLightTimeSqSI L * (299792458 : ℝ) ^ 4 *
          digital_s987_planckTimeSqSI) ∧
    (∀ x ∈ holometer_null_result.interval,
      ((hogan_holographic_noise_prediction.value : ℝ) - x) ^ 2 ∈
        Set.Icc (324 / 25 : ℝ) (784 / 25)) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_, ?_, holometer_consistency, planckLengthTest_consistent⟩
  · intro L
    unfold digital_s987_holographicShearVarianceSq digital_s995_bekensteinNatAreaSI
    ring
  · intro L
    unfold digital_s987_holographicShearVarianceSq digital_s999_roundTripLightTimeSqSI
      digital_s987_planckTimeSqSI
    have hc : (299792458 : ℝ) ≠ 0 := by norm_num
    field_simp [hc]
    ring
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [holometer_null_result] at hx
    norm_num at hx
    rw [Set.mem_Icc]
    simp only [hogan_holographic_noise_prediction]
    norm_num
    constructor <;> nlinarith [hx.1, hx.2]

noncomputable def digital_s1003_planckVolumeFourDimSI : ℝ :=
  digital_val_planckLengthSqSI ^ 2

noncomputable def digital_s1003_holometerBandwidthHz (L : ℝ) : ℝ :=
  299792458 / (2 * L)

theorem digital_s1003_planck_four_volume_and_codata_variance_matches_derived :
    digital_s995_bekensteinNatAreaSI ^ 2 = 16 * digital_s1003_planckVolumeFourDimSI ∧
    digital_s991_planckSphereAreaSI ^ 2 =
      16 * Real.pi ^ 2 * digital_s1003_planckVolumeFourDimSI ∧
    digital_s1003_planckVolumeFourDimSI =
      (299792458 : ℝ) ^ 4 * digital_s987_planckTimeSqSI ^ 2 ∧
    (planck_length_codata.uncertainty / planck_length_codata.value) ^ 2 ∈
      Set.Icc (12 / 10 ^ 11 : ℚ) (13 / 10 ^ 11) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_, ?_,
          by rw [Set.mem_Icc]; norm_num [planck_length_codata],
          planckLengthTest_consistent⟩
  · unfold digital_s995_bekensteinNatAreaSI digital_s1003_planckVolumeFourDimSI
    ring
  · unfold digital_s991_planckSphereAreaSI digital_s1003_planckVolumeFourDimSI
    ring
  · unfold digital_s1003_planckVolumeFourDimSI digital_s987_planckTimeSqSI
    have hc : (299792458 : ℝ) ≠ 0 := by norm_num
    field_simp [hc]

theorem digital_s1003_holometer_bandwidth_reciprocity_and_40m_frequency_matches_derived :
    (∀ L : ℝ, L ≠ 0 →
      digital_s999_roundTripLightTimeSqSI L *
        (digital_s1003_holometerBandwidthHz L) ^ 2 = 1 ∧
      digital_s987_holographicShearVarianceSq L *
        (digital_s1003_holometerBandwidthHz L) ^ 2 =
        (299792458 : ℝ) ^ 2 * digital_val_planckLengthSqSI / 4) ∧
    (digital_s1003_holometerBandwidthHz 40 = 149896229 / 40 ∧
     (149896229 / 40 : ℝ) ∈ Set.Icc (3747405 : ℝ) 3747406) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_,
          ⟨by norm_num [digital_s1003_holometerBandwidthHz],
           by rw [Set.mem_Icc]; norm_num⟩,
          holometer_consistency,
          planckLengthTest_consistent⟩
  intro L hL
  have hc : (299792458 : ℝ) ≠ 0 := by norm_num
  have h2L : 2 * L ≠ 0 := mul_ne_zero two_ne_zero hL
  unfold digital_s999_roundTripLightTimeSqSI digital_s1003_holometerBandwidthHz
    digital_s987_holographicShearVarianceSq
  constructor <;> (field_simp [hL, h2L, hc]; try ring)

noncomputable def digital_s1007_spacetimePlanckCellSI : ℝ :=
  (299792458 : ℝ) ^ 2 * digital_s987_planckTimeSqSI * digital_val_planckLengthSqSI

noncomputable def digital_s1007_entropyPerUnitAreaSI : ℝ :=
  1 / digital_s995_bekensteinNatAreaSI

theorem digital_s1007_planck_frequency_squared_and_bandwidth_ratio_matches_derived :
    digital_s1007_spacetimePlanckCellSI = digital_s1003_planckVolumeFourDimSI ∧
    (∀ L₁ L₂ : ℝ, L₁ ≠ 0 → L₂ ≠ 0 →
      digital_s1003_holometerBandwidthHz L₁ / digital_s1003_holometerBandwidthHz L₂ =
        L₂ / L₁) ∧
    (digital_s1003_holometerBandwidthHz 20 = 149896229 / 20 ∧
     (149896229 / 20 : ℝ) ∈ Set.Icc (7494811 : ℝ) 7494812) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [digital_s1003_holometerBandwidthHz],
           by rw [Set.mem_Icc]; norm_num⟩,
          planckLengthTest_consistent,
          holometer_consistency⟩
  · unfold digital_s1007_spacetimePlanckCellSI digital_s987_planckTimeSqSI
      digital_s1003_planckVolumeFourDimSI
    have hc : (299792458 : ℝ) ≠ 0 := by norm_num
    field_simp [hc]
  · intro L₁ L₂ hL1 hL2
    have hc : (299792458 : ℝ) ≠ 0 := by norm_num
    have h2L1 : 2 * L₁ ≠ 0 := mul_ne_zero two_ne_zero hL1
    have h2L2 : 2 * L₂ ≠ 0 := mul_ne_zero two_ne_zero hL2
    unfold digital_s1003_holometerBandwidthHz
    field_simp [hL1, hL2, h2L1, h2L2, hc]

theorem digital_s1007_bekenstein_areal_density_and_codata_dynamic_range_matches_derived :
    (∀ A1 A2 : ℝ,
      digital_s999_bekensteinEntropyNats (A1 + A2) =
        digital_s999_bekensteinEntropyNats A1 + digital_s999_bekensteinEntropyNats A2 ∧
      digital_s999_bekensteinEntropyNats A1 =
        A1 * digital_s1007_entropyPerUnitAreaSI) ∧
    digital_s995_bekensteinNatAreaSI ∈
      Set.Icc (4 * (1616237 / 10 ^ 41 : ℝ) ^ 2) (4 * (1616273 / 10 ^ 41 : ℝ) ^ 2) ∧
    (((planck_length_codata.value + planck_length_codata.uncertainty) /
        (planck_length_codata.value - planck_length_codata.uncertainty) - 1 =
        36 / 1616237) ∧
     (36 / 1616237 : ℚ) ∈ Set.Icc (22 / 1000000 : ℚ) (23 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) := by
  have h1s := planck_length_1sigma_matches_derived
  rw [Set.mem_Icc] at h1s
  refine ⟨?_, ?_,
          ⟨by norm_num [planck_length_codata],
           by rw [Set.mem_Icc]; norm_num⟩,
          planckLengthTest_consistent,
          holometer_consistency⟩
  · intro A1 A2
    unfold digital_s999_bekensteinEntropyNats digital_s1007_entropyPerUnitAreaSI
    constructor <;> ring
  · unfold digital_s995_bekensteinNatAreaSI digital_val_planckLengthSqSI
    rw [Set.mem_Icc]
    constructor <;> linarith [h1s.1, h1s.2]

theorem digital_s1011_sphere_nats_matches_derived :
    digital_s999_bekensteinEntropyNats digital_s991_planckSphereAreaSI = Real.pi ∧
    digital_s995_bekensteinNatAreaSI * digital_s1007_entropyPerUnitAreaSI = 1 ∧
    (∀ n : ℝ,
      digital_s999_bekensteinEntropyNats (n * digital_s991_planckSphereAreaSI) =
        n * Real.pi) ∧
    (planck_length_codata.value / planck_length_codata.uncertainty) ^ 2 ∈
      Set.Icc (8062593287 : ℚ) 8062593288 ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  have hlp : digital_val_planckLengthSqSI ≠ 0 :=
    ne_of_gt (by unfold digital_val_planckLengthSqSI; positivity)
  refine ⟨?_, ?_, ?_,
          by rw [Set.mem_Icc]; norm_num [planck_length_codata],
          planckLengthTest_consistent⟩
  · unfold digital_s999_bekensteinEntropyNats digital_s991_planckSphereAreaSI
      digital_s995_bekensteinNatAreaSI
    field_simp [hlp]
  · unfold digital_s1007_entropyPerUnitAreaSI digital_s995_bekensteinNatAreaSI
    field_simp [hlp]
  · intro n
    unfold digital_s999_bekensteinEntropyNats digital_s991_planckSphereAreaSI
      digital_s995_bekensteinNatAreaSI
    field_simp [hlp]

theorem digital_s1011_holo_cell_matches_derived :
    (∀ L : ℝ, digital_val_planckLengthSqSI ≠ 0 →
      (digital_s987_holographicShearVarianceSq L) ^ 2 /
        digital_s1003_planckVolumeFourDimSI = L ^ 4) ∧
    (digital_s987_planckTimeSqSI ≠ 0 →
      digital_s1007_spacetimePlanckCellSI / digital_s987_planckTimeSqSI =
        (299792458 : ℝ) ^ 2 * digital_val_planckLengthSqSI) ∧
    ((hogan_holographic_noise_prediction.value / holometer_null_result.uncertainty) ^ 2 =
       529 / 25 ∧
     (529 / 25 : ℚ) ∈ Set.Icc (21 : ℚ) 22) ∧
    ((hogan_holographic_noise_prediction.value / holometer_null_result.uncertainty) ^ 2 - 3 ^ 2 =
       304 / 25 ∧
     (304 / 25 : ℚ) ∈ Set.Icc (12 : ℚ) 13) ∧
    TestablePrediction.isConsistent (alpha := HolographicNoiseTest) ∧
    TestablePrediction.isConsistent (alpha := PlanckLengthTest) := by
  refine ⟨?_, ?_,
          ⟨by norm_num [hogan_holographic_noise_prediction, holometer_null_result],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [hogan_holographic_noise_prediction, holometer_null_result],
           by rw [Set.mem_Icc]; norm_num⟩,
          holometer_consistency,
          planckLengthTest_consistent⟩
  · intro L hlp
    unfold digital_s987_holographicShearVarianceSq digital_s1003_planckVolumeFourDimSI
    field_simp [hlp]
  · intro htp
    unfold digital_s1007_spacetimePlanckCellSI
    field_simp [htp]

assert_pure_kernel planck_length_band_matches_derived
assert_pure_kernel planck_length_1sigma_matches_derived
assert_pure_kernel digital_val_planck_scale_rescaled_matches_derived
assert_pure_kernel digital_val_holometer_hogan_exclusion_matches_derived
assert_pure_kernel digital_s987_planck_time_squared_matches_derived
assert_pure_kernel digital_s987_holometer_arm_variance_and_quadrature_matches_derived
assert_pure_kernel digital_s991_planck_sphere_area_pi_cancellation_matches_derived
assert_pure_kernel digital_s991_holometer_arm_scaling_and_snr_margin_matches_derived
assert_pure_kernel digital_s995_bekenstein_nat_area_and_codata_precision_matches_derived
assert_pure_kernel digital_s995_holometer_arm_difference_and_hogan_chi_sq_matches_derived
assert_pure_kernel digital_s999_bekenstein_nat_entropy_from_area_and_codata_snr_matches_derived
assert_pure_kernel digital_s999_holometer_round_trip_light_time_and_hogan_ratio_matches_derived
assert_pure_kernel digital_s1003_planck_four_volume_and_codata_variance_matches_derived
assert_pure_kernel digital_s1003_holometer_bandwidth_reciprocity_and_40m_frequency_matches_derived
assert_pure_kernel digital_s1007_planck_frequency_squared_and_bandwidth_ratio_matches_derived
assert_pure_kernel digital_s1007_bekenstein_areal_density_and_codata_dynamic_range_matches_derived
assert_pure_kernel digital_s1011_sphere_nats_matches_derived
assert_pure_kernel digital_s1011_holo_cell_matches_derived

end PhysProof
