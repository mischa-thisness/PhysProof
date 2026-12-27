import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Geontropic Interferometry Test — Pixellon Eq. 2-3 scaling and QUEST 2025 displacement fence. -/

set_option linter.style.longLine false

noncomputable section

namespace PhysProof.Validation.QuantumGravity.GeontropicInterferometryTest

def speedOfLightSI : ℚ := 299792458

def planckLengthUnreducedSI : ℚ := 1616255 / 10 ^ 41

def planckLengthReducedGQuEST : ℚ := 81 / 10 ^ 36

def questArmLengthMeters : ℚ := 183 / 100

def gquestArmLengthMeters : ℚ := 5

def questDisplacementASDCentral : ℚ := 3 / 10 ^ 20

def questDisplacementASDLow : ℚ := (85 / 100) * (25 / 10 ^ 21)

def questDisplacementASDHigh : ℚ := (115 / 100) * (35 / 10 ^ 21)

def questCrossCorrDisplacementPSD : Measurement where
  experimentName := "QUEST 1.83 m co-located interferometer cross-correlated displacement PSD sensitivity (13-80 MHz, 10^4 s, 1-sig-fig 3e-20 m/sqrt(Hz) with 15% calibration error)"
  source := "Patra et al. (QUEST Collaboration), Phys. Rev. Lett. 135, 101402 (2025), arXiv:2410.09175v2"
  doi := "10.1103/61j9-cjkk"
  year := 2025
  value := (questDisplacementASDLow ^ 2 + questDisplacementASDHigh ^ 2) / 2
  uncertainty := (questDisplacementASDHigh ^ 2 - questDisplacementASDLow ^ 2) / 2
  uncertainty_nonneg := by norm_num [questDisplacementASDLow, questDisplacementASDHigh]
  dimension := ⟨2, 0, 1, 0, 0, 0, 0⟩

def gquestEq3PublishedDisplacementPSD : TheoryValue where
  quantityName := "GQuEST 5 m pixellon peak displacement PSD 2-sig-fig rounding band for printed 2.9e-22 m/sqrt(Hz) at alpha = 1 (Eq. 3)"
  source := "Vermeulen et al. (GQuEST Collaboration), Phys. Rev. X 15, 011034 (2025), arXiv:2404.07524"
  doi := "10.1103/PhysRevX.15.011034"
  year := 2025
  value := ((285 / 10 ^ 24) ^ 2 + (295 / 10 ^ 24) ^ 2) / 2
  uncertainty := ((295 / 10 ^ 24) ^ 2 - (285 / 10 ^ 24) ^ 2) / 2
  uncertainty_nonneg := by norm_num
  dimension := ⟨2, 0, 1, 0, 0, 0, 0⟩

def pixellonVariance (α lp L : ℝ) : ℝ :=
  α * lp * L / (4 * Real.pi)

def pixellonDisplacementPSD (α lp L c : ℝ) : ℝ :=
  α * lp * L ^ 2 / (8 * Real.pi ^ 2 * c)

def pixellonStrainPSD (α lp c : ℝ) : ℝ :=
  α * lp / (8 * Real.pi ^ 2 * c)

theorem pixellonDisplacementPSD_eq_variance_mul_lightTime (α lp L c : ℝ) :
    pixellonDisplacementPSD α lp L c = pixellonVariance α lp L * (L / (2 * Real.pi * c)) := by
  unfold pixellonDisplacementPSD pixellonVariance
  ring

theorem pixellonStrainPSD_scale_invariant (α lp L c : ℝ) (hL : L ≠ 0) (hc : 0 < c) :
    pixellonDisplacementPSD α lp L c / L ^ 2 = pixellonStrainPSD α lp c := by
  unfold pixellonDisplacementPSD pixellonStrainPSD
  have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL
  have hcne : c ≠ 0 := hc.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hL2, hcne, hpi]

theorem pixellonDisplacementPSD_nonneg (α lp L c : ℝ)
    (hα : 0 ≤ α) (hlp : 0 ≤ lp) (hc : 0 < c) :
    0 ≤ pixellonDisplacementPSD α lp L c := by
  unfold pixellonDisplacementPSD
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

theorem pixellonDisplacementPSD_zero_when_alpha_zero (lp L c : ℝ) :
    pixellonDisplacementPSD 0 lp L c = 0 := by
  unfold pixellonDisplacementPSD
  simp

theorem reduced_vs_unreduced_planck_length_square_ratio :
    let ratioSq := ((planckLengthReducedGQuEST : ℝ) / (planckLengthUnreducedSI : ℝ)) ^ 2
    251 / 10 < ratioSq ∧ ratioSq < 252 / 10 ∧
    251 / 10 < 8 * Real.pi ∧ 8 * Real.pi < 252 / 10 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨?_, ?_, by linarith, by linarith⟩
  · norm_num [planckLengthReducedGQuEST, planckLengthUnreducedSI]
  · norm_num [planckLengthReducedGQuEST, planckLengthUnreducedSI]

structure PixellonStrainBenchmark where
  strainASDBenchmark : ℝ
  strainASDBenchmark_pos : 0 < strainASDBenchmark
  planckLength : ℝ
  planckLength_pos : 0 < planckLength
  lightSpeed : ℝ
  lightSpeed_pos : 0 < lightSpeed

def PixellonStrainBenchmark.maxAlpha (E : PixellonStrainBenchmark) : ℝ :=
  8 * Real.pi ^ 2 * E.lightSpeed * E.strainASDBenchmark ^ 2 / E.planckLength

theorem alpha_upper_bound_of_strain_limit
    (E : PixellonStrainBenchmark) (α : ℝ)
    (hmodel : pixellonStrainPSD α E.planckLength E.lightSpeed ≤ E.strainASDBenchmark ^ 2) :
    α ≤ E.maxAlpha := by
  unfold pixellonStrainPSD at hmodel
  unfold PixellonStrainBenchmark.maxAlpha
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : 0 < 8 * Real.pi ^ 2 * E.lightSpeed := by
    have hc := E.lightSpeed_pos
    positivity
  have h1 : α * E.planckLength ≤ E.strainASDBenchmark ^ 2 * (8 * Real.pi ^ 2 * E.lightSpeed) :=
    (div_le_iff₀ hdenom).mp hmodel
  rw [le_div_iff₀ E.planckLength_pos]
  linarith

theorem pixellon_quantitative_exclusion
    (E : PixellonStrainBenchmark) (α₀ α : ℝ)
    (hbelow : E.strainASDBenchmark ^ 2 < pixellonStrainPSD α₀ E.planckLength E.lightSpeed)
    (hge : α₀ ≤ α) :
    ¬ (pixellonStrainPSD α E.planckLength E.lightSpeed ≤ E.strainASDBenchmark ^ 2) := by
  intro hle
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmono : pixellonStrainPSD α₀ E.planckLength E.lightSpeed ≤
      pixellonStrainPSD α E.planckLength E.lightSpeed := by
    unfold pixellonStrainPSD
    have hcoeff : 0 ≤ E.planckLength / (8 * Real.pi ^ 2 * E.lightSpeed) := by
      have hlp := E.planckLength_pos
      have hc := E.lightSpeed_pos
      positivity
    have h1 : α₀ * (E.planckLength / (8 * Real.pi ^ 2 * E.lightSpeed)) ≤
        α * (E.planckLength / (8 * Real.pi ^ 2 * E.lightSpeed)) :=
      mul_le_mul_of_nonneg_right hge hcoeff
    simpa [mul_div_assoc] using h1
  linarith

def subSignalThresholdBenchmark : PixellonStrainBenchmark where
  strainASDBenchmark := 58 / 10 ^ 24
  strainASDBenchmark_pos := by norm_num
  planckLength := (planckLengthReducedGQuEST : ℝ)
  planckLength_pos := by norm_num [planckLengthReducedGQuEST]
  lightSpeed := (speedOfLightSI : ℝ)
  lightSpeed_pos := by norm_num [speedOfLightSI]

theorem alpha_one_strain_psd_band :
    (58 / 10 ^ 24 : ℝ) ^ 2 <
      pixellonStrainPSD 1 (planckLengthReducedGQuEST : ℝ) (speedOfLightSI : ℝ) ∧
    pixellonStrainPSD 1 (planckLengthReducedGQuEST : ℝ) (speedOfLightSI : ℝ) <
      (59 / 10 ^ 24 : ℝ) ^ 2 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.870 : ℝ) := by nlinarith
  have hdenom : (0 : ℝ) < 8 * Real.pi ^ 2 * (speedOfLightSI : ℝ) := by
    have hc : (0 : ℝ) < (speedOfLightSI : ℝ) := by norm_num [speedOfLightSI]
    nlinarith
  unfold pixellonStrainPSD
  constructor
  · rw [lt_div_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, speedOfLightSI]
    nlinarith
  · rw [div_lt_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, speedOfLightSI]
    nlinarith

theorem gquest_eq3_5m_displacement_psd_in_published_interval :
    pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
      (gquestArmLengthMeters : ℝ) (speedOfLightSI : ℝ) ∈
      gquestEq3PublishedDisplacementPSD.interval := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.870 : ℝ) := by nlinarith
  have hdenom : (0 : ℝ) < 8 * Real.pi ^ 2 * (speedOfLightSI : ℝ) := by
    have hc : (0 : ℝ) < (speedOfLightSI : ℝ) := by norm_num [speedOfLightSI]
    nlinarith
  unfold TheoryValue.interval gquestEq3PublishedDisplacementPSD pixellonDisplacementPSD
  dsimp only
  constructor
  · rw [le_div_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, gquestArmLengthMeters, speedOfLightSI]
    nlinarith
  · rw [div_le_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, gquestArmLengthMeters, speedOfLightSI]
    nlinarith

theorem quest_2025_displacement_psd_strictly_above_alpha_one :
    let peakAlphaOne :=
      pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
        (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ)
    (questDisplacementASDCentral : ℝ) ^ 2 ∈ questCrossCorrDisplacementPSD.interval ∧
    (∀ s ∈ questCrossCorrDisplacementPSD.interval, 39000 * peakAlphaOne < s) ∧
    ¬ questCrossCorrDisplacementPSD.consistentWith (Set.Iic peakAlphaOne) := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hdenom : (0 : ℝ) < 8 * Real.pi ^ 2 * (speedOfLightSI : ℝ) := by
    have hc : (0 : ℝ) < (speedOfLightSI : ℝ) := by norm_num [speedOfLightSI]
    nlinarith
  have hlow_gt :
      39000 * pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
        (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ) <
      (questDisplacementASDLow : ℝ) ^ 2 := by
    unfold pixellonDisplacementPSD
    have hmul : 39000 *
        (1 * (planckLengthReducedGQuEST : ℝ) * (questArmLengthMeters : ℝ) ^ 2 /
          (8 * Real.pi ^ 2 * (speedOfLightSI : ℝ))) =
        (39000 * (planckLengthReducedGQuEST : ℝ) * (questArmLengthMeters : ℝ) ^ 2) /
          (8 * Real.pi ^ 2 * (speedOfLightSI : ℝ)) := by ring
    rw [hmul, div_lt_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, questArmLengthMeters, speedOfLightSI,
      questDisplacementASDLow]
    nlinarith
  have hmem_central :
      (questDisplacementASDCentral : ℝ) ^ 2 ∈ questCrossCorrDisplacementPSD.interval := by
    unfold Measurement.interval questCrossCorrDisplacementPSD
    dsimp only
    constructor <;> norm_num [questDisplacementASDCentral, questDisplacementASDLow,
      questDisplacementASDHigh]
  have hall : ∀ s ∈ questCrossCorrDisplacementPSD.interval,
      39000 * pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
        (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ) < s := by
    intro s hs
    have hlo : (questDisplacementASDLow : ℝ) ^ 2 ≤ s := by
      have h1 := hs.1
      unfold questCrossCorrDisplacementPSD at h1
      dsimp only at h1
      have hEq : (((questDisplacementASDLow ^ 2 + questDisplacementASDHigh ^ 2) / 2 : ℚ) : ℝ) -
          (((questDisplacementASDHigh ^ 2 - questDisplacementASDLow ^ 2) / 2 : ℚ) : ℝ) =
          (questDisplacementASDLow : ℝ) ^ 2 := by
        push_cast; ring
      linarith
    linarith
  have hnot_cons : ¬ questCrossCorrDisplacementPSD.consistentWith
      (Set.Iic (pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
        (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ))) := by
    intro hsub
    have hle : (questDisplacementASDCentral : ℝ) ^ 2 ≤
        pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
          (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ) := hsub hmem_central
    have hpos : 0 < pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
        (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ) := by
      unfold pixellonDisplacementPSD
      have hlp : (0 : ℝ) < (planckLengthReducedGQuEST : ℝ) := by
        norm_num [planckLengthReducedGQuEST]
      have hL : (0 : ℝ) < (questArmLengthMeters : ℝ) := by norm_num [questArmLengthMeters]
      positivity
    have hgt := hall _ hmem_central
    linarith
  exact ⟨hmem_central, hall, hnot_cons⟩

theorem quest_2025_nominal_peak_ratio_band :
    let ratio := (questDisplacementASDCentral : ℝ) ^ 2 /
      pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
        (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ)
    75000 < ratio ∧ ratio < 82000 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  have hpi2_lo : (9.869 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (9.870 : ℝ) := by nlinarith
  have hpeak_pos : 0 < pixellonDisplacementPSD 1 (planckLengthReducedGQuEST : ℝ)
      (questArmLengthMeters : ℝ) (speedOfLightSI : ℝ) := by
    unfold pixellonDisplacementPSD
    have hlp : (0 : ℝ) < (planckLengthReducedGQuEST : ℝ) := by
      norm_num [planckLengthReducedGQuEST]
    have hL : (0 : ℝ) < (questArmLengthMeters : ℝ) := by norm_num [questArmLengthMeters]
    have hc : (0 : ℝ) < (speedOfLightSI : ℝ) := by norm_num [speedOfLightSI]
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hdenom : (0 : ℝ) < 8 * Real.pi ^ 2 * (speedOfLightSI : ℝ) := by
    have hc : (0 : ℝ) < (speedOfLightSI : ℝ) := by norm_num [speedOfLightSI]
    nlinarith
  dsimp only
  constructor
  · rw [lt_div_iff₀ hpeak_pos]
    unfold pixellonDisplacementPSD
    have hmul : (75000 : ℝ) *
        (1 * (planckLengthReducedGQuEST : ℝ) * (questArmLengthMeters : ℝ) ^ 2 /
          (8 * Real.pi ^ 2 * (speedOfLightSI : ℝ))) =
        (75000 * (planckLengthReducedGQuEST : ℝ) * (questArmLengthMeters : ℝ) ^ 2) /
          (8 * Real.pi ^ 2 * (speedOfLightSI : ℝ)) := by ring
    rw [hmul, div_lt_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, questArmLengthMeters, speedOfLightSI,
      questDisplacementASDCentral]
    nlinarith
  · rw [div_lt_iff₀ hpeak_pos]
    unfold pixellonDisplacementPSD
    have hmul : (82000 : ℝ) *
        (1 * (planckLengthReducedGQuEST : ℝ) * (questArmLengthMeters : ℝ) ^ 2 /
          (8 * Real.pi ^ 2 * (speedOfLightSI : ℝ))) =
        (82000 * (planckLengthReducedGQuEST : ℝ) * (questArmLengthMeters : ℝ) ^ 2) /
          (8 * Real.pi ^ 2 * (speedOfLightSI : ℝ)) := by ring
    rw [hmul, lt_div_iff₀ hdenom]
    norm_num [planckLengthReducedGQuEST, questArmLengthMeters, speedOfLightSI,
      questDisplacementASDCentral]
    nlinarith

theorem sub_signal_benchmark_dual_polar_control :
    pixellonStrainPSD (1 / 2) subSignalThresholdBenchmark.planckLength
        subSignalThresholdBenchmark.lightSpeed ≤
      subSignalThresholdBenchmark.strainASDBenchmark ^ 2 ∧
    (∀ α : ℝ, 1 ≤ α →
      ¬ (pixellonStrainPSD α subSignalThresholdBenchmark.planckLength
          subSignalThresholdBenchmark.lightSpeed ≤
        subSignalThresholdBenchmark.strainASDBenchmark ^ 2)) := by
  constructor
  · have hhi := alpha_one_strain_psd_band.2
    have hhalf :
        pixellonStrainPSD (1 / 2) subSignalThresholdBenchmark.planckLength
          subSignalThresholdBenchmark.lightSpeed =
        (1 / 2 : ℝ) *
          pixellonStrainPSD 1 (planckLengthReducedGQuEST : ℝ) (speedOfLightSI : ℝ) := by
      unfold pixellonStrainPSD subSignalThresholdBenchmark
      dsimp only
      ring
    rw [hhalf]
    unfold subSignalThresholdBenchmark
    dsimp only
    nlinarith
  · intro α hα
    exact pixellon_quantitative_exclusion subSignalThresholdBenchmark 1 α
      alpha_one_strain_psd_band.1 hα

assert_pure_kernel pixellonDisplacementPSD_eq_variance_mul_lightTime
assert_pure_kernel pixellonStrainPSD_scale_invariant
assert_pure_kernel pixellonDisplacementPSD_nonneg
assert_pure_kernel pixellonDisplacementPSD_zero_when_alpha_zero
assert_pure_kernel reduced_vs_unreduced_planck_length_square_ratio
assert_pure_kernel alpha_upper_bound_of_strain_limit
assert_pure_kernel pixellon_quantitative_exclusion
assert_pure_kernel alpha_one_strain_psd_band
assert_pure_kernel gquest_eq3_5m_displacement_psd_in_published_interval
assert_pure_kernel quest_2025_displacement_psd_strictly_above_alpha_one
assert_pure_kernel quest_2025_nominal_peak_ratio_band
assert_pure_kernel sub_signal_benchmark_dual_polar_control

end PhysProof.Validation.QuantumGravity.GeontropicInterferometryTest
