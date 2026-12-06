import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.CosmologyGravity.BlackHoleTest
import PhysProof.Util.AssertPureKernel

/-! Black Hole Shadows — EHT M87* & Sgr A* vs Kerr Geometry — Three black-hole-shadow benchmarks confronting Kerr general relativity with millimeter-VLBI measurements. -/

set_option linter.style.longLine false

namespace PhysProof

def eht_m87_2019_ring_diameter_uas : Measurement where
  experimentName := "EHT 2019 M87* ring angular diameter (μas)"
  source := "EHT Collaboration, ApJL 875, L1 (2019)"
  doi := "10.3847/2041-8213/ab0ec7"
  year := 2019
  value := 42
  uncertainty := 3
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def eht_sgr_a_2022_ring_diameter_uas : Measurement where
  experimentName := "EHT 2022 Sgr A* ring angular diameter (μas)"
  source := "EHT Collaboration, ApJL 930, L12 (2022)"
  doi := "10.3847/2041-8213/ac6674"
  year := 2022
  value := 518 / 10
  uncertainty := 23 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def kerr_shadow_radius_coefficient : Measurement where
  experimentName := "Kerr shadow coefficient √27 ≈ 5.196 (Schwarzschild)"
  source := "Bardeen 1973 Black Holes (Les Houches); Synge MNRAS 131, 463 (1966)"
  doi := "10.1093/mnras/131.3.463"
  year := 1966
  value := 5196 / 1000
  uncertainty := 5 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem eht_m87_2019_ring_diameter_uas_value :
    (eht_m87_2019_ring_diameter_uas.value : ℝ) = 42 := by
  simp [eht_m87_2019_ring_diameter_uas]

theorem eht_sgr_a_2022_ring_diameter_uas_value :
    (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) = 518 / 10 := by
  simp [eht_sgr_a_2022_ring_diameter_uas]

theorem kerr_shadow_radius_coefficient_value :
    (kerr_shadow_radius_coefficient.value : ℝ) = 5196 / 1000 := by
  simp [kerr_shadow_radius_coefficient]

theorem m87_smaller_than_sgr_a_in_uas :
    (eht_m87_2019_ring_diameter_uas.value : ℝ) <
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) := by
  simp [eht_m87_2019_ring_diameter_uas, eht_sgr_a_2022_ring_diameter_uas]
  norm_num

theorem kerr_coefficient_in_physical_band :
    (5 : ℝ) ≤ (kerr_shadow_radius_coefficient.value : ℝ) ∧
    (kerr_shadow_radius_coefficient.value : ℝ) ≤ 6 := by
  simp [kerr_shadow_radius_coefficient]
  refine ⟨?_, ?_⟩ <;> norm_num

theorem eht_measurements_positive :
    (0 : ℝ) < (eht_m87_2019_ring_diameter_uas.value : ℝ) ∧
    (0 : ℝ) < (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · simp only [eht_m87_2019_ring_diameter_uas]; norm_num
  · simp only [eht_sgr_a_2022_ring_diameter_uas]; norm_num

inductive EHTM872019Test : Type
inductive EHTSgrA2022Test : Type
inductive KerrShadowCoefficientTest : Type

noncomputable instance : TestablePrediction EHTM872019Test where
  theoreticalBound := Set.Icc 30 55
  measurement := eht_m87_2019_ring_diameter_uas

noncomputable instance : TestablePrediction EHTSgrA2022Test where
  theoreticalBound := Set.Icc 40 60
  measurement := eht_sgr_a_2022_ring_diameter_uas

noncomputable instance : TestablePrediction KerrShadowCoefficientTest where
  theoreticalBound := Set.Icc (518/100) (521/100)
  measurement := kerr_shadow_radius_coefficient

theorem ehtM872019Test_consistent :
    TestablePrediction.isConsistent (alpha := EHTM872019Test) := by
  change eht_m87_2019_ring_diameter_uas.consistentWith (Set.Icc 30 55)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [eht_m87_2019_ring_diameter_uas] <;> norm_num

theorem ehtSgrA2022Test_consistent :
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  change eht_sgr_a_2022_ring_diameter_uas.consistentWith (Set.Icc 40 60)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [eht_sgr_a_2022_ring_diameter_uas] <;> norm_num

theorem kerrShadowCoefficientTest_consistent :
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) := by
  change kerr_shadow_radius_coefficient.consistentWith
         (Set.Icc (518/100) (521/100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [kerr_shadow_radius_coefficient] <;> norm_num

theorem kerr_shadow_coefficient_in_sqrt27_band :
    Real.sqrt 27 ∈ Set.Icc (518 / 100 : ℝ) (521 / 100) := by
  rw [Set.mem_Icc]
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num), le_of_lt ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem kerr_shadow_coefficient_matches_derived :
    Real.sqrt 27 ∈ Set.Icc (518 / 100 : ℝ) (521 / 100) ∧
      TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) :=
  ⟨kerr_shadow_coefficient_in_sqrt27_band, kerrShadowCoefficientTest_consistent⟩

theorem kerr_shadow_coefficient_in_measured_sigma_band :
    Real.sqrt 27 ∈ Set.Icc (5191 / 1000 : ℝ) (5201 / 1000) := by
  rw [Set.mem_Icc]
  refine ⟨Real.le_sqrt_of_sq_le (by norm_num), le_of_lt ?_⟩
  rw [Real.sqrt_lt' (by norm_num)]
  norm_num

theorem m87_hyper_diameter_falsified :
    ¬ (eht_m87_2019_ring_diameter_uas.consistentWith (Set.Ici (100 : ℝ))) := by
  intro h
  have hval : (eht_m87_2019_ring_diameter_uas.value : ℝ) ∈
      eht_m87_2019_ring_diameter_uas.interval :=
    eht_m87_2019_ring_diameter_uas.value_mem_interval
  have hin : (eht_m87_2019_ring_diameter_uas.value : ℝ) ∈ Set.Ici (100 : ℝ) :=
    h hval
  simp [Set.mem_Ici, eht_m87_2019_ring_diameter_uas] at hin
  norm_num at hin

theorem sgr_a_over_m87_ratio_in_coincidence_band :
    (eht_sgr_a_2022_ring_diameter_uas.value : ℚ) /
      eht_m87_2019_ring_diameter_uas.value ∈ Set.Icc ((11 : ℚ)/10) (13/10) := by
  simp [eht_sgr_a_2022_ring_diameter_uas, eht_m87_2019_ring_diameter_uas]
  refine ⟨?_, ?_⟩ <;> norm_num

theorem m87_kerr_implied_ratio_long_chain :
    ((eht_m87_2019_ring_diameter_uas.value : ℝ) +
       (eht_m87_2019_ring_diameter_uas.uncertainty : ℝ)) ≤
    9 * ((kerr_shadow_radius_coefficient.value : ℝ) -
         (kerr_shadow_radius_coefficient.uncertainty : ℝ)) := by
  have h_m87_val := eht_m87_2019_ring_diameter_uas_value
  have h_kerr_val := kerr_shadow_radius_coefficient_value
  have h_m87_unc : (eht_m87_2019_ring_diameter_uas.uncertainty : ℝ) = 3 := by
    simp [eht_m87_2019_ring_diameter_uas]
  have h_kerr_unc : (kerr_shadow_radius_coefficient.uncertainty : ℝ) = 5 / 1000 := by
    simp [kerr_shadow_radius_coefficient]
  rw [h_m87_val, h_kerr_val, h_m87_unc, h_kerr_unc]
  norm_num

theorem eht_shadow_shared_literal_co_lock :
    m87_shadow_diameter.value = eht_m87_2019_ring_diameter_uas.value ∧
    m87_shadow_diameter.uncertainty = eht_m87_2019_ring_diameter_uas.uncertainty ∧
    sgra_shadow_diameter.value = eht_sgr_a_2022_ring_diameter_uas.value ∧
    sgra_shadow_diameter.uncertainty =
      eht_sgr_a_2022_ring_diameter_uas.uncertainty := by
  refine ⟨rfl, rfl, rfl, rfl⟩

theorem kerr_diameter_coefficient_not_in_radius_band :
    2 * Real.sqrt 27 ∉ Set.Icc (518 / 100 : ℝ) (521 / 100) ∧
    2 * Real.sqrt 27 ∈ Set.Icc (1038 / 100 : ℝ) (1040 / 100) := by
  have hlo : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  refine ⟨?_, ?_⟩
  · rw [Set.mem_Icc]
    rintro ⟨_, hup⟩
    linarith
  · rw [Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

theorem eht_band_nesting_mono_lock :
    Set.Icc (38 : ℝ) 46 ⊆ Set.Icc (30 : ℝ) 55 ∧
    Set.Icc (47 : ℝ) 56 ⊆ Set.Icc (40 : ℝ) 60 ∧
    eht_m87_2019_ring_diameter_uas.consistentWith (Set.Icc (30 : ℝ) 55) ∧
    eht_sgr_a_2022_ring_diameter_uas.consistentWith (Set.Icc (40 : ℝ) 60) := by
  have h_nest_m87 : Set.Icc (38 : ℝ) 46 ⊆ Set.Icc (30 : ℝ) 55 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  have h_nest_sgra : Set.Icc (47 : ℝ) 56 ⊆ Set.Icc (40 : ℝ) 60 :=
    Set.Icc_subset_Icc (by norm_num) (by norm_num)
  exact ⟨h_nest_m87, h_nest_sgra,
    Measurement.consistentWith_mono m87_shadow_consistent_with_gr h_nest_m87,
    Measurement.consistentWith_mono sgra_shadow_consistent_with_gr h_nest_sgra⟩

def m87_theta_g : ℚ := 38 / 10

theorem m87_ring_bands_backed_by_kerr_thetag :
    2 * Real.sqrt 27 * (m87_theta_g : ℝ) ∈ Set.Icc (38 : ℝ) 46 ∧
    ∀ θ : ℝ, θ ∈ Set.Icc ((m87_theta_g : ℝ) - 4/10) ((m87_theta_g : ℝ) + 4/10) →
      2 * Real.sqrt 27 * θ ∈ Set.Icc (30 : ℝ) 55 := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor
  · simp only [m87_theta_g, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [h1, h2]
  · intro θ hθ
    simp only [m87_theta_g, Set.mem_Icc] at hθ ⊢
    push_cast at hθ
    obtain ⟨hlo, hhi⟩ := hθ
    constructor <;> nlinarith [h1, h2, hlo, hhi]

theorem bh_shadow_m87_thetag_band_matches_derived :
    2 * Real.sqrt 27 * (m87_theta_g : ℝ) ∈ eht_m87_2019_ring_diameter_uas.interval ∧
    (∀ θ : ℝ, θ ∈ Set.Icc ((m87_theta_g : ℝ) - 4/10) ((m87_theta_g : ℝ) + 4/10) →
      2 * Real.sqrt 27 * θ ∈ TestablePrediction.theoreticalBound (alpha := EHTM872019Test)) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    ¬ eht_m87_2019_ring_diameter_uas.consistentWith (Set.Ici (100 : ℝ)) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, m87_ring_bands_backed_by_kerr_thetag.2, ehtM872019Test_consistent,
    m87_hyper_diameter_falsified⟩
  simp only [m87_theta_g, Measurement.interval, eht_m87_2019_ring_diameter_uas, Set.mem_Icc]
  push_cast
  constructor <;> nlinarith [h1, h2]

theorem bh_shadow_sgra_thetag_co_lock_matches_derived :
    Real.sqrt 27 ∈ kerr_shadow_radius_coefficient.interval ∧
    2 * Real.sqrt 27 * (sgra_theta_g : ℝ) ∈ eht_sgr_a_2022_ring_diameter_uas.interval ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    sgra_shadow_diameter.value = eht_sgr_a_2022_ring_diameter_uas.value ∧
    sgra_shadow_diameter.uncertainty = eht_sgr_a_2022_ring_diameter_uas.uncertainty := by
  have hkerr := kerr_shadow_coefficient_in_measured_sigma_band
  have hsgra := sgra_kerr_diameter_matches_derived.2
  rw [Set.mem_Icc] at hkerr hsgra
  refine ⟨?_, ?_, kerrShadowCoefficientTest_consistent,
    ehtSgrA2022Test_consistent, eht_shadow_shared_literal_co_lock.2.2⟩
  · simp only [Measurement.interval, kerr_shadow_radius_coefficient, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hkerr.1, hkerr.2]
  · simp only [Measurement.interval, eht_sgr_a_2022_ring_diameter_uas,
      sgra_shadow_diameter, Set.mem_Icc] at hsgra ⊢
    exact hsgra

example : 2 * Real.sqrt 27 * (m87_theta_g : ℝ) ∈ eht_m87_2019_ring_diameter_uas.interval :=
  bh_shadow_m87_thetag_band_matches_derived.1

example : 2 * Real.sqrt 27 * (sgra_theta_g : ℝ) ∈ eht_sgr_a_2022_ring_diameter_uas.interval :=
  bh_shadow_sgra_thetag_co_lock_matches_derived.2.1

noncomputable def bhshad_w7_bardeenCriticalImpact : ℝ :=
  Real.sqrt 27

noncomputable def bhshad_w7_shadowDiameterCoeff : ℝ :=
  2 * bhshad_w7_bardeenCriticalImpact

noncomputable def bhshad_w7_kerrRingPrediction (theta_g : ℝ) : ℝ :=
  bhshad_w7_shadowDiameterCoeff * theta_g

theorem bhshad_w7_bardeen_impact_and_m87_scale_matches_derived :
    bhshad_w7_bardeenCriticalImpact ^ 2 = 27 ∧
    (∀ θ : ℝ, bhshad_w7_kerrRingPrediction θ = bh_val_kerrShadowDiameter θ) ∧
    |bhshad_w7_bardeenCriticalImpact - (kerr_shadow_radius_coefficient.value : ℝ)| ≤ 1 / 1000 ∧
    bhshad_w7_shadowDiameterCoeff ∉
      TestablePrediction.theoreticalBound (alpha := KerrShadowCoefficientTest) ∧
    bhshad_w7_shadowDiameterCoeff ∈ Set.Icc (1038 / 100 : ℝ) (1040 / 100) ∧
    ((eht_m87_2019_ring_diameter_uas.value : ℝ) +
       (eht_m87_2019_ring_diameter_uas.uncertainty : ℝ)) ≤
      9 * ((kerr_shadow_radius_coefficient.value : ℝ) -
           (kerr_shadow_radius_coefficient.uncertainty : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) := by
  have hlo : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨Real.sq_sqrt (by norm_num), ?_, ?_,
    kerr_diameter_coefficient_not_in_radius_band.1,
    kerr_diameter_coefficient_not_in_radius_band.2,
    m87_kerr_implied_ratio_long_chain,
    kerrShadowCoefficientTest_consistent,
    ehtM872019Test_consistent⟩
  · intro θ
    rfl
  · unfold bhshad_w7_bardeenCriticalImpact
    simp only [kerr_shadow_radius_coefficient]
    push_cast
    rw [abs_le]
    constructor <;> linarith [hlo, hhi]

theorem bhshad_w7_sgra_thetag_sweep_and_nesting_matches_derived :
    (∀ θ : ℝ, θ ∈ Set.Icc ((sgra_theta_g : ℝ) - 1 / 10) ((sgra_theta_g : ℝ) + 1 / 10) →
      bhshad_w7_kerrRingPrediction θ ∈
        TestablePrediction.theoreticalBound (alpha := SgrAShadowTest) ∧
      bhshad_w7_kerrRingPrediction θ ∈
        TestablePrediction.theoreticalBound (alpha := EHTSgrA2022Test)) ∧
    bhshad_w7_kerrRingPrediction (sgra_theta_g : ℝ) /
      bhshad_w7_kerrRingPrediction (m87_theta_g : ℝ) = 205 / 152 ∧
    (eht_sgr_a_2022_ring_diameter_uas.value : ℚ) /
      eht_m87_2019_ring_diameter_uas.value ∈ Set.Icc ((11 : ℚ) / 10) (13 / 10) ∧
    (Set.Icc (38 : ℝ) 46 ⊆ Set.Icc (30 : ℝ) 55 ∧
     Set.Icc (47 : ℝ) 56 ⊆ Set.Icc (40 : ℝ) 60) ∧
    (m87_shadow_diameter.value = eht_m87_2019_ring_diameter_uas.value ∧
     sgra_shadow_diameter.value = eht_sgr_a_2022_ring_diameter_uas.value) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : (0 : ℝ) < 2 * Real.sqrt 27 := by linarith [h1]
  refine ⟨?_, ?_, sgr_a_over_m87_ratio_in_coincidence_band,
    ⟨eht_band_nesting_mono_lock.1, eht_band_nesting_mono_lock.2.1⟩,
    ⟨eht_shadow_shared_literal_co_lock.1, eht_shadow_shared_literal_co_lock.2.2.1⟩,
    ehtSgrA2022Test_consistent⟩
  · intro θ hθ
    change 2 * Real.sqrt 27 * θ ∈ Set.Icc (47 : ℝ) 56 ∧
      2 * Real.sqrt 27 * θ ∈ Set.Icc (40 : ℝ) 60
    simp only [sgra_theta_g, Set.mem_Icc] at hθ ⊢
    push_cast at hθ
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [h1, h2, hθ.1, hθ.2]
  · unfold bhshad_w7_kerrRingPrediction bhshad_w7_shadowDiameterCoeff
      bhshad_w7_bardeenCriticalImpact
    rw [mul_div_mul_left (sgra_theta_g : ℝ) (m87_theta_g : ℝ) (ne_of_gt hpos)]
    simp [sgra_theta_g, m87_theta_g]
    norm_num

example : bhshad_w7_bardeenCriticalImpact ^ 2 = 27 :=
  bhshad_w7_bardeen_impact_and_m87_scale_matches_derived.1

example : bhshad_w7_kerrRingPrediction (sgra_theta_g : ℝ) /
    bhshad_w7_kerrRingPrediction (m87_theta_g : ℝ) = 205 / 152 :=
  bhshad_w7_sgra_thetag_sweep_and_nesting_matches_derived.2.1

noncomputable def bhshad_w12_unlensedHorizonDiameter (theta_g : ℝ) : ℝ :=
  4 * theta_g

noncomputable def bhshad_w12_fractionalShadowDeviation (d_obs theta_g : ℝ) : ℝ :=
  (d_obs - bhshad_w7_kerrRingPrediction theta_g) / bhshad_w7_kerrRingPrediction theta_g

noncomputable def bhshad_w12_squaredShadowDiameter_uas2 (theta_g : ℝ) : ℝ :=
  (bhshad_w7_kerrRingPrediction theta_g) ^ 2

theorem bhshad_w12_fractional_deviation_and_unlensed_horizon_exclusion_matches_derived :
    bhshad_w12_unlensedHorizonDiameter (m87_theta_g : ℝ) = 152 / 10 ∧
    bhshad_w12_unlensedHorizonDiameter (m87_theta_g : ℝ) ∉
      eht_m87_2019_ring_diameter_uas.interval ∧
    bhshad_w12_unlensedHorizonDiameter (sgra_theta_g : ℝ) = 41 / 2 ∧
    bhshad_w12_unlensedHorizonDiameter (sgra_theta_g : ℝ) ∉
      eht_sgr_a_2022_ring_diameter_uas.interval ∧
    (∀ theta_g : ℝ, theta_g ≠ 0 →
      bhshad_w7_kerrRingPrediction theta_g / bhshad_w12_unlensedHorizonDiameter theta_g =
        Real.sqrt 27 / 2) ∧
    |bhshad_w12_fractionalShadowDeviation
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ)| ≤ 7 / 100 ∧
    |bhshad_w12_fractionalShadowDeviation
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ)| ≤ 3 / 100 ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) := by
  have h1 : (519 / 100 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 520 / 100 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ehtM872019Test_consistent, ehtSgrA2022Test_consistent, kerrShadowCoefficientTest_consistent⟩
  · unfold bhshad_w12_unlensedHorizonDiameter
    simp [m87_theta_g]; norm_num
  · unfold bhshad_w12_unlensedHorizonDiameter
    simp only [m87_theta_g, Measurement.interval, eht_m87_2019_ring_diameter_uas, Set.mem_Icc]
    rintro ⟨hlo, _⟩; norm_num at hlo
  · unfold bhshad_w12_unlensedHorizonDiameter
    simp [sgra_theta_g]; norm_num
  · unfold bhshad_w12_unlensedHorizonDiameter
    simp only [sgra_theta_g, Measurement.interval, eht_sgr_a_2022_ring_diameter_uas, Set.mem_Icc]
    rintro ⟨hlo, _⟩; norm_num at hlo
  · intro theta_g hne
    unfold bhshad_w7_kerrRingPrediction bhshad_w7_shadowDiameterCoeff
      bhshad_w7_bardeenCriticalImpact bhshad_w12_unlensedHorizonDiameter
    field_simp [hne]
    ring
  · unfold bhshad_w12_fractionalShadowDeviation bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
    simp only [eht_m87_2019_ring_diameter_uas, m87_theta_g]
    push_cast
    have hden : (0 : ℝ) < 2 * Real.sqrt 27 * (38 / 10) := by linarith [h1]
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hden]; linarith [h1, h2]
    · rw [div_le_iff₀ hden]; linarith [h1, h2]
  · unfold bhshad_w12_fractionalShadowDeviation bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
    simp only [eht_sgr_a_2022_ring_diameter_uas, sgra_theta_g]
    push_cast
    have hden : (0 : ℝ) < 2 * Real.sqrt 27 * (5125 / 1000) := by linarith [h1]
    rw [abs_le]
    constructor
    · rw [le_div_iff₀ hden]; linarith [h1, h2]
    · rw [div_le_iff₀ hden]; linarith [h1, h2]

theorem bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived :
    (∀ theta_g : ℝ, bhshad_w12_squaredShadowDiameter_uas2 theta_g = 108 * theta_g ^ 2) ∧
    bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) = 38988 / 25 ∧
    bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) ∈
      Set.Icc ((39 : ℝ) ^ 2) ((45 : ℝ) ^ 2) ∧
    bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) = 45387 / 16 ∧
    bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) ∈
      Set.Icc ((495 / 10 : ℝ) ^ 2) ((541 / 10 : ℝ) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have h108 : ∀ theta_g : ℝ, bhshad_w12_squaredShadowDiameter_uas2 theta_g = 108 * theta_g ^ 2 := by
    intro theta_g
    unfold bhshad_w12_squaredShadowDiameter_uas2 bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
    have hsq : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
    calc
      (2 * Real.sqrt 27 * theta_g) ^ 2 = 4 * Real.sqrt 27 ^ 2 * theta_g ^ 2 := by ring
      _ = 108 * theta_g ^ 2 := by rw [hsq]; ring
  refine ⟨h108, ?_, ?_, ?_, ?_, ehtM872019Test_consistent, ehtSgrA2022Test_consistent⟩
  · rw [h108]; simp [m87_theta_g]; norm_num
  · rw [h108]; simp only [m87_theta_g, Set.mem_Icc]; push_cast; constructor <;> norm_num
  · rw [h108]; simp [sgra_theta_g]; norm_num
  · rw [h108]; simp only [sgra_theta_g, Set.mem_Icc]; push_cast; constructor <;> norm_num

example : bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) = 38988 / 25 :=
  bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.2.1

example : bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) = 45387 / 16 :=
  bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.2.2.2.1

noncomputable def bhshad_w16_inferredBardeenCoeff (d_uas theta_g : ℝ) : ℝ :=
  d_uas / (2 * theta_g)

noncomputable def bhshad_w16_shadowExcessOverHorizon (theta_g : ℝ) : ℝ :=
  bhshad_w7_kerrRingPrediction theta_g - bhshad_w12_unlensedHorizonDiameter theta_g

theorem bhshad_w16_inferred_bardeen_coeff_and_eht_intervals_matches_derived :
    (∀ theta_g : ℝ, theta_g ≠ 0 →
      bhshad_w16_inferredBardeenCoeff (bhshad_w7_kerrRingPrediction theta_g) theta_g =
        bhshad_w7_bardeenCriticalImpact) ∧
    (∀ d_obs theta_g : ℝ, theta_g ≠ 0 →
      bhshad_w16_inferredBardeenCoeff d_obs theta_g =
        bhshad_w7_bardeenCriticalImpact *
          (1 + bhshad_w12_fractionalShadowDeviation d_obs theta_g)) ∧
    bhshad_w16_inferredBardeenCoeff
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) = 105 / 19 ∧
    bhshad_w16_inferredBardeenCoeff
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) ∈
      Set.Icc (552 / 100 : ℝ) (553 / 100) ∧
    bhshad_w16_inferredBardeenCoeff
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ) = 1036 / 205 ∧
    ((5325 / 100 : ℝ) ∈ eht_sgr_a_2022_ring_diameter_uas.interval ∧
      bhshad_w16_inferredBardeenCoeff (5325 / 100 : ℝ) (sgra_theta_g : ℝ) ∈
        kerr_shadow_radius_coefficient.interval) ∧
    (∀ d ∈ eht_sgr_a_2022_ring_diameter_uas.interval,
      bhshad_w16_inferredBardeenCoeff d (sgra_theta_g : ℝ) ∈
        Set.Icc (198 / 41 : ℝ) (2164 / 410)) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have hsqrt27_ne : Real.sqrt 27 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    kerrShadowCoefficientTest_consistent, ehtM872019Test_consistent, ehtSgrA2022Test_consistent⟩
  · intro theta_g hne
    unfold bhshad_w16_inferredBardeenCoeff bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff
    field_simp [hne]
  · intro d_obs theta_g hne
    unfold bhshad_w16_inferredBardeenCoeff bhshad_w12_fractionalShadowDeviation
      bhshad_w7_kerrRingPrediction bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
    field_simp [hne, hsqrt27_ne]
    ring
  · unfold bhshad_w16_inferredBardeenCoeff
    simp [eht_m87_2019_ring_diameter_uas, m87_theta_g]; norm_num
  · unfold bhshad_w16_inferredBardeenCoeff
    simp only [eht_m87_2019_ring_diameter_uas, m87_theta_g, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · unfold bhshad_w16_inferredBardeenCoeff
    simp [eht_sgr_a_2022_ring_diameter_uas, sgra_theta_g]; norm_num
  · unfold bhshad_w16_inferredBardeenCoeff
    simp only [Measurement.interval, eht_sgr_a_2022_ring_diameter_uas,
      kerr_shadow_radius_coefficient, sgra_theta_g, Set.mem_Icc]
    push_cast; norm_num
  · intro d hd
    simp only [Measurement.interval, eht_sgr_a_2022_ring_diameter_uas,
      sgra_theta_g, bhshad_w16_inferredBardeenCoeff, Set.mem_Icc] at hd ⊢
    norm_num at hd ⊢
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

theorem bhshad_w16_lensing_excess_over_horizon_and_area_gain_matches_derived :
    (∀ theta_g : ℝ,
      bhshad_w12_unlensedHorizonDiameter theta_g +
        bhshad_w16_shadowExcessOverHorizon theta_g =
        bhshad_w7_kerrRingPrediction theta_g ∧
      bhshad_w12_squaredShadowDiameter_uas2 theta_g =
        (27 / 4 : ℝ) * (bhshad_w12_unlensedHorizonDiameter theta_g) ^ 2) ∧
    bhshad_w16_shadowExcessOverHorizon (m87_theta_g : ℝ) ∈
      Set.Icc (2428 / 100 : ℝ) (2430 / 100) ∧
    bhshad_w16_shadowExcessOverHorizon (sgra_theta_g : ℝ) ∈
      Set.Icc (3275 / 100 : ℝ) (3277 / 100) ∧
    bhshad_w12_unlensedHorizonDiameter (m87_theta_g : ℝ) <
      bhshad_w16_shadowExcessOverHorizon (m87_theta_g : ℝ) ∧
    bhshad_w12_unlensedHorizonDiameter (sgra_theta_g : ℝ) <
      bhshad_w16_shadowExcessOverHorizon (sgra_theta_g : ℝ) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h108 := bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.1
  have hm87_ex : bhshad_w16_shadowExcessOverHorizon (m87_theta_g : ℝ) ∈
      Set.Icc (2428 / 100 : ℝ) (2430 / 100) := by
    unfold bhshad_w16_shadowExcessOverHorizon bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
      bhshad_w12_unlensedHorizonDiameter
    simp only [m87_theta_g, Set.mem_Icc]
    push_cast
    constructor <;> linarith [h1, h2]
  have hsgra_ex : bhshad_w16_shadowExcessOverHorizon (sgra_theta_g : ℝ) ∈
      Set.Icc (3275 / 100 : ℝ) (3277 / 100) := by
    unfold bhshad_w16_shadowExcessOverHorizon bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
      bhshad_w12_unlensedHorizonDiameter
    simp only [sgra_theta_g, Set.mem_Icc]
    push_cast
    constructor <;> linarith [h1, h2]
  refine ⟨?_, hm87_ex, hsgra_ex, ?_, ?_, ehtM872019Test_consistent, ehtSgrA2022Test_consistent⟩
  · intro theta_g
    refine ⟨by unfold bhshad_w16_shadowExcessOverHorizon; ring, ?_⟩
    rw [h108 theta_g]
    unfold bhshad_w12_unlensedHorizonDiameter
    ring
  · rw [Set.mem_Icc] at hm87_ex
    unfold bhshad_w12_unlensedHorizonDiameter
    simp only [m87_theta_g] at hm87_ex ⊢
    push_cast at hm87_ex ⊢
    linarith [hm87_ex.1]
  · rw [Set.mem_Icc] at hsgra_ex
    unfold bhshad_w12_unlensedHorizonDiameter
    simp only [sgra_theta_g] at hsgra_ex ⊢
    push_cast at hsgra_ex ⊢
    linarith [hsgra_ex.1]

noncomputable def bhshad_w20_kerrSpinDiameterWindow (theta_g : ℝ) : Set ℝ :=
  Set.Icc ((96 / 10 : ℝ) * theta_g) (bhshad_w7_kerrRingPrediction theta_g)

noncomputable def bhshad_w20_squaredBardeenCoeff (d_uas theta_g : ℝ) : ℝ :=
  (bhshad_w16_inferredBardeenCoeff d_uas theta_g) ^ 2

theorem bhshad_w20_extremal_kerr_spin_corridor_and_bardeen_ratio_matches_derived :
    (∀ d_obs theta_g : ℝ, theta_g ≠ 0 →
      bhshad_w20_squaredBardeenCoeff (bhshad_w7_kerrRingPrediction theta_g) theta_g = 27 ∧
      4 * theta_g ^ 2 * bhshad_w20_squaredBardeenCoeff d_obs theta_g = d_obs ^ 2) ∧
    bhshad_w20_kerrSpinDiameterWindow (m87_theta_g : ℝ) ⊆
      TestablePrediction.theoreticalBound (alpha := EHTM872019Test) ∧
    bhshad_w20_kerrSpinDiameterWindow (sgra_theta_g : ℝ) ⊆
      TestablePrediction.theoreticalBound (alpha := EHTSgrA2022Test) ∧
    (∀ d ∈ eht_m87_2019_ring_diameter_uas.interval,
      bhshad_w16_inferredBardeenCoeff d (m87_theta_g : ℝ) ∈
        Set.Icc (195 / 38 : ℝ) (225 / 38)) ∧
    bhshad_w7_bardeenCriticalImpact ∈ Set.Icc (195 / 38 : ℝ) (225 / 38) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) := by
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hsq27 : Real.sqrt 27 ^ 2 = 27 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_,
    ehtM872019Test_consistent, ehtSgrA2022Test_consistent, kerrShadowCoefficientTest_consistent⟩
  · intro d_obs theta_g hne
    unfold bhshad_w20_squaredBardeenCoeff
    rw [bhshad_w16_inferred_bardeen_coeff_and_eht_intervals_matches_derived.1 theta_g hne]
    unfold bhshad_w7_bardeenCriticalImpact bhshad_w16_inferredBardeenCoeff
    refine ⟨hsq27, ?_⟩
    field_simp [hne]
    ring
  · intro x hx
    change x ∈ Set.Icc (30 : ℝ) 55
    simp only [bhshad_w20_kerrSpinDiameterWindow, bhshad_w7_kerrRingPrediction,
      bhshad_w7_shadowDiameterCoeff, bhshad_w7_bardeenCriticalImpact,
      m87_theta_g, Set.mem_Icc] at hx ⊢
    push_cast at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, h2]⟩
  · intro x hx
    change x ∈ Set.Icc (40 : ℝ) 60
    simp only [bhshad_w20_kerrSpinDiameterWindow, bhshad_w7_kerrRingPrediction,
      bhshad_w7_shadowDiameterCoeff, bhshad_w7_bardeenCriticalImpact,
      sgra_theta_g, Set.mem_Icc] at hx ⊢
    push_cast at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2, h2]⟩
  · intro d hd
    simp only [Measurement.interval, eht_m87_2019_ring_diameter_uas,
      m87_theta_g, bhshad_w16_inferredBardeenCoeff, Set.mem_Icc] at hd ⊢
    norm_num at hd ⊢
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  · unfold bhshad_w7_bardeenCriticalImpact
    rw [Set.mem_Icc]
    exact ⟨by linarith [h1], by linarith [h2]⟩

theorem bhshad_w20_squared_shadow_difference_and_cross_source_area_sum_matches_derived :
    (∀ theta_1 theta_2 : ℝ,
      bhshad_w12_squaredShadowDiameter_uas2 theta_2 -
        bhshad_w12_squaredShadowDiameter_uas2 theta_1 =
        108 * (theta_2 + theta_1) * (theta_2 - theta_1) ∧
      bhshad_w12_squaredShadowDiameter_uas2 theta_1 +
        bhshad_w12_squaredShadowDiameter_uas2 theta_2 =
        108 * (theta_1 ^ 2 + theta_2 ^ 2)) ∧
    bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) -
      bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) = 510867 / 400 ∧
    bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) +
      bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) = 1758483 / 400 ∧
    (∀ theta_g : ℝ, theta_g ≠ 0 →
      bhshad_w16_shadowExcessOverHorizon theta_g /
        bhshad_w12_unlensedHorizonDiameter theta_g = Real.sqrt 27 / 2 - 1) ∧
    Real.sqrt 27 / 2 - 1 ∈ Set.Icc (1598 / 1000 : ℝ) (1599 / 1000) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) ∧
    ¬ eht_m87_2019_ring_diameter_uas.consistentWith (Set.Ici (100 : ℝ)) := by
  have h108 := bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.1
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_,
    ehtM872019Test_consistent, ehtSgrA2022Test_consistent, m87_hyper_diameter_falsified⟩
  · intro theta_1 theta_2
    rw [h108 theta_1, h108 theta_2]
    exact ⟨by ring, by ring⟩
  · rw [h108, h108]; simp [sgra_theta_g, m87_theta_g]; norm_num
  · rw [h108, h108]; simp [sgra_theta_g, m87_theta_g]; norm_num
  · intro theta_g hne
    unfold bhshad_w16_shadowExcessOverHorizon bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
      bhshad_w12_unlensedHorizonDiameter
    field_simp [hne]
    ring
  · rw [Set.mem_Icc]
    constructor <;> linarith [h1, h2]

noncomputable def bhshad_w24_squaredUnlensedHorizon_uas2 (theta_g : ℝ) : ℝ :=
  (bhshad_w12_unlensedHorizonDiameter theta_g) ^ 2

noncomputable def bhshad_w24_kerrSpinDiameterWidth (theta_g : ℝ) : ℝ :=
  bhshad_w7_kerrRingPrediction theta_g - (96 / 10 : ℝ) * theta_g

theorem bhshad_w24_squared_bardeen_interval_and_unlensed_area_excess_matches_derived :
    (∀ theta_g : ℝ,
      bhshad_w24_squaredUnlensedHorizon_uas2 theta_g = 16 * theta_g ^ 2 ∧
      bhshad_w12_squaredShadowDiameter_uas2 theta_g -
        bhshad_w24_squaredUnlensedHorizon_uas2 theta_g = 92 * theta_g ^ 2) ∧
    bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) -
      bhshad_w24_squaredUnlensedHorizon_uas2 (m87_theta_g : ℝ) = 33212 / 25 ∧
    bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) -
      bhshad_w24_squaredUnlensedHorizon_uas2 (sgra_theta_g : ℝ) = 38663 / 16 ∧
    bhshad_w20_squaredBardeenCoeff
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) = 11025 / 361 ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have h108 := bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.1
  have hex : ∀ theta_g : ℝ,
      bhshad_w24_squaredUnlensedHorizon_uas2 theta_g = 16 * theta_g ^ 2 ∧
      bhshad_w12_squaredShadowDiameter_uas2 theta_g -
        bhshad_w24_squaredUnlensedHorizon_uas2 theta_g = 92 * theta_g ^ 2 := by
    intro theta_g
    rw [h108 theta_g]
    unfold bhshad_w24_squaredUnlensedHorizon_uas2 bhshad_w12_unlensedHorizonDiameter
    exact ⟨by ring, by ring⟩
  refine ⟨hex, ?_, ?_, ?_, ehtM872019Test_consistent, ehtSgrA2022Test_consistent⟩
  · rw [(hex (m87_theta_g : ℝ)).2]; simp [m87_theta_g]; norm_num
  · rw [(hex (sgra_theta_g : ℝ)).2]; simp [sgra_theta_g]; norm_num
  · unfold bhshad_w20_squaredBardeenCoeff bhshad_w16_inferredBardeenCoeff
    simp [eht_m87_2019_ring_diameter_uas, m87_theta_g]; norm_num

theorem bhshad_w24_sgra_bardeen_interval_and_kerr_spin_width_matches_derived :
    (∀ theta_g : ℝ,
      bhshad_w24_kerrSpinDiameterWidth theta_g = (2 * Real.sqrt 27 - 96 / 10) * theta_g) ∧
    bhshad_w24_kerrSpinDiameterWidth (m87_theta_g : ℝ) ∈ Set.Icc (3 : ℝ) (31 / 10) ∧
    bhshad_w24_kerrSpinDiameterWidth (sgra_theta_g : ℝ) ∈ Set.Icc (4 : ℝ) (41 / 10) ∧
    (∀ d ∈ eht_sgr_a_2022_ring_diameter_uas.interval,
      bhshad_w16_inferredBardeenCoeff d (sgra_theta_g : ℝ) ∈
        Set.Icc (198 / 41 : ℝ) (2164 / 410)) ∧
    bhshad_w7_bardeenCriticalImpact ∈ Set.Icc (198 / 41 : ℝ) (2164 / 410) ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) := by
  have h1 : (5196 / 1000 : ℝ) ≤ Real.sqrt 27 := Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : Real.sqrt 27 < 5197 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hform : ∀ theta_g : ℝ,
      bhshad_w24_kerrSpinDiameterWidth theta_g = (2 * Real.sqrt 27 - 96 / 10) * theta_g := by
    intro theta_g
    unfold bhshad_w24_kerrSpinDiameterWidth bhshad_w7_kerrRingPrediction
      bhshad_w7_shadowDiameterCoeff bhshad_w7_bardeenCriticalImpact
    ring
  refine ⟨hform, ?_, ?_,
    bhshad_w16_inferred_bardeen_coeff_and_eht_intervals_matches_derived.2.2.2.2.2.2.1,
    ?_, kerrShadowCoefficientTest_consistent⟩
  · rw [hform (m87_theta_g : ℝ), Set.mem_Icc]
    simp only [m87_theta_g]; push_cast
    constructor <;> linarith [h1, h2]
  · rw [hform (sgra_theta_g : ℝ), Set.mem_Icc]
    simp only [sgra_theta_g]; push_cast
    constructor <;> linarith [h1, h2]
  · unfold bhshad_w7_bardeenCriticalImpact
    rw [Set.mem_Icc]
    exact ⟨by linarith [h1], by linarith [h2]⟩

example : bhshad_w16_inferredBardeenCoeff
    (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) = 105 / 19 :=
  bhshad_w16_inferred_bardeen_coeff_and_eht_intervals_matches_derived.2.2.1

example : bhshad_w12_squaredShadowDiameter_uas2 3.8 =
    (27 / 4 : ℝ) * (bhshad_w12_unlensedHorizonDiameter 3.8) ^ 2 :=
  (bhshad_w16_lensing_excess_over_horizon_and_area_gain_matches_derived.1 3.8).2

example : bhshad_w12_squaredShadowDiameter_uas2 (sgra_theta_g : ℝ) -
    bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) = 510867 / 400 :=
  bhshad_w20_squared_shadow_difference_and_cross_source_area_sum_matches_derived.2.1

noncomputable def bhshad_w28_squaredBardeenResidual (d_uas theta_g : ℝ) : ℝ :=
  bhshad_w20_squaredBardeenCoeff d_uas theta_g - 27

noncomputable def bhshad_w28_extremalKerrShadowDiameter (theta_g : ℝ) : ℝ :=
  (96 / 10 : ℝ) * theta_g

theorem bhshad_w28_squared_bardeen_residual_and_sgra_exact_rational_offset_matches_derived :
    (∀ d_obs theta_g : ℝ, theta_g ≠ 0 →
      4 * theta_g ^ 2 * bhshad_w28_squaredBardeenResidual d_obs theta_g =
        d_obs ^ 2 - bhshad_w12_squaredShadowDiameter_uas2 theta_g) ∧
    bhshad_w28_squaredBardeenResidual
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) = 1278 / 361 ∧
    bhshad_w28_squaredBardeenResidual
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) ∈
      Set.Icc (354 / 100 : ℝ) (355 / 100) ∧
    bhshad_w20_squaredBardeenCoeff
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ) = 1073296 / 42025 ∧
    bhshad_w28_squaredBardeenResidual
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ) = -61379 / 42025 ∧
    bhshad_w28_squaredBardeenResidual
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ) ∈
      Set.Icc (-147 / 100 : ℝ) (-146 / 100) ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have h108 := bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.1
  have hm87_res : bhshad_w28_squaredBardeenResidual
      (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) = 1278 / 361 := by
    unfold bhshad_w28_squaredBardeenResidual bhshad_w20_squaredBardeenCoeff
      bhshad_w16_inferredBardeenCoeff
    simp [eht_m87_2019_ring_diameter_uas, m87_theta_g]; norm_num
  have hsgra_res : bhshad_w28_squaredBardeenResidual
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ) = -61379 / 42025 := by
    unfold bhshad_w28_squaredBardeenResidual bhshad_w20_squaredBardeenCoeff
      bhshad_w16_inferredBardeenCoeff
    simp [eht_sgr_a_2022_ring_diameter_uas, sgra_theta_g]; norm_num
  refine ⟨?_, hm87_res, ?_, ?_, hsgra_res, ?_,
    ehtM872019Test_consistent, ehtSgrA2022Test_consistent⟩
  · intro d_obs theta_g hne
    rw [h108 theta_g]
    unfold bhshad_w28_squaredBardeenResidual bhshad_w20_squaredBardeenCoeff
      bhshad_w16_inferredBardeenCoeff
    field_simp [hne]
    ring
  · rw [hm87_res, Set.mem_Icc]; constructor <;> norm_num
  · unfold bhshad_w20_squaredBardeenCoeff bhshad_w16_inferredBardeenCoeff
    simp [eht_sgr_a_2022_ring_diameter_uas, sgra_theta_g]; norm_num
  · rw [hsgra_res, Set.mem_Icc]; constructor <;> norm_num

theorem bhshad_w28_extremal_kerr_diameter_decomposition_and_coeff_relative_uncertainty_matches_derived :
    (∀ theta_g : ℝ,
      bhshad_w28_extremalKerrShadowDiameter theta_g +
        bhshad_w24_kerrSpinDiameterWidth theta_g =
        bhshad_w7_kerrRingPrediction theta_g ∧
      bhshad_w28_extremalKerrShadowDiameter theta_g =
        (12 / 5 : ℝ) * bhshad_w12_unlensedHorizonDiameter theta_g) ∧
    bhshad_w28_extremalKerrShadowDiameter (m87_theta_g : ℝ) = 912 / 25 ∧
    bhshad_w28_extremalKerrShadowDiameter (sgra_theta_g : ℝ) = 246 / 5 ∧
    (kerr_shadow_radius_coefficient.uncertainty : ℝ) /
      (kerr_shadow_radius_coefficient.value : ℝ) = 5 / 5196 ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) := by
  refine ⟨?_, ?_, ?_, ?_, kerrShadowCoefficientTest_consistent⟩
  · intro theta_g
    unfold bhshad_w28_extremalKerrShadowDiameter bhshad_w24_kerrSpinDiameterWidth
      bhshad_w12_unlensedHorizonDiameter
    exact ⟨by ring, by ring⟩
  · unfold bhshad_w28_extremalKerrShadowDiameter; simp [m87_theta_g]; norm_num
  · unfold bhshad_w28_extremalKerrShadowDiameter; simp [sgra_theta_g]; norm_num
  · simp [kerr_shadow_radius_coefficient]; norm_num

theorem bhshad_w32_extremal_sq_matches_derived :
    (∀ theta_g : ℝ,
      (bhshad_w28_extremalKerrShadowDiameter theta_g) ^ 2 =
        (144 / 25 : ℝ) * bhshad_w24_squaredUnlensedHorizon_uas2 theta_g ∧
      bhshad_w12_squaredShadowDiameter_uas2 theta_g -
        (bhshad_w28_extremalKerrShadowDiameter theta_g) ^ 2 =
        (396 / 25 : ℝ) * theta_g ^ 2) ∧
    bhshad_w12_squaredShadowDiameter_uas2 (m87_theta_g : ℝ) -
      (bhshad_w28_extremalKerrShadowDiameter (m87_theta_g : ℝ)) ^ 2 = 142956 / 625 ∧
    (142956 / 625 : ℝ) ∈ Set.Icc (228 : ℝ) 229 ∧
    TestablePrediction.isConsistent (alpha := EHTM872019Test) ∧
    TestablePrediction.isConsistent (alpha := EHTSgrA2022Test) := by
  have h108 := bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived.1
  have hsq : ∀ theta_g : ℝ,
      (bhshad_w28_extremalKerrShadowDiameter theta_g) ^ 2 =
        (144 / 25 : ℝ) * bhshad_w24_squaredUnlensedHorizon_uas2 theta_g ∧
      bhshad_w12_squaredShadowDiameter_uas2 theta_g -
        (bhshad_w28_extremalKerrShadowDiameter theta_g) ^ 2 =
        (396 / 25 : ℝ) * theta_g ^ 2 := by
    intro theta_g
    rw [h108 theta_g]
    unfold bhshad_w28_extremalKerrShadowDiameter bhshad_w24_squaredUnlensedHorizon_uas2
      bhshad_w12_unlensedHorizonDiameter
    exact ⟨by ring, by ring⟩
  refine ⟨hsq, ?_, ?_, ehtM872019Test_consistent, ehtSgrA2022Test_consistent⟩
  · rw [(hsq (m87_theta_g : ℝ)).2]; simp [m87_theta_g]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem bhshad_w32_bardeen_mean_matches_derived :
    (bhshad_w16_inferredBardeenCoeff
        (eht_m87_2019_ring_diameter_uas.value : ℝ) (m87_theta_g : ℝ) +
      bhshad_w16_inferredBardeenCoeff
        (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) (sgra_theta_g : ℝ)) / 2 =
      41209 / 7790 ∧
    (41209 / 7790 : ℝ) ∈ Set.Icc (528 / 100 : ℝ) (530 / 100) ∧
    (eht_m87_2019_ring_diameter_uas.uncertainty : ℝ) /
      (eht_m87_2019_ring_diameter_uas.value : ℝ) = 1 / 14 ∧
    (eht_sgr_a_2022_ring_diameter_uas.uncertainty : ℝ) /
      (eht_sgr_a_2022_ring_diameter_uas.value : ℝ) = 23 / 518 ∧
    TestablePrediction.isConsistent (alpha := KerrShadowCoefficientTest) := by
  refine ⟨?_, ?_, ?_, ?_, kerrShadowCoefficientTest_consistent⟩
  · unfold bhshad_w16_inferredBardeenCoeff
    simp [eht_m87_2019_ring_diameter_uas, m87_theta_g,
      eht_sgr_a_2022_ring_diameter_uas, sgra_theta_g]
    norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num
  · simp [eht_m87_2019_ring_diameter_uas]; norm_num
  · simp [eht_sgr_a_2022_ring_diameter_uas]; norm_num

assert_pure_kernel kerr_shadow_coefficient_matches_derived
assert_pure_kernel bh_shadow_m87_thetag_band_matches_derived
assert_pure_kernel bh_shadow_sgra_thetag_co_lock_matches_derived
assert_pure_kernel bhshad_w7_bardeen_impact_and_m87_scale_matches_derived
assert_pure_kernel bhshad_w7_sgra_thetag_sweep_and_nesting_matches_derived
assert_pure_kernel bhshad_w12_fractional_deviation_and_unlensed_horizon_exclusion_matches_derived
assert_pure_kernel bhshad_w12_squared_shadow_diameter_exact_rational_matches_derived
assert_pure_kernel bhshad_w16_inferred_bardeen_coeff_and_eht_intervals_matches_derived
assert_pure_kernel bhshad_w16_lensing_excess_over_horizon_and_area_gain_matches_derived
assert_pure_kernel bhshad_w20_extremal_kerr_spin_corridor_and_bardeen_ratio_matches_derived
assert_pure_kernel bhshad_w20_squared_shadow_difference_and_cross_source_area_sum_matches_derived
assert_pure_kernel bhshad_w24_squared_bardeen_interval_and_unlensed_area_excess_matches_derived
assert_pure_kernel bhshad_w24_sgra_bardeen_interval_and_kerr_spin_width_matches_derived
assert_pure_kernel bhshad_w28_squared_bardeen_residual_and_sgra_exact_rational_offset_matches_derived
assert_pure_kernel bhshad_w28_extremal_kerr_diameter_decomposition_and_coeff_relative_uncertainty_matches_derived
assert_pure_kernel bhshad_w32_extremal_sq_matches_derived
assert_pure_kernel bhshad_w32_bardeen_mean_matches_derived

end PhysProof
