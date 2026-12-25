import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Precision Tests of General Relativity — Solar-system PPN parameters, binary-pulsar orbital decay, and the speed of gravitational waves. -/

set_option linter.style.longLine false
namespace PhysProof

def ppn_gamma : Measurement where
  experimentName := "PPN parameter γ (Cassini Shapiro delay)"
  source := "Bertotti, Iess, Tortora, Nature 425, 374 (2003)"
  doi := "10.1038/nature01997"
  year := 2003
  value := 1000021 / 1000000
  uncertainty := 23 / 1000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def ppn_beta : Measurement where
  experimentName := "PPN parameter β (INPOP10a planetary ephemerides, γ fixed to the Cassini value, interval in which residuals change by less than 5 %)"
  source := "Fienga et al., Celest. Mech. Dyn. Astron. 111, 363 (2011), Table 4 (arXiv:1108.5546)"
  doi := "10.1007/s10569-011-9377-8"
  year := 2011
  value := 999959 / 1000000
  uncertainty := 78 / 1000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def hulse_taylor_ratio : Measurement where
  experimentName := "Hulse-Taylor orbital decay P_dot ratio"
  source := "Weisberg & Huang, ApJ 829, 55 (2016)"
  doi := "10.3847/0004-637X/829/1/55"
  year := 2016
  value := 9983 / 10000
  uncertainty := 16 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gw_speed_ratio : Measurement where
  experimentName := "Gravitational wave speed / c (GW170817)"
  source := "Abbott et al., ApJ Lett. 848, L13 (2017)"
  doi := "10.3847/2041-8213/aa920c"
  year := 2017
  value := 1
  uncertainty := 3 / 1000000000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem ppn_gamma_value : (ppn_gamma.value : ℝ) = 1000021 / 1000000 := by
  simp [ppn_gamma]

theorem ppn_beta_value : (ppn_beta.value : ℝ) = 999959 / 1000000 := by
  simp [ppn_beta]

theorem hulse_taylor_ratio_value : (hulse_taylor_ratio.value : ℝ) = 9983 / 10000 := by
  simp [hulse_taylor_ratio]

theorem gw_speed_ratio_value : (gw_speed_ratio.value : ℝ) = 1 := by
  simp [gw_speed_ratio]

inductive PPNGammaTest : Type
inductive PPNBetaTest : Type
inductive HulseTaylorTest : Type
inductive GWSpeedTest : Type

noncomputable instance : TestablePrediction PPNGammaTest where
  theoreticalBound := Set.Icc (999 / 1000) (1001 / 1000)
  measurement := ppn_gamma

noncomputable instance : TestablePrediction PPNBetaTest where
  theoreticalBound := Set.Icc (999 / 1000) (1001 / 1000)
  measurement := ppn_beta

noncomputable instance : TestablePrediction HulseTaylorTest where
  theoreticalBound := Set.Icc (99 / 100) (101 / 100)
  measurement := hulse_taylor_ratio

noncomputable instance : TestablePrediction GWSpeedTest where
  theoreticalBound := Set.Icc (999 / 1000) (1001 / 1000)
  measurement := gw_speed_ratio

theorem ppnGammaTest_consistent :
    TestablePrediction.isConsistent (alpha := PPNGammaTest) := by
  change ppn_gamma.consistentWith (Set.Icc (999 / 1000) (1001 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [ppn_gamma] <;> norm_num

theorem ppnBetaTest_consistent :
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  change ppn_beta.consistentWith (Set.Icc (999 / 1000) (1001 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [ppn_beta] <;> norm_num

theorem hulseTaylorTest_consistent :
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) := by
  change hulse_taylor_ratio.consistentWith (Set.Icc (99 / 100) (101 / 100))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [hulse_taylor_ratio] <;> norm_num

theorem gwSpeedTest_consistent :
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  change gw_speed_ratio.consistentWith (Set.Icc (999 / 1000) (1001 / 1000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [gw_speed_ratio] <;> norm_num

theorem slow_gravity_falsified :
    ¬ (gw_speed_ratio.consistentWith (Set.Icc 0 (9 / 10))) := by
  intro hc
  have := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  simp [gw_speed_ratio] at this
  linarith

theorem precision_gr_long_chain_4_test_bundle :
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) ∧
    ¬ gw_speed_ratio.consistentWith (Set.Icc (0 : ℝ) (9 / 10)) :=
  ⟨ppnGammaTest_consistent,
   ppnBetaTest_consistent,
   hulseTaylorTest_consistent,
   gwSpeedTest_consistent,
   slow_gravity_falsified⟩

theorem gr_prediction_mem_ppn_gamma_interval :
    (1 : ℝ) ∈ ppn_gamma.interval := by
  simp only [Measurement.interval, Set.mem_Icc, ppn_gamma]
  constructor <;> norm_num

theorem gr_prediction_mem_ppn_beta_interval :
    (1 : ℝ) ∈ ppn_beta.interval := by
  simp only [Measurement.interval, Set.mem_Icc, ppn_beta]
  constructor <;> norm_num

theorem gr_prediction_mem_gw_speed_interval :
    (1 : ℝ) ∈ gw_speed_ratio.interval := by
  simp only [Measurement.interval, Set.mem_Icc, gw_speed_ratio]
  constructor <;> norm_num

theorem gr_prediction_not_mem_hulse_taylor_1sigma :
    (1 : ℝ) ∉ hulse_taylor_ratio.interval := by
  simp only [Measurement.interval, Set.mem_Icc, hulse_taylor_ratio]
  push_neg
  intro _
  norm_num

theorem gr_prediction_mem_hulse_taylor_2sigma :
    (1 : ℝ) ∈ Set.Icc
      ((hulse_taylor_ratio.value : ℝ) - 2 * hulse_taylor_ratio.uncertainty)
      ((hulse_taylor_ratio.value : ℝ) + 2 * hulse_taylor_ratio.uncertainty) := by
  simp only [Set.mem_Icc, hulse_taylor_ratio]
  constructor <;> norm_num

theorem hulse_taylor_gr_deviation_eq :
    (1 : ℝ) - hulse_taylor_ratio.value = (17/16) * hulse_taylor_ratio.uncertainty := by
  norm_num [hulse_taylor_ratio]

theorem gr_prediction_eq_hulse_taylor_17_16_sigma_upper :
    (1 : ℝ) = (hulse_taylor_ratio.value : ℝ) + (17/16) * hulse_taylor_ratio.uncertainty := by
  norm_num [hulse_taylor_ratio]

theorem gw_speed_uncertainty_within_lighttravel_bound :
    gw_speed_ratio.uncertainty ≤ (10 - 174/100) * 299792458 / (26 * 30857 * 10^18)
    ∧ ((10 : ℚ) - 174/100) * 299792458 / (26 * 30857 * 10^18) < 35 / 10^16 := by
  constructor <;> norm_num [gw_speed_ratio]

noncomputable def ppnShapiroFactor (γ_dev : ℝ) : ℝ := 1 + γ_dev / 2

theorem cassini_ppn_null_matches_derived :
    ppnShapiroFactor 0 - 1 = 0 ∧ (1 : ℝ) ∈ ppn_gamma.interval := by
  refine ⟨?_, gr_prediction_mem_ppn_gamma_interval⟩
  unfold ppnShapiroFactor
  norm_num

theorem cassini_shapiro_factor_matches_derived :
    ∀ γ ∈ ppn_gamma.interval,
      ppnShapiroFactor (γ - 1) ∈ Set.Icc (1 - 22 / 1000000 : ℝ) (1 + 44 / 1000000) := by
  intro γ hγ
  rw [Measurement.interval, Set.mem_Icc] at hγ
  simp only [ppn_gamma] at hγ
  unfold ppnShapiroFactor
  rw [Set.mem_Icc]
  constructor <;> linarith [hγ.1, hγ.2]

noncomputable def pgr_w5_nordtvedtParameter (gamma beta : ℝ) : ℝ :=
  4 * beta - gamma - 3

noncomputable def pgr_w5_perihelionFactor (gamma beta : ℝ) : ℝ :=
  (2 + 2 * gamma - beta) / 3

theorem pgr_w5_nordtvedt_ppn_matches_derived :
    pgr_w5_nordtvedtParameter 1 1 = 0 ∧
    (1 : ℝ) ∈ ppn_beta.interval ∧
    (∀ γ ∈ ppn_gamma.interval, ∀ β ∈ ppn_beta.interval,
      pgr_w5_nordtvedtParameter γ β ∈
        Set.Icc (-520 / 1000000 : ℝ) (150 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨by unfold pgr_w5_nordtvedtParameter; norm_num,
          gr_prediction_mem_ppn_beta_interval, ?_, ppnBetaTest_consistent⟩
  intro γ hγ β hβ
  rw [Measurement.interval, Set.mem_Icc] at hγ hβ
  simp only [ppn_gamma] at hγ
  simp only [ppn_beta] at hβ
  unfold pgr_w5_nordtvedtParameter
  rw [Set.mem_Icc]
  constructor <;> linarith [hγ.1, hγ.2, hβ.1, hβ.2]

theorem pgr_w5_perihelion_and_gw_speed_matches_derived :
    pgr_w5_perihelionFactor 1 1 = 1 ∧
    (∀ γ ∈ ppn_gamma.interval, ∀ β ∈ ppn_beta.interval,
      pgr_w5_perihelionFactor γ β ∈
        Set.Icc (1 - 14 / 1000000 : ℝ) (1 + 69 / 1000000)) ∧
    (1 : ℝ) ∈ gw_speed_ratio.interval ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) := by
  refine ⟨by unfold pgr_w5_perihelionFactor; norm_num, ?_,
          gr_prediction_mem_gw_speed_interval,
          gwSpeedTest_consistent, hulseTaylorTest_consistent⟩
  intro γ hγ β hβ
  rw [Measurement.interval, Set.mem_Icc] at hγ hβ
  simp only [ppn_gamma] at hγ
  simp only [ppn_beta] at hβ
  unfold pgr_w5_perihelionFactor
  rw [Set.mem_Icc]
  constructor <;> linarith [hγ.1, hγ.2, hβ.1, hβ.2]

noncomputable def pgr_s987_betaFromGammaNordtvedt (gamma eta_N : ℝ) : ℝ :=
  (eta_N + gamma + 3) / 4

def pgr_s987_gwFractionalSpeedBound (delta_t_s dist_m : ℚ) : ℚ :=
  delta_t_s * 299792458 / dist_m

theorem pgr_s987_ppn_syzygy_and_sep_beta_matches_derived :
    (∀ γ β : ℝ,
      pgr_w5_nordtvedtParameter γ β =
        14 * ppnShapiroFactor (γ - 1) - 12 * pgr_w5_perihelionFactor γ β - 2 ∧
      pgr_s987_betaFromGammaNordtvedt γ (pgr_w5_nordtvedtParameter γ β) = β) ∧
    (∀ γ ∈ ppn_gamma.interval,
      pgr_s987_betaFromGammaNordtvedt γ 0 ∈
        Set.Icc (3999998 / 4000000 : ℝ) (4000044 / 4000000) ∧
      pgr_s987_betaFromGammaNordtvedt γ 0 ∈ ppn_beta.interval) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_, ?_, ppnGammaTest_consistent, ppnBetaTest_consistent⟩
  · intro γ β
    unfold pgr_w5_nordtvedtParameter ppnShapiroFactor pgr_w5_perihelionFactor
      pgr_s987_betaFromGammaNordtvedt
    constructor <;> ring
  · intro γ hγ
    rw [Measurement.interval, Set.mem_Icc] at hγ
    simp only [ppn_gamma] at hγ
    unfold pgr_s987_betaFromGammaNordtvedt
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [hγ.1, hγ.2]
    · rw [Measurement.interval, Set.mem_Icc]
      simp only [ppn_beta]
      constructor <;> linarith [hγ.1, hγ.2]

theorem pgr_s987_hulse_taylor_and_gw_lighttravel_matches_derived :
    gw_speed_ratio.uncertainty ≤
      pgr_s987_gwFractionalSpeedBound (10 - 174 / 100) (26 * 30857 * 10 ^ 18) ∧
    pgr_s987_gwFractionalSpeedBound (10 - 174 / 100) (26 * 30857 * 10 ^ 18) <
      35 / 10 ^ 16 ∧
    (∀ v ∈ gw_speed_ratio.interval, |v - 1| ≤ 3 / 10 ^ 15) ∧
    (1 : ℝ) - hulse_taylor_ratio.value = (17 / 16) * hulse_taylor_ratio.uncertainty ∧
    (1 : ℝ) ∉ hulse_taylor_ratio.interval ∧
    (1 : ℝ) ∈ Set.Icc
      ((hulse_taylor_ratio.value : ℝ) - 2 * hulse_taylor_ratio.uncertainty)
      ((hulse_taylor_ratio.value : ℝ) + 2 * hulse_taylor_ratio.uncertainty) := by
  refine ⟨gw_speed_uncertainty_within_lighttravel_bound.1,
          gw_speed_uncertainty_within_lighttravel_bound.2,
          ?_,
          hulse_taylor_gr_deviation_eq,
          gr_prediction_not_mem_hulse_taylor_1sigma,
          gr_prediction_mem_hulse_taylor_2sigma⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  simp only [gw_speed_ratio] at hv
  rw [abs_le]
  constructor <;> linarith [hv.1, hv.2]

theorem pgr_s991_shapiro_perihelion_inversion_and_overlap_matches_derived :
    (∀ γ : ℚ, 2 * ppnShapiroFactor (γ - 1) - 1 = γ) ∧
    (∀ γ β : ℚ,
      4 * ppnShapiroFactor (γ - 1) - 3 * pgr_w5_perihelionFactor γ β = β) ∧
    (1 : ℝ) ∈ ppn_gamma.interval ∩ ppn_beta.interval ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_, ?_, ⟨gr_prediction_mem_ppn_gamma_interval, gr_prediction_mem_ppn_beta_interval⟩,
          ppnGammaTest_consistent, ppnBetaTest_consistent⟩
  · intro γ
    unfold ppnShapiroFactor
    ring
  · intro γ β
    unfold ppnShapiroFactor pgr_w5_perihelionFactor
    ring

theorem pgr_s991_gw_upper_lag_and_quadrupole_band_matches_derived :
    pgr_s987_gwFractionalSpeedBound (174 / 100) (26 * 30857 * 10 ^ 18) ∈
      Set.Icc (6 / 10 ^ 16 : ℚ) (7 / 10 ^ 16) ∧
    (∀ D : ℚ, D ≠ 0 →
      pgr_s987_gwFractionalSpeedBound (10 - 174 / 100) D /
        pgr_s987_gwFractionalSpeedBound (174 / 100) D = 413 / 87) ∧
    (∀ x ∈ hulse_taylor_ratio.interval, x ∈ Set.Icc (996 / 1000 : ℝ) 1) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  refine ⟨by rw [Set.mem_Icc]; norm_num [pgr_s987_gwFractionalSpeedBound],
          ?_, ?_, hulseTaylorTest_consistent, gwSpeedTest_consistent⟩
  · intro D hD
    unfold pgr_s987_gwFractionalSpeedBound
    have hc : (299792458 : ℚ) ≠ 0 := by norm_num
    field_simp [hD, hc]
    norm_num
  · intro x hx
    rw [Measurement.interval, Set.mem_Icc] at hx
    simp only [hulse_taylor_ratio] at hx
    norm_num at hx
    rw [Set.mem_Icc]
    constructor <;> linarith [hx.1, hx.2]

noncomputable def pgr_s995_ppnDeflectionFactor (γ : ℝ) : ℝ :=
  (1 + γ) / 2

theorem pgr_s995_deflection_perihelion_nordtvedt_elimination_matches_derived :
    (∀ γ : ℝ, pgr_s995_ppnDeflectionFactor γ = ppnShapiroFactor (γ - 1)) ∧
    (∀ γ β : ℝ,
      12 * pgr_w5_perihelionFactor γ β + pgr_w5_nordtvedtParameter γ β = 7 * γ + 5) ∧
    12 * pgr_w5_perihelionFactor (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) +
      pgr_w5_nordtvedtParameter (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) = 12000147 / 1000000 ∧
    (12000147 / 1000000 : ℝ) ∈ Set.Icc (12 : ℝ) (120002 / 10000) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_, ?_,
          by norm_num [pgr_w5_perihelionFactor, pgr_w5_nordtvedtParameter, ppn_gamma, ppn_beta],
          by rw [Set.mem_Icc]; norm_num,
          ppnGammaTest_consistent,
          ppnBetaTest_consistent⟩
  · intro γ
    unfold pgr_s995_ppnDeflectionFactor ppnShapiroFactor
    ring
  · intro γ β
    unfold pgr_w5_perihelionFactor pgr_w5_nordtvedtParameter
    ring

theorem pgr_s995_hulse_taylor_deficit_and_gw_lag_window_matches_derived :
    (∀ Δt₁ Δt₂ D : ℚ,
      pgr_s987_gwFractionalSpeedBound (Δt₁ - Δt₂) D =
        pgr_s987_gwFractionalSpeedBound Δt₁ D - pgr_s987_gwFractionalSpeedBound Δt₂ D) ∧
    pgr_s987_gwFractionalSpeedBound 10 (26 * 30857 * 10 ^ 18) ∈
      Set.Icc (37 / 10 ^ 16 : ℚ) (38 / 10 ^ 16) ∧
    (∀ r ∈ hulse_taylor_ratio.interval,
      1 - r ∈ Set.Icc (1 / 10000 : ℝ) (33 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [pgr_s987_gwFractionalSpeedBound],
          ?_,
          hulseTaylorTest_consistent,
          gwSpeedTest_consistent⟩
  · intro Δt₁ Δt₂ D
    unfold pgr_s987_gwFractionalSpeedBound
    ring
  · intro r hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [hulse_taylor_ratio] at hr
    norm_num at hr
    rw [Set.mem_Icc]
    constructor <;> linarith [hr.1, hr.2]

theorem pgr_s999_gamma_elimination_and_cassini_inpop_pull_matches_derived :
    (∀ γ β : ℝ,
      3 * pgr_w5_perihelionFactor γ β + 2 * pgr_w5_nordtvedtParameter γ β = 7 * β - 4 ∧
      4 * pgr_s995_ppnDeflectionFactor γ - 3 * pgr_w5_perihelionFactor γ β = β) ∧
    3 * pgr_w5_perihelionFactor (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) +
      2 * pgr_w5_nordtvedtParameter (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) =
        2999713 / 1000000 ∧
    (2999713 / 1000000 : ℝ) ∈ Set.Icc (29997 / 10000 : ℝ) 3 ∧
    (((ppn_gamma.value : ℝ) - 1) / ppn_gamma.uncertainty = 21 / 23 ∧
     ((ppn_beta.value : ℝ) - 1) / ppn_beta.uncertainty = -(41 / 78)) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_,
          by norm_num [pgr_w5_perihelionFactor, pgr_w5_nordtvedtParameter, ppn_gamma, ppn_beta],
          by rw [Set.mem_Icc]; norm_num,
          ⟨by norm_num [ppn_gamma], by norm_num [ppn_beta]⟩,
          ppnGammaTest_consistent,
          ppnBetaTest_consistent⟩
  intro γ β
  unfold pgr_w5_perihelionFactor pgr_w5_nordtvedtParameter pgr_s995_ppnDeflectionFactor
  constructor <;> ring

theorem pgr_s999_gw_distance_scaling_and_hulse_taylor_pull_matches_derived :
    (∀ c Δt D : ℚ, c ≠ 0 → D ≠ 0 →
      pgr_s987_gwFractionalSpeedBound Δt (c * D) =
        pgr_s987_gwFractionalSpeedBound Δt D / c) ∧
    pgr_s987_gwFractionalSpeedBound (174 / 100) (40 * 30857 * 10 ^ 18) /
      pgr_s987_gwFractionalSpeedBound (174 / 100) (26 * 30857 * 10 ^ 18) = 13 / 20 ∧
    pgr_s987_gwFractionalSpeedBound (174 / 100) (40 * 30857 * 10 ^ 18) ∈
      Set.Icc (42 / 10 ^ 17 : ℚ) (43 / 10 ^ 17) ∧
    (1 - (hulse_taylor_ratio.value : ℝ)) / hulse_taylor_ratio.uncertainty = 17 / 16 ∧
    (17 / 16 : ℝ) ∈ Set.Icc (1 : ℝ) (9 / 8) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  refine ⟨?_,
          by norm_num [pgr_s987_gwFractionalSpeedBound],
          by rw [Set.mem_Icc]; norm_num [pgr_s987_gwFractionalSpeedBound],
          by norm_num [hulse_taylor_ratio],
          by rw [Set.mem_Icc]; norm_num,
          hulseTaylorTest_consistent,
          gwSpeedTest_consistent⟩
  intro c Δt D hc hD
  unfold pgr_s987_gwFractionalSpeedBound
  field_simp [hc, hD]

noncomputable def pgr_s1003_ppnPerihelionExcess (γ β : ℝ) : ℝ :=
  pgr_w5_perihelionFactor γ β - 1

def pgr_s1003_gwLightTravelTime_s (dist_m : ℚ) : ℚ :=
  dist_m / 299792458

theorem pgr_s1003_ppn_perihelion_excess_and_joint_chi_sq_matches_derived :
    (∀ γ β : ℝ,
      3 * pgr_s1003_ppnPerihelionExcess γ β = 2 * (γ - 1) - (β - 1) ∧
      12 * pgr_s1003_ppnPerihelionExcess γ β + pgr_w5_nordtvedtParameter γ β =
        7 * (γ - 1) ∧
      3 * pgr_s1003_ppnPerihelionExcess γ β + 2 * pgr_w5_nordtvedtParameter γ β =
        7 * (β - 1)) ∧
    (pgr_s1003_ppnPerihelionExcess (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) =
       83 / 3000000 ∧
     (83 / 3000000 : ℝ) ∈ Set.Icc (27 / 1000000 : ℝ) (28 / 1000000)) ∧
    ((((ppn_gamma.value : ℝ) - 1) / ppn_gamma.uncertainty) ^ 2 +
       (((ppn_beta.value : ℝ) - 1) / ppn_beta.uncertainty) ^ 2 ∈
       Set.Icc (110 / 100 : ℝ) (112 / 100)) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_,
          ⟨by norm_num [pgr_s1003_ppnPerihelionExcess, pgr_w5_perihelionFactor,
                        ppn_gamma, ppn_beta],
           by rw [Set.mem_Icc]; norm_num⟩,
          by rw [Set.mem_Icc]; norm_num [ppn_gamma, ppn_beta],
          ppnGammaTest_consistent,
          ppnBetaTest_consistent⟩
  intro γ β
  unfold pgr_s1003_ppnPerihelionExcess pgr_w5_perihelionFactor pgr_w5_nordtvedtParameter
  refine ⟨by ring, by ring, by ring⟩

theorem pgr_s1003_gw_light_travel_time_and_hulse_taylor_chi_sq_matches_derived :
    (∀ Δt D : ℚ, D ≠ 0 →
      pgr_s987_gwFractionalSpeedBound Δt D =
        Δt / pgr_s1003_gwLightTravelTime_s D ∧
      pgr_s987_gwFractionalSpeedBound Δt D *
        pgr_s1003_gwLightTravelTime_s D = Δt) ∧
    pgr_s1003_gwLightTravelTime_s (40 * 30857 * 10 ^ 18) ∈
      Set.Icc (411 * 10 ^ 13 : ℚ) (412 * 10 ^ 13) ∧
    (((1 - (hulse_taylor_ratio.value : ℝ)) / hulse_taylor_ratio.uncertainty) ^ 2 =
       289 / 256 ∧
     (289 / 256 : ℝ) ∈ Set.Icc (9 / 8 : ℝ) (73 / 64)) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [pgr_s1003_gwLightTravelTime_s],
          ⟨by norm_num [hulse_taylor_ratio],
           by rw [Set.mem_Icc]; norm_num⟩,
          hulseTaylorTest_consistent,
          gwSpeedTest_consistent⟩
  intro Δt D hD
  have hc : (299792458 : ℚ) ≠ 0 := by norm_num
  unfold pgr_s987_gwFractionalSpeedBound pgr_s1003_gwLightTravelTime_s
  constructor <;> (field_simp [hD, hc]; try ring)

noncomputable def pgr_s1007_ppnShapiroExcess (γ : ℝ) : ℝ :=
  pgr_s995_ppnDeflectionFactor γ - 1

def pgr_s1007_gwArrivalLagFromBound_s (bound dist_m : ℚ) : ℚ :=
  bound * pgr_s1003_gwLightTravelTime_s dist_m

theorem pgr_s1007_ppn_shapiro_excess_and_nordtvedt_reconstruction_matches_derived :
    (∀ γ β : ℝ,
      2 * pgr_s1007_ppnShapiroExcess γ = γ - 1 ∧
      3 * pgr_s1003_ppnPerihelionExcess γ β =
        4 * pgr_s1007_ppnShapiroExcess γ - (β - 1) ∧
      4 * (β - 1) =
        pgr_w5_nordtvedtParameter γ β + 2 * pgr_s1007_ppnShapiroExcess γ) ∧
    (pgr_s1007_ppnShapiroExcess (ppn_gamma.value : ℝ) = 21 / 2000000 ∧
     (21 / 2000000 : ℝ) ∈ Set.Icc (10 / 1000000 : ℝ) (11 / 1000000)) ∧
    (∀ γ ∈ ppn_gamma.interval,
      pgr_s1007_ppnShapiroExcess γ ∈ Set.Icc (-1 / 1000000 : ℝ) (22 / 1000000)) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_,
          ⟨by norm_num [pgr_s1007_ppnShapiroExcess, pgr_s995_ppnDeflectionFactor, ppn_gamma],
           by rw [Set.mem_Icc]; norm_num⟩,
          ?_,
          ppnGammaTest_consistent,
          ppnBetaTest_consistent⟩
  · intro γ β
    unfold pgr_s1007_ppnShapiroExcess pgr_s995_ppnDeflectionFactor
      pgr_s1003_ppnPerihelionExcess pgr_w5_perihelionFactor pgr_w5_nordtvedtParameter
    refine ⟨by ring, by ring, by ring⟩
  · intro γ hγ
    rw [Measurement.interval, Set.mem_Icc] at hγ
    simp only [ppn_gamma] at hγ
    norm_num at hγ
    rw [Set.mem_Icc]
    unfold pgr_s1007_ppnShapiroExcess pgr_s995_ppnDeflectionFactor
    constructor <;> linarith [hγ.1, hγ.2]

theorem pgr_s1007_gw_lag_inversion_and_hulse_taylor_dynamic_range_matches_derived :
    (∀ Δt b D : ℚ, D ≠ 0 →
      pgr_s1007_gwArrivalLagFromBound_s (pgr_s987_gwFractionalSpeedBound Δt D) D = Δt ∧
      pgr_s987_gwFractionalSpeedBound (pgr_s1007_gwArrivalLagFromBound_s b D) D = b) ∧
    (pgr_s1003_gwLightTravelTime_s (26 * 30857 * 10 ^ 18) ∈
       Set.Icc (267 * 10 ^ 13 : ℚ) (268 * 10 ^ 13) ∧
     pgr_s1003_gwLightTravelTime_s (26 * 30857 * 10 ^ 18) /
       pgr_s1003_gwLightTravelTime_s (40 * 30857 * 10 ^ 18) = 13 / 20) ∧
    ((hulse_taylor_ratio.value + hulse_taylor_ratio.uncertainty) /
       (hulse_taylor_ratio.value - hulse_taylor_ratio.uncertainty) = 9999 / 9967 ∧
     (9999 / 9967 : ℚ) ∈ Set.Icc (1003 / 1000 : ℚ) (1004 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  refine ⟨?_,
          ⟨by rw [Set.mem_Icc]; norm_num [pgr_s1003_gwLightTravelTime_s],
           by norm_num [pgr_s1003_gwLightTravelTime_s]⟩,
          ⟨by norm_num [hulse_taylor_ratio],
           by rw [Set.mem_Icc]; norm_num⟩,
          hulseTaylorTest_consistent,
          gwSpeedTest_consistent⟩
  intro Δt b D hD
  have hc : (299792458 : ℚ) ≠ 0 := by norm_num
  unfold pgr_s1007_gwArrivalLagFromBound_s pgr_s987_gwFractionalSpeedBound
    pgr_s1003_gwLightTravelTime_s
  constructor <;> (field_simp [hD, hc]; try ring)

theorem pgr_s1011_ppn_excess_sum_matches_derived :
    (∀ γ β : ℝ,
      4 * pgr_s1007_ppnShapiroExcess γ - 3 * pgr_s1003_ppnPerihelionExcess γ β = β - 1 ∧
      pgr_s995_ppnDeflectionFactor γ + pgr_s1007_ppnShapiroExcess γ = γ ∧
      6 * pgr_s1003_ppnPerihelionExcess γ β + pgr_w5_nordtvedtParameter γ β =
        6 * pgr_s1007_ppnShapiroExcess γ + 2 * (β - 1)) ∧
    (pgr_s1007_ppnShapiroExcess (ppn_gamma.value : ℝ) /
       pgr_s1003_ppnPerihelionExcess (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) = 63 / 166 ∧
     (63 / 166 : ℝ) ∈ Set.Icc (37 / 100 : ℝ) (38 / 100)) ∧
    (pgr_w5_nordtvedtParameter (ppn_gamma.value : ℝ) (ppn_beta.value : ℝ) = -(185 / 1000000) ∧
     (-(185 / 1000000) : ℝ) ∈ Set.Icc (-(19 / 100000) : ℝ) (-(18 / 100000))) ∧
    TestablePrediction.isConsistent (alpha := PPNGammaTest) ∧
    TestablePrediction.isConsistent (alpha := PPNBetaTest) := by
  refine ⟨?_,
          ⟨by norm_num [pgr_s1007_ppnShapiroExcess, pgr_s995_ppnDeflectionFactor,
                        pgr_s1003_ppnPerihelionExcess, pgr_w5_perihelionFactor,
                        ppn_gamma, ppn_beta],
           by rw [Set.mem_Icc]; norm_num⟩,
          ⟨by norm_num [pgr_w5_nordtvedtParameter, ppn_gamma, ppn_beta],
           by rw [Set.mem_Icc]; norm_num⟩,
          ppnGammaTest_consistent,
          ppnBetaTest_consistent⟩
  intro γ β
  unfold pgr_s1007_ppnShapiroExcess pgr_s995_ppnDeflectionFactor
    pgr_s1003_ppnPerihelionExcess pgr_w5_perihelionFactor pgr_w5_nordtvedtParameter
  refine ⟨by ring, by ring, by ring⟩

theorem pgr_s1011_gw_lag_diff_matches_derived :
    (∀ Δt₁ Δt₂ D₁ D₂ : ℚ,
      pgr_s987_gwFractionalSpeedBound (Δt₁ - Δt₂) D₁ =
        pgr_s987_gwFractionalSpeedBound Δt₁ D₁ - pgr_s987_gwFractionalSpeedBound Δt₂ D₁ ∧
      pgr_s1003_gwLightTravelTime_s D₂ - pgr_s1003_gwLightTravelTime_s D₁ =
        pgr_s1003_gwLightTravelTime_s (D₂ - D₁)) ∧
    pgr_s1003_gwLightTravelTime_s (40 * 30857 * 10 ^ 18) -
      pgr_s1003_gwLightTravelTime_s (26 * 30857 * 10 ^ 18) ∈
      Set.Icc (144 * 10 ^ 13 : ℚ) (145 * 10 ^ 13) ∧
    (hulse_taylor_ratio.value / hulse_taylor_ratio.uncertainty = 9983 / 16 ∧
     (9983 / 16 : ℚ) ∈ Set.Icc (623 : ℚ) 624) ∧
    TestablePrediction.isConsistent (alpha := HulseTaylorTest) ∧
    TestablePrediction.isConsistent (alpha := GWSpeedTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [pgr_s1003_gwLightTravelTime_s],
          ⟨by norm_num [hulse_taylor_ratio],
           by rw [Set.mem_Icc]; norm_num⟩,
          hulseTaylorTest_consistent,
          gwSpeedTest_consistent⟩
  intro Δt₁ Δt₂ D₁ D₂
  unfold pgr_s987_gwFractionalSpeedBound pgr_s1003_gwLightTravelTime_s
  constructor <;> ring

example : pgr_w5_nordtvedtParameter 1 1 = 0 :=
  pgr_w5_nordtvedt_ppn_matches_derived.1

assert_pure_kernel cassini_ppn_null_matches_derived
assert_pure_kernel cassini_shapiro_factor_matches_derived
assert_pure_kernel pgr_w5_nordtvedt_ppn_matches_derived
assert_pure_kernel pgr_w5_perihelion_and_gw_speed_matches_derived
assert_pure_kernel pgr_s987_ppn_syzygy_and_sep_beta_matches_derived
assert_pure_kernel pgr_s987_hulse_taylor_and_gw_lighttravel_matches_derived
assert_pure_kernel pgr_s991_shapiro_perihelion_inversion_and_overlap_matches_derived
assert_pure_kernel pgr_s991_gw_upper_lag_and_quadrupole_band_matches_derived
assert_pure_kernel pgr_s995_deflection_perihelion_nordtvedt_elimination_matches_derived
assert_pure_kernel pgr_s995_hulse_taylor_deficit_and_gw_lag_window_matches_derived
assert_pure_kernel pgr_s999_gamma_elimination_and_cassini_inpop_pull_matches_derived
assert_pure_kernel pgr_s999_gw_distance_scaling_and_hulse_taylor_pull_matches_derived
assert_pure_kernel pgr_s1003_ppn_perihelion_excess_and_joint_chi_sq_matches_derived
assert_pure_kernel pgr_s1003_gw_light_travel_time_and_hulse_taylor_chi_sq_matches_derived
assert_pure_kernel pgr_s1007_ppn_shapiro_excess_and_nordtvedt_reconstruction_matches_derived
assert_pure_kernel pgr_s1007_gw_lag_inversion_and_hulse_taylor_dynamic_range_matches_derived
assert_pure_kernel pgr_s1011_ppn_excess_sum_matches_derived
assert_pure_kernel pgr_s1011_gw_lag_diff_matches_derived

end PhysProof
