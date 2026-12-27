import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.InformationThermodynamics.SolarComputeSubstrate
import PhysProof.Foundations.Awareness.Thermo

/-! Solar Compute Test — Empirical-validation arc for the AWARENESS audit of the Sun. Measurement structures for the Sun's Landauer compute ceiling (~6.9 × 10⁴⁵ ops/s). -/

set_option linter.style.longLine false

namespace PhysProof

def sun_landauer_rate_measurement : Measurement where
  experimentName := "Sun Landauer compute ceiling (photospheric sink)"
  source := "L☉/(k_B T_eff ln2); L☉ = 3.8275e26 W, T_eff = 5772 K (IAU 2015 Res B3); Landauer 1961"
  doi := "10.1147/rd.53.0183"
  year := 2016
  value := 69 * 10 ^ 44
  uncertainty := 30 * 10 ^ 44
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def sun_bekenstein_capacity_measurement : Measurement where
  experimentName := "Sun Bekenstein information capacity"
  source := "2π M☉c² R☉/(ℏc ln2); M☉ = 1.989e30 kg, R☉ = 6.957e8 m (IAU 2015); Bekenstein 1981"
  doi := "10.1103/PhysRevD.23.287"
  year := 2016
  value := 36 * 10 ^ 81
  uncertainty := 10 * 10 ^ 81
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def biosphere_neuronal_rate_measurement : Measurement where
  experimentName := "Terrestrial biosphere neuronal capacity (upper bracket)"
  source := "~10²⁴ neurons (Herculano-Houzel isotropic fractionator for vertebrates + invertebrate counts vs Bar-On 2018 biomass) × generous synaptic-rate bracket"
  doi := "10.1073/pnas.1711842115"
  year := 2018
  value := 10 ^ 26
  uncertainty := 10 ^ 25
  uncertainty_nonneg := by norm_num
  dimension := Dimension.frequency

def biosphere_info_measurement : Measurement where
  experimentName := "Terrestrial biosphere information content (upper bracket)"
  source := "biosphere DNA ≈ 5.3e37 bp (Landenmark, Forgan & Cockell, PLOS Biol 2015) ≈ 10³⁸ bits"
  doi := "10.1371/journal.pbio.1002168"
  year := 2015
  value := 10 ^ 38
  uncertainty := 10 ^ 37
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def energy_to_surpass_biosphere_measurement : Measurement where
  experimentName := "Energy to surpass biosphere neuronal capacity (photospheric)"
  source := "~10²⁶ ops/s × k_B · 5772 K · ln2 (Landauer 1961)"
  doi := "10.1147/rd.53.0183"
  year := 2016
  value := 55 * 10 ^ 5
  uncertainty := 20 * 10 ^ 5
  uncertainty_nonneg := by norm_num
  dimension := Dimension.power

def solar_luminosity_measurement : Measurement where
  experimentName := "Solar luminosity L☉"
  source := "IAU 2015 Resolution B3 (Prša et al. 2016), footnote 4: current best estimate 3.8275(14)e26 W; nominal value 3.828e26 W"
  doi := "10.3847/0004-6256/152/2/41"
  year := 2016
  value := 38275 * 10 ^ 22
  uncertainty := 14 * 10 ^ 22
  uncertainty_nonneg := by norm_num
  dimension := Dimension.power

theorem biosphere_rate_below_sun_ceiling :
    (biosphere_neuronal_rate_measurement.value : ℝ) <
      (sun_landauer_rate_measurement.value : ℝ) := by
  simp only [biosphere_neuronal_rate_measurement, sun_landauer_rate_measurement]
  norm_num

theorem biosphere_info_below_sun_capacity :
    (biosphere_info_measurement.value : ℝ) <
      (sun_bekenstein_capacity_measurement.value : ℝ) := by
  simp only [biosphere_info_measurement, sun_bekenstein_capacity_measurement]
  norm_num

theorem surpass_energy_below_luminosity :
    (energy_to_surpass_biosphere_measurement.value : ℝ) <
      (solar_luminosity_measurement.value : ℝ) := by
  simp only [energy_to_surpass_biosphere_measurement, solar_luminosity_measurement]
  norm_num

inductive Biosphere_Below_Sun_Compute_Ceiling : Type

noncomputable instance : TestablePrediction Biosphere_Below_Sun_Compute_Ceiling where
  theoreticalBound := Set.Icc 0 ((69 : ℚ) * 10 ^ 44)
  measurement := biosphere_neuronal_rate_measurement

theorem biosphere_consistent_below_sun_ceiling :
    TestablePrediction.isConsistent (alpha := Biosphere_Below_Sun_Compute_Ceiling) := by
  change biosphere_neuronal_rate_measurement.consistentWith
         (Set.Icc (0 : ℝ) ((69 : ℝ) * 10 ^ 44))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [biosphere_neuronal_rate_measurement] <;> norm_num

theorem sun_ceiling_locked_to_foundation :
    (sun_landauer_rate_measurement.value : ℚ)
      = InformationThermodynamics.sunLandauerRate_ops_per_s := by
  norm_num [sun_landauer_rate_measurement, InformationThermodynamics.sunLandauerRate_ops_per_s]

theorem sun_ceiling_reconstructs_luminosity :
    (99 : ℚ) / 100 * InformationThermodynamics.solarLuminosity_W ≤
      sun_landauer_rate_measurement.value * Awareness.kB_J_per_K
        * InformationThermodynamics.solarTeff_K * Awareness.ln2_lb ∧
    sun_landauer_rate_measurement.value * Awareness.kB_J_per_K
        * InformationThermodynamics.solarTeff_K * Awareness.ln2_ub ≤
      InformationThermodynamics.solarLuminosity_W := by
  refine ⟨?_, ?_⟩ <;>
    norm_num [sun_landauer_rate_measurement, Awareness.kB_J_per_K,
      InformationThermodynamics.solarTeff_K,
      InformationThermodynamics.solarLuminosity_W,
      Awareness.ln2_lb, Awareness.ln2_ub]

theorem biosphere_rate_locked_to_foundation :
    (biosphere_neuronal_rate_measurement.value : ℚ)
      = InformationThermodynamics.biosphereNeuronalRate_ops_per_s := by
  norm_num [biosphere_neuronal_rate_measurement,
    InformationThermodynamics.biosphereNeuronalRate_ops_per_s]

theorem sun_margin_falsifiable_on_source (rate : ℚ)
    (hbound : rate ≤ 10 ^ 28) :
    10 ^ 17 * rate ≤ InformationThermodynamics.sunLandauerRate_ops_per_s := by
  simp only [InformationThermodynamics.sunLandauerRate_ops_per_s]
  calc 10 ^ 17 * rate ≤ 10 ^ 17 * 10 ^ 28 := by
        apply mul_le_mul_of_nonneg_left hbound; norm_num
    _ ≤ 69 * 10 ^ 44 := by norm_num

theorem current_biosphere_passes_falsifier :
    10 ^ 17 * InformationThermodynamics.biosphereNeuronalRate_ops_per_s
      ≤ InformationThermodynamics.sunLandauerRate_ops_per_s :=
  sun_margin_falsifiable_on_source _ (by
    simp only [InformationThermodynamics.biosphereNeuronalRate_ops_per_s]; norm_num)

theorem biosphere_below_sun_compute_ceiling_falsified :
    ¬ (biosphere_neuronal_rate_measurement.consistentWith
        (Set.Ici ((69 : ℝ) * 10 ^ 44))) := by
  intro h
  have hval : (biosphere_neuronal_rate_measurement.value : ℝ) ∈
      biosphere_neuronal_rate_measurement.interval :=
    biosphere_neuronal_rate_measurement.value_mem_interval
  have hin : (biosphere_neuronal_rate_measurement.value : ℝ) ∈
      Set.Ici ((69 : ℝ) * 10 ^ 44) := h hval
  simp [Set.mem_Ici, biosphere_neuronal_rate_measurement] at hin
  norm_num at hin

theorem solar_capacity_validation :
    (biosphere_neuronal_rate_measurement.value : ℝ) <
      (sun_landauer_rate_measurement.value : ℝ) ∧
    (biosphere_info_measurement.value : ℝ) <
      (sun_bekenstein_capacity_measurement.value : ℝ) ∧
    (energy_to_surpass_biosphere_measurement.value : ℝ) <
      (solar_luminosity_measurement.value : ℝ) :=
  ⟨biosphere_rate_below_sun_ceiling,
   biosphere_info_below_sun_capacity,
   surpass_energy_below_luminosity⟩

theorem solar_compute_landauer_ceiling_matches_derived :
    sun_landauer_rate_measurement.value =
      InformationThermodynamics.sunLandauerRate_ops_per_s ∧
    ((99 : ℚ) / 100 * InformationThermodynamics.solarLuminosity_W ≤
       sun_landauer_rate_measurement.value * Awareness.kB_J_per_K
         * InformationThermodynamics.solarTeff_K * Awareness.ln2_lb ∧
     sun_landauer_rate_measurement.value * Awareness.kB_J_per_K
         * InformationThermodynamics.solarTeff_K * Awareness.ln2_ub ≤
       InformationThermodynamics.solarLuminosity_W) ∧
    10 ^ 19 * InformationThermodynamics.biosphereNeuronalRate_ops_per_s ≤
      sun_landauer_rate_measurement.value ∧
    TestablePrediction.isConsistent (alpha := Biosphere_Below_Sun_Compute_Ceiling) :=
  ⟨sun_ceiling_locked_to_foundation,
   sun_ceiling_reconstructs_luminosity,
   by rw [sun_ceiling_locked_to_foundation]
      exact InformationThermodynamics.sun_landauer_margin_19_OOM,
   biosphere_consistent_below_sun_ceiling⟩

theorem solar_compute_bekenstein_and_surpass_matches_derived :
    sun_bekenstein_capacity_measurement.value =
      InformationThermodynamics.sunBekensteinCapacity_bits ∧
    biosphere_info_measurement.value =
      InformationThermodynamics.biosphereInfo_bits ∧
    10 ^ 44 * biosphere_info_measurement.value ≤
      sun_bekenstein_capacity_measurement.value ∧
    energy_to_surpass_biosphere_measurement.value =
      InformationThermodynamics.energyToSurpassBiosphere_W ∧
    solar_luminosity_measurement.value =
      InformationThermodynamics.solarLuminosity_W ∧
    10 ^ 15 * energy_to_surpass_biosphere_measurement.value <
      solar_luminosity_measurement.value :=
  ⟨by norm_num [sun_bekenstein_capacity_measurement,
                InformationThermodynamics.sunBekensteinCapacity_bits],
   by norm_num [biosphere_info_measurement,
                InformationThermodynamics.biosphereInfo_bits],
   by norm_num [biosphere_info_measurement, sun_bekenstein_capacity_measurement],
   by norm_num [energy_to_surpass_biosphere_measurement,
                InformationThermodynamics.energyToSurpassBiosphere_W],
   by norm_num [solar_luminosity_measurement,
                InformationThermodynamics.solarLuminosity_W],
   by norm_num [energy_to_surpass_biosphere_measurement, solar_luminosity_measurement]⟩

theorem solar_w5_surpass_power_and_cold_sink_matches_derived :
    biosphere_neuronal_rate_measurement.value =
      InformationThermodynamics.biosphereNeuronalRate_ops_per_s ∧
    ((biosphere_neuronal_rate_measurement.value * Awareness.kB_J_per_K *
        InformationThermodynamics.solarTeff_K * Awareness.ln2_lb : ℚ) : ℝ) ∈
      energy_to_surpass_biosphere_measurement.interval ∧
    ((biosphere_neuronal_rate_measurement.value * Awareness.kB_J_per_K *
        InformationThermodynamics.solarTeff_K * Awareness.ln2_ub : ℚ) : ℝ) ∈
      energy_to_surpass_biosphere_measurement.interval ∧
    10 ^ 3 * sun_landauer_rate_measurement.value <
      InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s ∧
    10 ^ 23 * biosphere_neuronal_rate_measurement.value ≤
      InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s ∧
    (biosphere_neuronal_rate_measurement.value : ℝ) ∈
      biosphere_neuronal_rate_measurement.interval ∧
    (solar_luminosity_measurement.value : ℝ) ∈
      solar_luminosity_measurement.interval ∧
    TestablePrediction.isConsistent (alpha := Biosphere_Below_Sun_Compute_Ceiling) := by
  refine ⟨by norm_num [biosphere_neuronal_rate_measurement,
                       InformationThermodynamics.biosphereNeuronalRate_ops_per_s],
          ?_, ?_,
          by norm_num [sun_landauer_rate_measurement,
                       InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s],
          by rw [show biosphere_neuronal_rate_measurement.value =
                   InformationThermodynamics.biosphereNeuronalRate_ops_per_s by
                   norm_num [biosphere_neuronal_rate_measurement,
                             InformationThermodynamics.biosphereNeuronalRate_ops_per_s]]
             exact InformationThermodynamics.sun_coldSink_margin_23_OOM,
          ?_, ?_,
          biosphere_consistent_below_sun_ceiling⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement, Awareness.kB_J_per_K,
               InformationThermodynamics.solarTeff_K, Awareness.ln2_lb,
               energy_to_surpass_biosphere_measurement]
    push_cast; constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement, Awareness.kB_J_per_K,
               InformationThermodynamics.solarTeff_K, Awareness.ln2_ub,
               energy_to_surpass_biosphere_measurement]
    push_cast; constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [biosphere_neuronal_rate_measurement]
  · rw [Measurement.interval, Set.mem_Icc]
    simp [solar_luminosity_measurement]

theorem solar_w5_bekenstein_and_stock_flow_matches_derived :
    Awareness.bekensteinCoef_lb_bits_per_kg_m * InformationThermodynamics.solarMass_kg *
        InformationThermodynamics.solarRadius_m ≤
      sun_bekenstein_capacity_measurement.value ∧
    sun_bekenstein_capacity_measurement.value ≤
      2 * (Awareness.bekensteinCoef_lb_bits_per_kg_m * InformationThermodynamics.solarMass_kg *
        InformationThermodynamics.solarRadius_m) ∧
    sun_landauer_rate_measurement.value <
      InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s ∧
    InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s <
      sun_bekenstein_capacity_measurement.value ∧
    (sun_bekenstein_capacity_measurement.value : ℝ) ∈
      sun_bekenstein_capacity_measurement.interval ∧
    (biosphere_info_measurement.value : ℝ) ∈
      biosphere_info_measurement.interval ∧
    (∀ b ∈ biosphere_info_measurement.interval,
      ∀ s ∈ sun_bekenstein_capacity_measurement.interval,
        b < s) := by
  refine ⟨by norm_num [Awareness.bekensteinCoef_lb_bits_per_kg_m,
                       InformationThermodynamics.solarMass_kg,
                       InformationThermodynamics.solarRadius_m,
                       sun_bekenstein_capacity_measurement],
          by norm_num [Awareness.bekensteinCoef_lb_bits_per_kg_m,
                       InformationThermodynamics.solarMass_kg,
                       InformationThermodynamics.solarRadius_m,
                       sun_bekenstein_capacity_measurement],
          by rw [sun_ceiling_locked_to_foundation]
             exact InformationThermodynamics.sun_landauer_below_lloyd_ceiling,
          by norm_num [InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s,
                       sun_bekenstein_capacity_measurement],
          ?_, ?_, ?_⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp [sun_bekenstein_capacity_measurement]
  · rw [Measurement.interval, Set.mem_Icc]
    simp [biosphere_info_measurement]
  · intro b hb s hs
    rw [Measurement.interval, Set.mem_Icc] at hb hs
    simp only [biosphere_info_measurement] at hb
    simp only [sun_bekenstein_capacity_measurement] at hs
    push_cast at hb hs
    linarith [hb.2, hs.1]

example :
    biosphere_neuronal_rate_measurement.value =
      InformationThermodynamics.biosphereNeuronalRate_ops_per_s :=
  solar_w5_surpass_power_and_cold_sink_matches_derived.1

assert_pure_kernel solar_compute_landauer_ceiling_matches_derived
assert_pure_kernel solar_compute_bekenstein_and_surpass_matches_derived
assert_pure_kernel solar_w5_surpass_power_and_cold_sink_matches_derived
assert_pure_kernel solar_w5_bekenstein_and_stock_flow_matches_derived

theorem solar_s989_stock_flow_horizon_and_sink_ratio_matches_derived :
    ((InformationThermodynamics.sunRadiatedPower.overHorizon
        (46 * 10 ^ 19) (by norm_num)).joules ≤
      InformationThermodynamics.sunRestEnergyStock.joules ∧
     InformationThermodynamics.sunRestEnergyStock.joules ≤
      (InformationThermodynamics.sunRadiatedPower.overHorizon
        (47 * 10 ^ 19) (by norm_num)).joules) ∧
    (2000 * sun_landauer_rate_measurement.value ≤
      InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s ∧
     InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s ≤
      2200 * sun_landauer_rate_measurement.value) ∧
    InformationThermodynamics.solarTeff_K /
      InformationThermodynamics.sinkTemperature_CMB.hi ∈ Set.Icc (2117 : ℚ) 2119 ∧
    InformationThermodynamics.solarTeff_K /
      InformationThermodynamics.sinkTemperature_CMB.lo ∈ Set.Icc (2117 : ℚ) 2119 ∧
    solar_luminosity_measurement.value =
      InformationThermodynamics.sunRadiatedPower.watts ∧
    (∀ P ∈ energy_to_surpass_biosphere_measurement.interval,
      ∀ L ∈ solar_luminosity_measurement.interval,
        (10 : ℝ) ^ 19 * P < L) := by
  refine ⟨InformationThermodynamics.restEnergy_is_radiated_over_1e20_seconds,
          by rw [sun_ceiling_locked_to_foundation]
             exact InformationThermodynamics.sink_rate_ratio_bracket,
          ?_, ?_,
          by norm_num [solar_luminosity_measurement,
                       InformationThermodynamics.sunRadiatedPower,
                       InformationThermodynamics.solarLuminosity_W],
          ?_⟩
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.solarTeff_K,
               InformationThermodynamics.sinkTemperature_CMB]
    constructor <;> norm_num
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.solarTeff_K,
               InformationThermodynamics.sinkTemperature_CMB]
    constructor <;> norm_num
  · intro P hP L hL
    rw [Measurement.interval, Set.mem_Icc] at hP hL
    simp only [energy_to_surpass_biosphere_measurement] at hP
    simp only [solar_luminosity_measurement] at hL
    push_cast at hP hL
    linarith [hP.2, hL.1]

theorem solar_s989_real_log2_landauer_and_interval_margin_matches_derived :
    ((99 / 100 : ℝ) * (solar_luminosity_measurement.value : ℝ) <
      (sun_landauer_rate_measurement.value : ℝ) * (Awareness.kB_J_per_K : ℝ) *
        (InformationThermodynamics.solarTeff_K : ℝ) * Real.log 2 ∧
     (sun_landauer_rate_measurement.value : ℝ) * (Awareness.kB_J_per_K : ℝ) *
        (InformationThermodynamics.solarTeff_K : ℝ) * Real.log 2 <
      (solar_luminosity_measurement.value : ℝ)) ∧
    (biosphere_neuronal_rate_measurement.value : ℝ) * (Awareness.kB_J_per_K : ℝ) *
      (InformationThermodynamics.solarTeff_K : ℝ) * Real.log 2 ∈
      energy_to_surpass_biosphere_measurement.interval ∧
    (∀ r_bio ∈ biosphere_neuronal_rate_measurement.interval,
      ∀ r_sun ∈ sun_landauer_rate_measurement.interval,
        (10 : ℝ) ^ 19 * r_bio < r_sun) ∧
    TestablePrediction.isConsistent (alpha := Biosphere_Below_Sun_Compute_Ceiling) ∧
    ¬ biosphere_neuronal_rate_measurement.consistentWith
        (Set.Ici ((69 : ℝ) * 10 ^ 44)) := by
  have hlb : (6931471803 / 10 ^ 10 : ℝ) < Real.log 2 := by
    simpa [Awareness.ln2_lb] using Awareness.ln2_lb_lt_log_two
  have hub : Real.log 2 < (6931471808 / 10 ^ 10 : ℝ) := by
    simpa [Awareness.ln2_ub] using Awareness.log_two_lt_ln2_ub
  refine ⟨?_, ?_, ?_,
          biosphere_consistent_below_sun_ceiling,
          biosphere_below_sun_compute_ceiling_falsified⟩
  · simp only [solar_luminosity_measurement, sun_landauer_rate_measurement,
               Awareness.kB_J_per_K, InformationThermodynamics.solarTeff_K]
    push_cast
    constructor <;> linarith
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement, Awareness.kB_J_per_K,
               InformationThermodynamics.solarTeff_K,
               energy_to_surpass_biosphere_measurement]
    push_cast
    constructor <;> linarith
  · intro r_bio hbio r_sun hsun
    rw [Measurement.interval, Set.mem_Icc] at hbio hsun
    simp only [biosphere_neuronal_rate_measurement] at hbio
    simp only [sun_landauer_rate_measurement] at hsun
    push_cast at hbio hsun
    linarith [hbio.2, hsun.1]

assert_pure_kernel solar_s989_stock_flow_horizon_and_sink_ratio_matches_derived
assert_pure_kernel solar_s989_real_log2_landauer_and_interval_margin_matches_derived

theorem solar_s993_theSun_substrate_fields_and_lloyd_cold_sink_margin_matches_derived :
    InformationThermodynamics.theSun.mass_kg = InformationThermodynamics.solarMass_kg ∧
    InformationThermodynamics.theSun.radius_m = InformationThermodynamics.solarRadius_m ∧
    InformationThermodynamics.theSun.teff_K = InformationThermodynamics.solarTeff_K ∧
    InformationThermodynamics.theSun.landauer_rate_ops_per_s =
      sun_landauer_rate_measurement.value ∧
    InformationThermodynamics.theSun.bekenstein_capacity_bits =
      sun_bekenstein_capacity_measurement.value ∧
    (0 < InformationThermodynamics.theSun.landauer_rate_ops_per_s ∧
     0 < InformationThermodynamics.theSun.bekenstein_capacity_bits) ∧
    72 * 10 ^ 30 * InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s =
      InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s ∧
    10 ^ 31 * InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s <
      InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s := by
  refine ⟨rfl, rfl, rfl,
          by norm_num [InformationThermodynamics.theSun,
                       InformationThermodynamics.sunLandauerRate_ops_per_s,
                       sun_landauer_rate_measurement],
          by norm_num [InformationThermodynamics.theSun,
                       InformationThermodynamics.sunBekensteinCapacity_bits,
                       sun_bekenstein_capacity_measurement],
          InformationThermodynamics.theSun_ceilings_positive,
          by norm_num [InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s,
                       InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s],
          by norm_num [InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s,
                       InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s]⟩

theorem solar_s993_landauer_power_per_op_and_surpass_luminosity_fraction_matches_derived :
    Awareness.kB_J_per_K * InformationThermodynamics.solarTeff_K * Awareness.ln2_lb ∈
      Set.Icc (5523 / 10 ^ 23 : ℚ) (5524 / 10 ^ 23 : ℚ) ∧
    Awareness.kB_J_per_K * InformationThermodynamics.solarTeff_K * Awareness.ln2_ub ∈
      Set.Icc (5523 / 10 ^ 23 : ℚ) (5524 / 10 ^ 23 : ℚ) ∧
    (((biosphere_neuronal_rate_measurement.value *
        (Awareness.kB_J_per_K * InformationThermodynamics.solarTeff_K * Awareness.ln2_lb) : ℚ) : ℝ) ∈
      energy_to_surpass_biosphere_measurement.interval ∧
     ((biosphere_neuronal_rate_measurement.value *
        (Awareness.kB_J_per_K * InformationThermodynamics.solarTeff_K * Awareness.ln2_ub) : ℚ) : ℝ) ∈
      energy_to_surpass_biosphere_measurement.interval) ∧
    energy_to_surpass_biosphere_measurement.value / solar_luminosity_measurement.value =
      11 / (7655 * 10 ^ 17) ∧
    energy_to_surpass_biosphere_measurement.value / solar_luminosity_measurement.value ∈
      Set.Icc (14 / 10 ^ 21 : ℚ) (15 / 10 ^ 21 : ℚ) := by
  refine ⟨?_, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Set.mem_Icc]
    simp only [Awareness.kB_J_per_K, InformationThermodynamics.solarTeff_K, Awareness.ln2_lb]
    constructor <;> norm_num
  · rw [Set.mem_Icc]
    simp only [Awareness.kB_J_per_K, InformationThermodynamics.solarTeff_K, Awareness.ln2_ub]
    constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement, Awareness.kB_J_per_K,
               InformationThermodynamics.solarTeff_K, Awareness.ln2_lb,
               energy_to_surpass_biosphere_measurement]
    constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement, Awareness.kB_J_per_K,
               InformationThermodynamics.solarTeff_K, Awareness.ln2_ub,
               energy_to_surpass_biosphere_measurement]
    constructor <;> norm_num
  · norm_num [energy_to_surpass_biosphere_measurement, solar_luminosity_measurement]
  · rw [Set.mem_Icc]
    simp only [energy_to_surpass_biosphere_measurement, solar_luminosity_measurement]
    constructor <;> norm_num

assert_pure_kernel solar_s993_theSun_substrate_fields_and_lloyd_cold_sink_margin_matches_derived
assert_pure_kernel solar_s993_landauer_power_per_op_and_surpass_luminosity_fraction_matches_derived

theorem solar_s997_bekenstein_refresh_time_and_biosphere_headroom_matches_derived :
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.sunLandauerRate_ops_per_s =
      (12 / 23) * 10 ^ 37 ∧
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.sunLandauerRate_ops_per_s ∈
      Set.Icc (5217 * 10 ^ 33 : ℚ) (5218 * 10 ^ 33 : ℚ) ∧
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s =
      24 * 10 ^ 32 ∧
    InformationThermodynamics.sunLandauerRate_ops_per_s /
      biosphere_neuronal_rate_measurement.value = 69 * 10 ^ 18 ∧
    (∀ r_bio ∈ biosphere_neuronal_rate_measurement.interval,
      ((InformationThermodynamics.sunLandauerRate_ops_per_s : ℚ) : ℝ) - r_bio ∈
        Set.Icc (6899 * 10 ^ 42 : ℝ) (6900 * 10 ^ 42 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunBekensteinCapacity_bits,
              InformationThermodynamics.sunLandauerRate_ops_per_s]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunBekensteinCapacity_bits,
               InformationThermodynamics.sunLandauerRate_ops_per_s]
    constructor <;> norm_num
  · norm_num [InformationThermodynamics.sunBekensteinCapacity_bits,
              InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s]
  · norm_num [InformationThermodynamics.sunLandauerRate_ops_per_s,
              biosphere_neuronal_rate_measurement]
  · intro r_bio hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [biosphere_neuronal_rate_measurement] at hr
    rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunLandauerRate_ops_per_s]
    push_cast at hr ⊢
    constructor <;> linarith [hr.1, hr.2]

theorem solar_s997_iau_to_sorce_luminosity_shift_and_mass_power_density_matches_derived :
    InformationThermodynamics.solarLuminosity_W = solar_luminosity_measurement.value ∧
    InformationThermodynamics.sunRestEnergy_J /
      InformationThermodynamics.solarLuminosity_W =
      (7152 / 1531) * 10 ^ 20 ∧
    InformationThermodynamics.sunRestEnergy_J /
      InformationThermodynamics.solarLuminosity_W ∈
      Set.Icc (4671 * 10 ^ 17 : ℚ) (4672 * 10 ^ 17 : ℚ) ∧
    InformationThermodynamics.solarLuminosity_W /
      InformationThermodynamics.solarMass_kg = 38275 / (1989 * 10 ^ 5) ∧
    InformationThermodynamics.solarLuminosity_W /
      InformationThermodynamics.solarMass_kg ∈
      Set.Icc (1924 / 10 ^ 7 : ℚ) (1925 / 10 ^ 7 : ℚ) ∧
    (∀ L ∈ solar_luminosity_measurement.interval,
      L / ((InformationThermodynamics.solarMass_kg : ℚ) : ℝ) ∈
        Set.Icc (1923 / 10 ^ 7 : ℝ) (1926 / 10 ^ 7 : ℝ)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunRestEnergy_J,
              InformationThermodynamics.solarLuminosity_W]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunRestEnergy_J,
               InformationThermodynamics.solarLuminosity_W]
    constructor <;> norm_num
  · norm_num [InformationThermodynamics.solarLuminosity_W,
              InformationThermodynamics.solarMass_kg]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.solarLuminosity_W,
               InformationThermodynamics.solarMass_kg]
    constructor <;> norm_num
  · intro L hL
    rw [Measurement.interval, Set.mem_Icc] at hL
    simp only [solar_luminosity_measurement] at hL
    rw [Set.mem_Icc]
    simp only [InformationThermodynamics.solarMass_kg]
    push_cast at hL ⊢
    constructor <;> linarith [hL.1, hL.2]

assert_pure_kernel solar_s997_bekenstein_refresh_time_and_biosphere_headroom_matches_derived
assert_pure_kernel solar_s997_iau_to_sorce_luminosity_shift_and_mass_power_density_matches_derived

theorem solar_s1001_bekenstein_to_biosphere_memory_ratio_and_interval_matches_derived :
    InformationThermodynamics.sunBekensteinCapacity_bits =
      sun_bekenstein_capacity_measurement.value ∧
    InformationThermodynamics.sunBekensteinCapacity_bits /
      biosphere_info_measurement.value = 36 * 10 ^ 43 ∧
    (∀ c_sun ∈ sun_bekenstein_capacity_measurement.interval,
      c_sun / ((biosphere_info_measurement.value : ℚ) : ℝ) ∈
        Set.Icc (26 * 10 ^ 43 : ℝ) (46 * 10 ^ 43 : ℝ)) ∧
    (∀ i_bio ∈ biosphere_info_measurement.interval,
      ((InformationThermodynamics.sunBekensteinCapacity_bits : ℚ) : ℝ) - i_bio ∈
        Set.Icc (3599 * 10 ^ 79 : ℝ) (3600 * 10 ^ 79 : ℝ)) ∧
    sun_bekenstein_capacity_measurement.consistentWith
      (Set.Icc (26 * 10 ^ 81 : ℝ) (46 * 10 ^ 81 : ℝ)) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunBekensteinCapacity_bits,
              biosphere_info_measurement]
  · intro c_sun hc
    rw [Measurement.interval, Set.mem_Icc] at hc
    simp only [sun_bekenstein_capacity_measurement] at hc
    rw [Set.mem_Icc]
    simp only [biosphere_info_measurement]
    push_cast at hc ⊢
    constructor <;> linarith [hc.1, hc.2]
  · intro i_bio hi
    rw [Measurement.interval, Set.mem_Icc] at hi
    simp only [biosphere_info_measurement] at hi
    rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunBekensteinCapacity_bits]
    push_cast at hi ⊢
    constructor <;> linarith [hi.1, hi.2]
  · rw [Measurement.consistentWith_Icc_iff]
    simp only [sun_bekenstein_capacity_measurement]
    push_cast
    constructor <;> norm_num

theorem solar_s1001_cold_sink_to_photosphere_efficiency_and_landauer_interval_matches_derived :
    InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s /
      InformationThermodynamics.sunLandauerRate_ops_per_s = 50000 / 23 ∧
    InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s /
      InformationThermodynamics.sunLandauerRate_ops_per_s ∈
      Set.Icc (2173 : ℚ) 2174 ∧
    InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s /
      biosphere_neuronal_rate_measurement.value = 15 * 10 ^ 22 ∧
    (∀ r_sun ∈ sun_landauer_rate_measurement.interval,
      r_sun / ((biosphere_neuronal_rate_measurement.value : ℚ) : ℝ) ∈
        Set.Icc (39 * 10 ^ 18 : ℝ) (99 * 10 ^ 18 : ℝ)) ∧
    sun_landauer_rate_measurement.consistentWith
      (Set.Icc (39 * 10 ^ 44 : ℝ) (99 * 10 ^ 44 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s,
              InformationThermodynamics.sunLandauerRate_ops_per_s]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s,
               InformationThermodynamics.sunLandauerRate_ops_per_s]
    constructor <;> norm_num
  · norm_num [InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s,
              biosphere_neuronal_rate_measurement]
  · intro r_sun hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [sun_landauer_rate_measurement] at hr
    rw [Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement]
    push_cast at hr ⊢
    constructor <;> linarith [hr.1, hr.2]
  · rw [Measurement.consistentWith_Icc_iff]
    simp only [sun_landauer_rate_measurement]
    push_cast
    constructor <;> norm_num

assert_pure_kernel solar_s1001_bekenstein_to_biosphere_memory_ratio_and_interval_matches_derived
assert_pure_kernel solar_s1001_cold_sink_to_photosphere_efficiency_and_landauer_interval_matches_derived

theorem solar_s1005_lloyd_to_bekenstein_refresh_and_cold_sink_headroom_matches_derived :
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s = 100 / 3 ∧
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s ∈
      Set.Icc (33 : ℚ) 34 ∧
    InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s /
      InformationThermodynamics.sunBekensteinCapacity_bits = 3 / 100 ∧
    InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s /
      biosphere_neuronal_rate_measurement.value = 108 * 10 ^ 53 ∧
    (∀ r_bio ∈ biosphere_neuronal_rate_measurement.interval,
      ((InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s : ℚ) : ℝ) - r_bio ∈
        Set.Icc (14999 * 10 ^ 45 : ℝ) (15000 * 10 ^ 45 : ℝ)) ∧
    biosphere_neuronal_rate_measurement.consistentWith
      (Set.Icc (9 * 10 ^ 25 : ℝ) (11 * 10 ^ 25 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunBekensteinCapacity_bits,
              InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunBekensteinCapacity_bits,
               InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s]
    constructor <;> norm_num
  · norm_num [InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s,
              InformationThermodynamics.sunBekensteinCapacity_bits]
  · norm_num [InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s,
              biosphere_neuronal_rate_measurement]
  · intro r_bio hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [biosphere_neuronal_rate_measurement] at hr
    rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunLandauerRate_coldSink_ops_per_s]
    push_cast at hr ⊢
    constructor <;> linarith [hr.1, hr.2]
  · rw [Measurement.consistentWith_Icc_iff]
    simp only [biosphere_neuronal_rate_measurement]
    push_cast
    constructor <;> norm_num

theorem solar_s1005_rest_energy_per_bekenstein_bit_and_biosphere_refresh_matches_derived :
    InformationThermodynamics.sunRestEnergy_J /
      InformationThermodynamics.sunBekensteinCapacity_bits =
      149 / (3 * 10 ^ 37) ∧
    InformationThermodynamics.sunRestEnergy_J /
      InformationThermodynamics.sunBekensteinCapacity_bits ∈
      Set.Icc (496 / 10 ^ 38 : ℚ) (497 / 10 ^ 38 : ℚ) ∧
    biosphere_info_measurement.value /
      biosphere_neuronal_rate_measurement.value = 10 ^ 12 ∧
    (InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.sunLandauerRate_ops_per_s) /
      (biosphere_info_measurement.value /
        biosphere_neuronal_rate_measurement.value) =
      (12 / 23) * 10 ^ 25 ∧
    (∀ i_bio ∈ biosphere_info_measurement.interval,
      i_bio / ((biosphere_neuronal_rate_measurement.value : ℚ) : ℝ) ∈
        Set.Icc (9 * 10 ^ 11 : ℝ) (11 * 10 ^ 11 : ℝ)) ∧
    biosphere_info_measurement.consistentWith
      (Set.Icc (9 * 10 ^ 37 : ℝ) (11 * 10 ^ 37 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunRestEnergy_J,
              InformationThermodynamics.sunBekensteinCapacity_bits]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunRestEnergy_J,
               InformationThermodynamics.sunBekensteinCapacity_bits]
    constructor <;> norm_num
  · norm_num [biosphere_info_measurement, biosphere_neuronal_rate_measurement]
  · norm_num [InformationThermodynamics.sunBekensteinCapacity_bits,
              InformationThermodynamics.sunLandauerRate_ops_per_s,
              biosphere_info_measurement,
              biosphere_neuronal_rate_measurement]
  · intro i_bio hi
    rw [Measurement.interval, Set.mem_Icc] at hi
    simp only [biosphere_info_measurement] at hi
    rw [Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement]
    push_cast at hi ⊢
    constructor <;> linarith [hi.1, hi.2]
  · rw [Measurement.consistentWith_Icc_iff]
    simp only [biosphere_info_measurement]
    push_cast
    constructor <;> norm_num

assert_pure_kernel solar_s1005_lloyd_to_bekenstein_refresh_and_cold_sink_headroom_matches_derived
assert_pure_kernel solar_s1005_rest_energy_per_bekenstein_bit_and_biosphere_refresh_matches_derived

theorem solar_s1009_lloyd_per_kg_matches_derived :
    InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s /
      InformationThermodynamics.solarMass_kg =
      (12 / 221) * 10 ^ 52 ∧
    InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s /
      InformationThermodynamics.solarMass_kg ∈
      Set.Icc (5429 * 10 ^ 47 : ℚ) (5430 * 10 ^ 47 : ℚ) ∧
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.solarMass_kg =
      (4 / 221) * 10 ^ 54 ∧
    InformationThermodynamics.sunBekensteinCapacity_bits /
      InformationThermodynamics.solarMass_kg ∈
      Set.Icc (1809 * 10 ^ 49 : ℚ) (1810 * 10 ^ 49 : ℚ) ∧
    InformationThermodynamics.sunLandauerRate_ops_per_s /
      InformationThermodynamics.solarMass_kg =
      (23 / 663) * 10 ^ 17 ∧
    (∀ r_sun ∈ sun_landauer_rate_measurement.interval,
      r_sun / ((InformationThermodynamics.solarMass_kg : ℚ) : ℝ) ∈
        Set.Icc (19 * 10 ^ 14 : ℝ) (50 * 10 ^ 14 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num [InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s,
              InformationThermodynamics.solarMass_kg]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunLloydRestEnergyCeiling_ops_per_s,
               InformationThermodynamics.solarMass_kg]
    constructor <;> norm_num
  · norm_num [InformationThermodynamics.sunBekensteinCapacity_bits,
              InformationThermodynamics.solarMass_kg]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunBekensteinCapacity_bits,
               InformationThermodynamics.solarMass_kg]
    constructor <;> norm_num
  · norm_num [InformationThermodynamics.sunLandauerRate_ops_per_s,
              InformationThermodynamics.solarMass_kg]
  · intro r_sun hr
    rw [Measurement.interval, Set.mem_Icc] at hr
    simp only [sun_landauer_rate_measurement] at hr
    rw [Set.mem_Icc]
    simp only [InformationThermodynamics.solarMass_kg]
    push_cast at hr ⊢
    constructor <;> linarith [hr.1, hr.2]

theorem solar_s1009_surpass_power_matches_derived :
    energy_to_surpass_biosphere_measurement.value /
      biosphere_neuronal_rate_measurement.value =
      11 / (2 * 10 ^ 20) ∧
    InformationThermodynamics.sunRestEnergy_J /
      energy_to_surpass_biosphere_measurement.value =
      (1788 / 55) * 10 ^ 39 ∧
    InformationThermodynamics.sunRestEnergy_J /
      energy_to_surpass_biosphere_measurement.value ∈
      Set.Icc (3250 * 10 ^ 37 : ℚ) (3251 * 10 ^ 37 : ℚ) ∧
    (∀ E_surp ∈ energy_to_surpass_biosphere_measurement.interval,
      E_surp / ((biosphere_neuronal_rate_measurement.value : ℚ) : ℝ) ∈
        Set.Icc (35 / 10 ^ 21 : ℝ) (75 / 10 ^ 21 : ℝ)) ∧
    energy_to_surpass_biosphere_measurement.consistentWith
      (Set.Icc (35 * 10 ^ 5 : ℝ) (75 * 10 ^ 5 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [energy_to_surpass_biosphere_measurement,
              biosphere_neuronal_rate_measurement]
  · norm_num [InformationThermodynamics.sunRestEnergy_J,
              energy_to_surpass_biosphere_measurement]
  · rw [Set.mem_Icc]
    simp only [InformationThermodynamics.sunRestEnergy_J,
               energy_to_surpass_biosphere_measurement]
    constructor <;> norm_num
  · intro E_surp hE
    rw [Measurement.interval, Set.mem_Icc] at hE
    simp only [energy_to_surpass_biosphere_measurement] at hE
    rw [Set.mem_Icc]
    simp only [biosphere_neuronal_rate_measurement]
    push_cast at hE ⊢
    constructor <;> linarith [hE.1, hE.2]
  · rw [Measurement.consistentWith_Icc_iff]
    simp only [energy_to_surpass_biosphere_measurement]
    push_cast
    constructor <;> norm_num

assert_pure_kernel solar_s1009_lloyd_per_kg_matches_derived
assert_pure_kernel solar_s1009_surpass_power_matches_derived

end PhysProof
