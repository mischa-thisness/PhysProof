import PhysProof.Foundations.InformationThermodynamics.ThermoTriangle

/-! Solar Compute Substrate — The Sun viewed as a physical computational substrate, against the terrestrial biosphere. -/

set_option linter.style.longLine false

namespace PhysProof
namespace InformationThermodynamics

def solarRadius_m : ℚ := 6957 * 10 ^ 5

def solarLuminosity_W : ℚ := 38275 * 10 ^ 22

def solarTeff_K : ℚ := 5772

def solarMass_kg : ℚ := 1989 * 10 ^ 27

def sunRestEnergy_J : ℚ := 1788 * 10 ^ 44

structure PhysicalBracket where
  lo : ℚ
  hi : ℚ
  source : String
  wf : lo ≤ hi

namespace PhysicalBracket

def mem (c : PhysicalBracket) (q : ℚ) : Prop := c.lo ≤ q ∧ q ≤ c.hi

noncomputable def toIcc (c : PhysicalBracket) : Set ℝ := Set.Icc (c.lo : ℝ) (c.hi : ℝ)

end PhysicalBracket

def sinkTemperature_photosphere : PhysicalBracket :=
  ⟨5772, 5772, "IAU 2015 Res B3 nominal solar effective temperature", by norm_num⟩

def sinkTemperature_CMB : PhysicalBracket :=
  ⟨2725 / 1000, 2726 / 1000, "Fixsen 2009, ApJ 707:916 — T_CMB = 2.7255 ± 0.0006 K", by norm_num⟩

structure PowerBudget where
  watts : ℚ
  watts_pos : 0 < watts

structure EnergyBudget where
  joules : ℚ
  joules_pos : 0 < joules

def PowerBudget.overHorizon (p : PowerBudget) (t_s : ℚ) (ht : 0 < t_s) :
    EnergyBudget :=
  ⟨p.watts * t_s, mul_pos p.watts_pos ht⟩

def sunRadiatedPower : PowerBudget :=
  ⟨solarLuminosity_W, by norm_num [solarLuminosity_W]⟩

def sunRestEnergyStock : EnergyBudget :=
  ⟨sunRestEnergy_J, by norm_num [sunRestEnergy_J]⟩

theorem restEnergy_is_radiated_over_1e20_seconds :
    (sunRadiatedPower.overHorizon (46 * 10 ^ 19) (by norm_num)).joules
      ≤ sunRestEnergyStock.joules ∧
    sunRestEnergyStock.joules
      ≤ (sunRadiatedPower.overHorizon (47 * 10 ^ 19) (by norm_num)).joules := by
  constructor <;>
  · simp only [PowerBudget.overHorizon, sunRadiatedPower, sunRestEnergyStock,
      solarLuminosity_W, sunRestEnergy_J]
    norm_num

def sunLandauerRate_ops_per_s : ℚ := 69 * 10 ^ 44

def sunLandauerRate_coldSink_ops_per_s : ℚ := 15 * 10 ^ 48

theorem sink_rate_ratio_bracket :
    2000 * sunLandauerRate_ops_per_s ≤ sunLandauerRate_coldSink_ops_per_s ∧
    sunLandauerRate_coldSink_ops_per_s ≤ 2200 * sunLandauerRate_ops_per_s := by
  constructor <;>
  · simp only [sunLandauerRate_ops_per_s, sunLandauerRate_coldSink_ops_per_s]
    norm_num

def sunBekensteinCapacity_bits : ℚ := 36 * 10 ^ 81

def sunLloydRestEnergyCeiling_ops_per_s : ℚ := 108 * 10 ^ 79

def biosphereNeuronalRate_ops_per_s : ℚ := 10 ^ 26

def biosphereInfo_bits : ℚ := 10 ^ 38

def energyToSurpassBiosphere_W : ℚ := 55 * 10 ^ 5

structure SolarComputeSubstrate where
  mass_kg : ℚ
  radius_m : ℚ
  teff_K : ℚ
  landauer_rate_ops_per_s : ℚ
  bekenstein_capacity_bits : ℚ
  mass_pos : 0 < mass_kg
  radius_pos : 0 < radius_m
  teff_pos : 0 < teff_K

def theSun : SolarComputeSubstrate where
  mass_kg := solarMass_kg
  radius_m := solarRadius_m
  teff_K := solarTeff_K
  landauer_rate_ops_per_s := sunLandauerRate_ops_per_s
  bekenstein_capacity_bits := sunBekensteinCapacity_bits
  mass_pos := by norm_num [solarMass_kg]
  radius_pos := by norm_num [solarRadius_m]
  teff_pos := by norm_num [solarTeff_K]

theorem sun_landauer_rate_exceeds_biosphere :
    biosphereNeuronalRate_ops_per_s < sunLandauerRate_ops_per_s := by
  simp only [biosphereNeuronalRate_ops_per_s, sunLandauerRate_ops_per_s]
  norm_num

theorem sun_bekenstein_capacity_exceeds_biosphere :
    biosphereInfo_bits < sunBekensteinCapacity_bits := by
  simp only [biosphereInfo_bits, sunBekensteinCapacity_bits]
  norm_num

theorem sun_coldSink_rate_exceeds_biosphere :
    biosphereNeuronalRate_ops_per_s < sunLandauerRate_coldSink_ops_per_s := by
  simp only [biosphereNeuronalRate_ops_per_s, sunLandauerRate_coldSink_ops_per_s]
  norm_num

theorem coldSink_above_photospheric_rate :
    sunLandauerRate_ops_per_s < sunLandauerRate_coldSink_ops_per_s := by
  simp only [sunLandauerRate_ops_per_s, sunLandauerRate_coldSink_ops_per_s]
  norm_num

theorem sun_landauer_margin_19_OOM :
    10 ^ 19 * biosphereNeuronalRate_ops_per_s ≤ sunLandauerRate_ops_per_s := by
  simp only [biosphereNeuronalRate_ops_per_s, sunLandauerRate_ops_per_s]
  norm_num

theorem sun_coldSink_margin_23_OOM :
    10 ^ 23 * biosphereNeuronalRate_ops_per_s ≤ sunLandauerRate_coldSink_ops_per_s := by
  simp only [biosphereNeuronalRate_ops_per_s, sunLandauerRate_coldSink_ops_per_s]
  norm_num

theorem sun_bekenstein_margin_44_OOM :
    10 ^ 44 * biosphereInfo_bits ≤ sunBekensteinCapacity_bits := by
  simp only [biosphereInfo_bits, sunBekensteinCapacity_bits]
  norm_num

theorem biosphere_surpass_energy_bound :
    10 ^ 15 * energyToSurpassBiosphere_W < solarLuminosity_W := by
  simp only [energyToSurpassBiosphere_W, solarLuminosity_W]
  norm_num

theorem sun_landauer_below_lloyd_ceiling :
    sunLandauerRate_ops_per_s < sunLloydRestEnergyCeiling_ops_per_s := by
  simp only [sunLandauerRate_ops_per_s, sunLloydRestEnergyCeiling_ops_per_s]
  norm_num

theorem theSun_ceilings_positive :
    (0 : ℚ) < theSun.landauer_rate_ops_per_s ∧
    (0 : ℚ) < theSun.bekenstein_capacity_bits := by
  refine ⟨?_, ?_⟩ <;> simp only [theSun, sunLandauerRate_ops_per_s,
    sunBekensteinCapacity_bits] <;> positivity

theorem solar_capacity_dwarfs_biosphere :
    biosphereNeuronalRate_ops_per_s < sunLandauerRate_ops_per_s ∧
    biosphereInfo_bits < sunBekensteinCapacity_bits ∧
    10 ^ 19 * biosphereNeuronalRate_ops_per_s ≤ sunLandauerRate_ops_per_s ∧
    10 ^ 44 * biosphereInfo_bits ≤ sunBekensteinCapacity_bits ∧
    10 ^ 15 * energyToSurpassBiosphere_W < solarLuminosity_W :=
  ⟨sun_landauer_rate_exceeds_biosphere,
   sun_bekenstein_capacity_exceeds_biosphere,
   sun_landauer_margin_19_OOM,
   sun_bekenstein_margin_44_OOM,
   biosphere_surpass_energy_bound⟩

end InformationThermodynamics
end PhysProof
