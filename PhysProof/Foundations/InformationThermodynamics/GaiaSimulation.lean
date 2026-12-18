import PhysProof.Foundations.InformationThermodynamics.SolarComputeSubstrate

/-! Gaia Simulation — Gaia (the biosphere/technosphere) transduces the Sun's energy into computation. -/

set_option linter.style.longLine false

namespace PhysProof
namespace InformationThermodynamics

def livingBiosphere_atoms : ℚ := 10 ^ 41

def gaianEnvelope_atoms : ℚ := 10 ^ 47

def wholeEarth_atoms : ℚ := 13 * 10 ^ 49

theorem gaia_atom_ladder :
    livingBiosphere_atoms < gaianEnvelope_atoms ∧
    gaianEnvelope_atoms < wholeEarth_atoms := by
  constructor <;>
  · simp only [livingBiosphere_atoms, gaianEnvelope_atoms, wholeEarth_atoms]
    norm_num

def opsPerAtomStep_classical : ℚ := 10 ^ 4

def opsPerAtomStep_abInitio : ℚ := 10 ^ 7

def stepsPerSec_realtime : ℚ := 10 ^ 15

def opsPerAtomSec_classical : ℚ := opsPerAtomStep_classical * stepsPerSec_realtime

def opsPerAtomSec_abInitio : ℚ := opsPerAtomStep_abInitio * stepsPerSec_realtime

structure SimCostModel where
  name : String
  opsPerAtomStep : ℚ
  stepsPerSec : ℚ

def classicalMD : SimCostModel :=
  ⟨"classical MD (force fields), 1 fs real-time", opsPerAtomStep_classical,
    stepsPerSec_realtime⟩

def abInitioDFT : SimCostModel :=
  ⟨"ab-initio DFT (polynomial; NOT quantum-exact), 1 fs real-time",
    opsPerAtomStep_abInitio, stepsPerSec_realtime⟩

def SimCostModel.cost (m : SimCostModel) (atoms : ℚ) : ℚ :=
  atoms * m.opsPerAtomStep * m.stepsPerSec

def selfModelCompression : ℚ := 1

def technosphere_ops_per_s : ℚ := 10 ^ 22

structure SimRegime where
  atoms : ℚ
  opsPerAtomStep : ℚ
  stepsPerSec : ℚ

def SimRegime.computeCost (r : SimRegime) : ℚ :=
  r.atoms * r.opsPerAtomStep * r.stepsPerSec

def SimRegime.feasibleWith (r : SimRegime) (R : ℚ) : Prop := r.computeCost ≤ R

def gaiaRealtimeClassical : SimRegime where
  atoms := wholeEarth_atoms
  opsPerAtomStep := opsPerAtomStep_classical
  stepsPerSec := stepsPerSec_realtime

def gaiaRealtimeAbInitio : SimRegime where
  atoms := wholeEarth_atoms
  opsPerAtomStep := opsPerAtomStep_abInitio
  stepsPerSec := stepsPerSec_realtime

def biosphereRealtimeClassical : SimRegime where
  atoms := livingBiosphere_atoms
  opsPerAtomStep := opsPerAtomStep_classical
  stepsPerSec := stepsPerSec_realtime

def computeForRealtimeClassical (N : ℚ) : ℚ := N * opsPerAtomSec_classical

def maxAtomsRealtimeClassical (R : ℚ) : ℚ := R / opsPerAtomSec_classical

theorem sun_radiated_below_biosphere_realtime :
    sunLandauerRate_coldSink_ops_per_s < biosphereRealtimeClassical.computeCost := by
  simp only [sunLandauerRate_coldSink_ops_per_s, biosphereRealtimeClassical,
    SimRegime.computeCost, livingBiosphere_atoms, opsPerAtomStep_classical,
    stepsPerSec_realtime]
  norm_num

theorem sun_radiated_below_wholeEarth_realtime :
    sunLandauerRate_coldSink_ops_per_s < gaiaRealtimeClassical.computeCost := by
  simp only [sunLandauerRate_coldSink_ops_per_s, gaiaRealtimeClassical,
    SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_classical,
    stepsPerSec_realtime]
  norm_num

theorem sun_restEnergy_suffices_wholeEarth_realtime :
    gaiaRealtimeClassical.computeCost < sunLloydRestEnergyCeiling_ops_per_s := by
  simp only [gaiaRealtimeClassical, SimRegime.computeCost, wholeEarth_atoms,
    opsPerAtomStep_classical, stepsPerSec_realtime, sunLloydRestEnergyCeiling_ops_per_s]
  norm_num

theorem sun_restEnergy_suffices_wholeEarth_abInitio :
    gaiaRealtimeAbInitio.computeCost < sunLloydRestEnergyCeiling_ops_per_s := by
  simp only [gaiaRealtimeAbInitio, SimRegime.computeCost, wholeEarth_atoms,
    opsPerAtomStep_abInitio, stepsPerSec_realtime, sunLloydRestEnergyCeiling_ops_per_s]
  norm_num

theorem engulf_gaia_requires_restEnergy :
    ¬ gaiaRealtimeAbInitio.feasibleWith sunLandauerRate_coldSink_ops_per_s ∧
    gaiaRealtimeAbInitio.feasibleWith sunLloydRestEnergyCeiling_ops_per_s := by
  constructor
  · simp only [SimRegime.feasibleWith, gaiaRealtimeAbInitio, SimRegime.computeCost,
      wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      sunLandauerRate_coldSink_ops_per_s, not_le]
    norm_num
  · simp only [SimRegime.feasibleWith, gaiaRealtimeAbInitio, SimRegime.computeCost,
      wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      sunLloydRestEnergyCeiling_ops_per_s]
    norm_num

theorem one_sun_atom_capacity :
    (10 ^ 30 ≤ maxAtomsRealtimeClassical sunLandauerRate_coldSink_ops_per_s ∧
      maxAtomsRealtimeClassical sunLandauerRate_coldSink_ops_per_s ≤ 2 * 10 ^ 30) ∧
    maxAtomsRealtimeClassical sunLandauerRate_coldSink_ops_per_s < livingBiosphere_atoms := by
  refine ⟨⟨?_, ?_⟩, ?_⟩ <;>
  · simp only [maxAtomsRealtimeClassical, sunLandauerRate_coldSink_ops_per_s,
      opsPerAtomSec_classical, opsPerAtomStep_classical, stepsPerSec_realtime,
      livingBiosphere_atoms]
    norm_num

theorem biosphere_realtime_sun_deficit :
    10 ^ 10 * sunLandauerRate_coldSink_ops_per_s < biosphereRealtimeClassical.computeCost ∧
    biosphereRealtimeClassical.computeCost < 10 ^ 11 * sunLandauerRate_coldSink_ops_per_s := by
  constructor <;>
  · simp only [biosphereRealtimeClassical, SimRegime.computeCost, livingBiosphere_atoms,
      opsPerAtomStep_classical, stepsPerSec_realtime, sunLandauerRate_coldSink_ops_per_s]
    norm_num

theorem technosphere_coverage_negligible :
    10 ^ 46 * maxAtomsRealtimeClassical technosphere_ops_per_s < wholeEarth_atoms := by
  simp only [maxAtomsRealtimeClassical, technosphere_ops_per_s, opsPerAtomSec_classical,
    opsPerAtomStep_classical, stepsPerSec_realtime, wholeEarth_atoms]
  norm_num

theorem lloyd_budget_engulfs_gaia :
    wholeEarth_atoms ≤ maxAtomsRealtimeClassical sunLloydRestEnergyCeiling_ops_per_s := by
  simp only [maxAtomsRealtimeClassical, sunLloydRestEnergyCeiling_ops_per_s,
    opsPerAtomSec_classical, opsPerAtomStep_classical, stepsPerSec_realtime, wholeEarth_atoms]
  norm_num

def observablesPerAtom : ℚ := 6

def wholeEarth_validated_observables : ℚ := observablesPerAtom * wholeEarth_atoms

theorem wholeEarth_observable_count :
    wholeEarth_validated_observables = 78 * 10 ^ 49 := by
  simp only [wholeEarth_validated_observables, observablesPerAtom, wholeEarth_atoms]
  norm_num

def ultimateLaptop_ops_per_kg : ℚ := 54258 * 10 ^ 46

def computroniumMass_kg (R : ℚ) : ℚ := R / ultimateLaptop_ops_per_kg

def asteroidBeltMass_kg : ℚ := 3 * 10 ^ 21
def mercuryMass_kg : ℚ := 33 * 10 ^ 22
def earthMass_kg : ℚ := 597 * 10 ^ 22

def dysonSwarmArea_m2 : ℚ := 281 * 10 ^ 21

def collectorArealDensity_kg_per_m2 : ℚ := 1

def dysonSwarmMass_at (d : ℚ) : ℚ := dysonSwarmArea_m2 * d

def dysonSwarmMass_kg : ℚ := dysonSwarmArea_m2 * collectorArealDensity_kg_per_m2

theorem dyson_swarm_mercury_flip_point :
    (∀ d : ℚ, 0 ≤ d → d ≤ 117 / 100 → dysonSwarmMass_at d < mercuryMass_kg) ∧
    (∀ d : ℚ, 12 / 10 ≤ d → mercuryMass_kg < dysonSwarmMass_at d) := by
  constructor
  · intro d _h0 h117
    simp only [dysonSwarmMass_at, dysonSwarmArea_m2, mercuryMass_kg]
    linarith
  · intro d h12
    simp only [dysonSwarmMass_at, dysonSwarmArea_m2, mercuryMass_kg]
    linarith

theorem dyson_swarm_below_mercury_at_statite_density :
    100 * dysonSwarmMass_at (1 / 100) < mercuryMass_kg := by
  simp only [dysonSwarmMass_at, dysonSwarmArea_m2, mercuryMass_kg]
  norm_num

theorem gaia_abInitio_computronium_bracket :
    10 ^ 21 ≤ computroniumMass_kg gaiaRealtimeAbInitio.computeCost ∧
    computroniumMass_kg gaiaRealtimeAbInitio.computeCost < 10 ^ 22 := by
  constructor <;>
  · simp only [computroniumMass_kg, ultimateLaptop_ops_per_kg, gaiaRealtimeAbInitio,
      SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime]
    norm_num

theorem computronium_near_belt_scale :
    asteroidBeltMass_kg / 2 < computroniumMass_kg gaiaRealtimeAbInitio.computeCost ∧
    computroniumMass_kg gaiaRealtimeAbInitio.computeCost < 2 * asteroidBeltMass_kg := by
  constructor <;>
  · simp only [computroniumMass_kg, ultimateLaptop_ops_per_kg, gaiaRealtimeAbInitio,
      SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      asteroidBeltMass_kg]
    norm_num

theorem computronium_below_earth_mass :
    10 ^ 3 * computroniumMass_kg gaiaRealtimeAbInitio.computeCost < earthMass_kg := by
  simp only [computroniumMass_kg, ultimateLaptop_ops_per_kg, gaiaRealtimeAbInitio,
    SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime,
    earthMass_kg]
  norm_num

theorem material_program_is_planetary :
    dysonSwarmMass_kg < earthMass_kg ∧
    computroniumMass_kg gaiaRealtimeAbInitio.computeCost < earthMass_kg ∧
    10 ^ 8 * computroniumMass_kg gaiaRealtimeAbInitio.computeCost < solarMass_kg := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [dysonSwarmMass_kg, dysonSwarmArea_m2, collectorArealDensity_kg_per_m2,
      earthMass_kg]
    norm_num
  · simp only [computroniumMass_kg, ultimateLaptop_ops_per_kg, gaiaRealtimeAbInitio,
      SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      earthMass_kg]
    norm_num
  · simp only [computroniumMass_kg, ultimateLaptop_ops_per_kg, gaiaRealtimeAbInitio,
      SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      solarMass_kg]
    norm_num

theorem gaia_material_budget :
    (∀ d : ℚ, 0 ≤ d → d ≤ 117 / 100 → dysonSwarmMass_at d < mercuryMass_kg) ∧
    computroniumMass_kg gaiaRealtimeAbInitio.computeCost < earthMass_kg ∧
    10 ^ 8 * computroniumMass_kg gaiaRealtimeAbInitio.computeCost < solarMass_kg :=
  ⟨dyson_swarm_mercury_flip_point.1, material_program_is_planetary.2.1,
   material_program_is_planetary.2.2⟩

def speedOfLight_m_per_s : ℚ := 2998 * 10 ^ 5
def oneAU_m : ℚ := 1496 * 10 ^ 8
def sunRemainingLifetime_s : ℚ := 16 * 10 ^ 16

def lightCrossingTime_s (R : ℚ) : ℚ := R / speedOfLight_m_per_s
def maxGlobalUpdateRate_per_s (R : ℚ) : ℚ := speedOfLight_m_per_s / R
def lifetimeOps (rate : ℚ) : ℚ := rate * sunRemainingLifetime_s

def massEnergyToRadiatedTime_s : PhysicalBracket :=
  ⟨46 * 10 ^ 19, 47 * 10 ^ 19,
    "M☉c²/L☉ from IAU 2015 M☉ and L☉, c exact (SI)", by norm_num⟩

def reversibilityTempFactor_CMB_per_s : PhysicalBracket :=
  ⟨10 ^ 11, 2 * 10 ^ 11,
    "2 k_B T_CMB ln2 / (π ℏ); Margolus & Levitin 1998, Landauer 1961, Fixsen 2009 T_CMB",
    by norm_num⟩

theorem lloyd_over_coldSink_decomposition :
    massEnergyToRadiatedTime_s.lo * reversibilityTempFactor_CMB_per_s.lo
        * sunLandauerRate_coldSink_ops_per_s ≤ sunLloydRestEnergyCeiling_ops_per_s ∧
    sunLloydRestEnergyCeiling_ops_per_s ≤
      massEnergyToRadiatedTime_s.hi * reversibilityTempFactor_CMB_per_s.hi
        * sunLandauerRate_coldSink_ops_per_s := by
  constructor <;>
  · simp only [massEnergyToRadiatedTime_s, reversibilityTempFactor_CMB_per_s,
      sunLandauerRate_coldSink_ops_per_s, sunLloydRestEnergyCeiling_ops_per_s]
    norm_num

theorem reversibility_is_the_smaller_factor :
    reversibilityTempFactor_CMB_per_s.hi < 10 ^ 12 ∧
    10 ^ 20 < massEnergyToRadiatedTime_s.hi := by
  constructor <;>
  · simp only [reversibilityTempFactor_CMB_per_s, massEnergyToRadiatedTime_s]
    norm_num

theorem sun_light_crossing_bracket :
    2 ≤ lightCrossingTime_s solarRadius_m ∧ lightCrossingTime_s solarRadius_m ≤ 3 := by
  constructor <;>
  · simp only [lightCrossingTime_s, solarRadius_m, speedOfLight_m_per_s]
    norm_num

theorem dyson_swarm_latency_exceeds_900s :
    900 < lightCrossingTime_s (2 * oneAU_m) := by
  simp only [lightCrossingTime_s, oneAU_m, speedOfLight_m_per_s]
  norm_num

theorem swarm_no_subsecond_global_thought :
    maxGlobalUpdateRate_per_s oneAU_m < 1 := by
  simp only [maxGlobalUpdateRate_per_s, oneAU_m, speedOfLight_m_per_s]
  norm_num

theorem radiated_lifetime_below_one_second_of_gaia :
    lifetimeOps sunLandauerRate_coldSink_ops_per_s < gaiaRealtimeAbInitio.computeCost := by
  simp only [lifetimeOps, sunLandauerRate_coldSink_ops_per_s, sunRemainingLifetime_s,
    gaiaRealtimeAbInitio, SimRegime.computeCost, wholeEarth_atoms, opsPerAtomStep_abInitio,
    stepsPerSec_realtime]
  norm_num

theorem the_other_three_budgets :
    (massEnergyToRadiatedTime_s.lo * reversibilityTempFactor_CMB_per_s.lo
        * sunLandauerRate_coldSink_ops_per_s ≤ sunLloydRestEnergyCeiling_ops_per_s) ∧
    maxGlobalUpdateRate_per_s oneAU_m < 1 ∧
    lifetimeOps sunLandauerRate_coldSink_ops_per_s < gaiaRealtimeAbInitio.computeCost :=
  ⟨lloyd_over_coldSink_decomposition.1, swarm_no_subsecond_global_thought,
   radiated_lifetime_below_one_second_of_gaia⟩

theorem light_insufficient_all_models :
    sunLandauerRate_coldSink_ops_per_s < classicalMD.cost livingBiosphere_atoms ∧
    sunLandauerRate_coldSink_ops_per_s < abInitioDFT.cost livingBiosphere_atoms ∧
    sunLandauerRate_ops_per_s < classicalMD.cost livingBiosphere_atoms ∧
    sunLandauerRate_ops_per_s < abInitioDFT.cost livingBiosphere_atoms := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [classicalMD, abInitioDFT, SimCostModel.cost, livingBiosphere_atoms,
      opsPerAtomStep_classical, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      sunLandauerRate_coldSink_ops_per_s, sunLandauerRate_ops_per_s]
    norm_num

theorem mass_sufficient_all_models :
    classicalMD.cost wholeEarth_atoms < sunLloydRestEnergyCeiling_ops_per_s ∧
    abInitioDFT.cost wholeEarth_atoms < sunLloydRestEnergyCeiling_ops_per_s := by
  constructor <;>
  · simp only [classicalMD, abInitioDFT, SimCostModel.cost, wholeEarth_atoms,
      opsPerAtomStep_classical, opsPerAtomStep_abInitio, stepsPerSec_realtime,
      sunLloydRestEnergyCeiling_ops_per_s]
    norm_num

theorem quantum_exact_cost_open :
    ∃ m : SimCostModel, m.name ≠ classicalMD.name ∧ m.name ≠ abInitioDFT.name := by
  sorry

theorem a1_selfmodel_regress_unpriced_open :
    ∃ compression : ℚ, 1 < compression := by
  sorry

theorem gaia_awareness_budget :
    sunLandauerRate_coldSink_ops_per_s < biosphereRealtimeClassical.computeCost ∧
    gaiaRealtimeAbInitio.computeCost < sunLloydRestEnergyCeiling_ops_per_s ∧
    wholeEarth_atoms ≤ maxAtomsRealtimeClassical sunLloydRestEnergyCeiling_ops_per_s :=
  ⟨sun_radiated_below_biosphere_realtime,
   sun_restEnergy_suffices_wholeEarth_abInitio,
   lloyd_budget_engulfs_gaia⟩

example : classicalMD.cost livingBiosphere_atoms = 10 ^ 60 := by
  simp only [classicalMD, SimCostModel.cost, livingBiosphere_atoms,
    opsPerAtomStep_classical, stepsPerSec_realtime]
  norm_num
example : gaia_atom_ladder.1 = gaia_atom_ladder.1 := rfl

end InformationThermodynamics
end PhysProof
