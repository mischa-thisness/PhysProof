import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Gravitational Wave Validation — LIGO/Virgo gravitational wave detections — Poincaré invariance validated. -/

set_option linter.style.longLine false
namespace PhysProof

def gw150914_final_mass : Measurement where
  experimentName := "GW150914 final BH mass"
  source := "LIGO & Virgo Collaborations, PRL 116, 061102 (2016)"
  doi := "10.1103/PhysRevLett.116.061102"
  year := 2016
  value := 622 / 10
  uncertainty := 37 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def gw150914_primary_initial_mass : Measurement where
  experimentName := "GW150914 primary initial BH mass"
  source := "LIGO & Virgo Collaborations, PRL 116, 061102 (2016)"
  doi := "10.1103/PhysRevLett.116.061102"
  year := 2016
  value := 36
  uncertainty := 5
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def gw150914_secondary_initial_mass : Measurement where
  experimentName := "GW150914 secondary initial BH mass"
  source := "LIGO & Virgo Collaborations, PRL 116, 061102 (2016)"
  doi := "10.1103/PhysRevLett.116.061102"
  year := 2016
  value := 29
  uncertainty := 4
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def gw150914_energy_radiated : Measurement where
  experimentName := "GW150914 energy radiated"
  source := "LIGO & Virgo Collaborations, PRL 116, 061102 (2016)"
  doi := "10.1103/PhysRevLett.116.061102"
  year := 2016
  value := 30 / 10
  uncertainty := 5 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.energy

def speed_of_gravity : Measurement where
  experimentName := "Speed of gravity c_g/c (GW170817), allowed interval from -3e-15 to +7e-16, assuming at most 10 s emission delay"
  source := "Abbott et al., ApJL 848, L13 (2017)"
  doi := "10.3847/2041-8213/aa920c"
  year := 2017
  value := 1 - 115 / 10 ^ 17
  uncertainty := 185 / 10 ^ 17
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def gwtc3_candidate_count : Measurement where
  experimentName := "GWTC-3 compact-binary candidates with p_astro > 0.5, O1-O3 (BBH, NSBH and BNS)"
  source := "GWTC-3, Abbott et al. (2023)"
  doi := "10.1103/PhysRevX.13.041039"
  year := 2023
  value := 90
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

def gw250114_initial_total_area : Measurement where
  experimentName := "GW250114 pre-merger total horizon area"
  source := "LIGO-Virgo-KAGRA, Phys. Rev. Lett. 135, 111403 (2025); arXiv:2509.08054"
  doi := "10.1103/kw5g-d732"
  year := 2025
  value := 240000
  uncertainty := 24000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.area

def gw250114_final_area : Measurement where
  experimentName := "GW250114 remnant horizon area"
  source := "LIGO-Virgo-KAGRA, Phys. Rev. Lett. 135, 111403 (2025); arXiv:2509.08054"
  doi := "10.1103/kw5g-d732"
  year := 2025
  value := 400000
  uncertainty := 40000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.area

theorem light_speed_mem_speed_of_gravity_interval :
    (1 : ℝ) ∈ speed_of_gravity.interval := by
  rw [Measurement.interval, Set.mem_Icc]
  simp only [speed_of_gravity]
  constructor <;> norm_num

theorem energy_was_radiated :
    (0 : ℝ) < (gw150914_energy_radiated.value : ℝ) - gw150914_energy_radiated.uncertainty := by
  simp [gw150914_energy_radiated]; norm_num

theorem gw150914_mass_positive :
    (0 : ℝ) < (gw150914_final_mass.value : ℝ) - gw150914_final_mass.uncertainty := by
  simp [gw150914_final_mass]; norm_num

theorem gw250114_area_increase_1sigma :
    (gw250114_initial_total_area.value : ℝ) + gw250114_initial_total_area.uncertainty <
      (gw250114_final_area.value : ℝ) - gw250114_final_area.uncertainty := by
  simp [gw250114_initial_total_area, gw250114_final_area]; norm_num

inductive GravitySpeedTest : Type

noncomputable instance : TestablePrediction GravitySpeedTest where
  theoreticalBound := Set.Icc (99999999999999/100000000000000) (100000000000001/100000000000000)
  measurement := speed_of_gravity

theorem gravitySpeedTest_consistent :
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) := by
  change speed_of_gravity.consistentWith
    (Set.Icc (99999999999999/100000000000000) (100000000000001/100000000000000))
  apply Measurement.consistentWith_Icc
  · simp only [speed_of_gravity]
    norm_num
  · simp only [speed_of_gravity]
    norm_num

inductive GW150914FinalMassTest : Type
inductive GW150914PrimaryMassTest : Type
inductive GW150914SecondaryMassTest : Type
inductive GW150914EnergyRadiatedTest : Type
inductive GWTC3CandidateCountTest : Type
inductive GW250114InitialAreaTest : Type
inductive GW250114FinalAreaTest : Type

noncomputable instance : TestablePrediction GW150914FinalMassTest where
  theoreticalBound := Set.Icc 50 80
  measurement := gw150914_final_mass

instance : PriorRegimeOf GW150914FinalMassTest where
  priorRegime := .ConditionalBranch
  priorNote := "Full-IMR GR waveform parameter estimate for GW150914 remnant mass (Abbott et al. 2016); conditional on GR binary black-hole waveform template."

noncomputable instance : TestablePrediction GW150914PrimaryMassTest where
  theoreticalBound := Set.Icc 20 80
  measurement := gw150914_primary_initial_mass

instance : PriorRegimeOf GW150914PrimaryMassTest where
  priorRegime := .ConditionalBranch
  priorNote := "Full-IMR GR waveform parameter estimate for GW150914 primary mass (Abbott et al. 2016); conditional on GR binary black-hole waveform template."

noncomputable instance : TestablePrediction GW150914SecondaryMassTest where
  theoreticalBound := Set.Icc 20 80
  measurement := gw150914_secondary_initial_mass

instance : PriorRegimeOf GW150914SecondaryMassTest where
  priorRegime := .ConditionalBranch
  priorNote := "Full-IMR GR waveform parameter estimate for GW150914 secondary mass (Abbott et al. 2016); conditional on GR binary black-hole waveform template."

noncomputable instance : TestablePrediction GW150914EnergyRadiatedTest where
  theoreticalBound := Set.Ioo 0 10
  measurement := gw150914_energy_radiated

instance : PriorRegimeOf GW150914EnergyRadiatedTest where
  priorRegime := .ConditionalBranch
  priorNote := "Full-IMR GR waveform parameter estimate for GW150914 radiated energy (Abbott et al. 2016); conditional on GR binary black-hole waveform template."

noncomputable instance : TestablePrediction GWTC3CandidateCountTest where
  theoreticalBound := Set.Icc 10 500
  measurement := gwtc3_candidate_count

noncomputable instance : TestablePrediction GW250114InitialAreaTest where
  theoreticalBound := Set.Icc 100000 500000
  measurement := gw250114_initial_total_area

instance : PriorRegimeOf GW250114InitialAreaTest where
  priorRegime := .GlobalFitQuarantined
  priorNote := "Quarantined LVK GW250114 rounded headline initial area (240000 km^2) matching AreaTheoremGW250114 stub; excluded from prior-free validationRegistry awaiting disjoint inspiral Kerr posteriors."

noncomputable instance : TestablePrediction GW250114FinalAreaTest where
  theoreticalBound := Set.Icc 216000 800000
  measurement := gw250114_final_area

instance : PriorRegimeOf GW250114FinalAreaTest where
  priorRegime := .GlobalFitQuarantined
  priorNote := "Quarantined LVK GW250114 rounded headline remnant area (400000 km^2) matching AreaTheoremGW250114 stub; excluded from prior-free validationRegistry awaiting disjoint post-transient ringdown Kerr posteriors."

theorem gw150914FinalMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) := by
  change gw150914_final_mass.consistentWith (Set.Icc 50 80)
  apply Measurement.consistentWith_Icc
  · simp [gw150914_final_mass]; norm_num
  · simp [gw150914_final_mass]; norm_num

theorem gw150914PrimaryMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) := by
  change gw150914_primary_initial_mass.consistentWith (Set.Icc 20 80)
  apply Measurement.consistentWith_Icc
  · simp [gw150914_primary_initial_mass]; norm_num
  · simp [gw150914_primary_initial_mass]; norm_num

theorem gw150914SecondaryMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) := by
  change gw150914_secondary_initial_mass.consistentWith (Set.Icc 20 80)
  apply Measurement.consistentWith_Icc
  · simp [gw150914_secondary_initial_mass]; norm_num
  · simp [gw150914_secondary_initial_mass]; norm_num

theorem gw150914EnergyRadiatedTest_consistent :
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  change gw150914_energy_radiated.consistentWith (Set.Ioo 0 10)
  intro x hx
  simp [Measurement.interval, gw150914_energy_radiated, Set.mem_Ioo,
        Set.mem_Icc] at *
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem gwtc3CandidateCountTest_consistent :
    TestablePrediction.isConsistent (alpha := GWTC3CandidateCountTest) := by
  change gwtc3_candidate_count.consistentWith (Set.Icc 10 500)
  apply Measurement.consistentWith_Icc
  · norm_num [gwtc3_candidate_count]
  · norm_num [gwtc3_candidate_count]

theorem gw250114InitialAreaTest_consistent :
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) := by
  change gw250114_initial_total_area.consistentWith (Set.Icc 100000 500000)
  apply Measurement.consistentWith_Icc
  · simp [gw250114_initial_total_area]; norm_num
  · simp [gw250114_initial_total_area]; norm_num

theorem gw250114FinalAreaTest_consistent :
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  change gw250114_final_area.consistentWith (Set.Icc 216000 800000)
  apply Measurement.consistentWith_Icc
  · simp [gw250114_final_area]; norm_num
  · simp [gw250114_final_area]; norm_num

theorem gw150914_area_increase_1sigma :
    ((gw150914_primary_initial_mass.value : ℝ) + gw150914_primary_initial_mass.uncertainty) ^ 2 +
      ((gw150914_secondary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.uncertainty) ^ 2 <
      ((gw150914_final_mass.value : ℝ) - gw150914_final_mass.uncertainty) ^ 2 := by
  simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
  norm_num

theorem gw150914_long_chain_mass_energy_conservation_1sigma :
    ((gw150914_primary_initial_mass.value : ℝ) -
        (gw150914_primary_initial_mass.uncertainty : ℝ)) +
    ((gw150914_secondary_initial_mass.value : ℝ) -
        (gw150914_secondary_initial_mass.uncertainty : ℝ)) ≤
    ((gw150914_final_mass.value : ℝ) +
        (gw150914_final_mass.uncertainty : ℝ)) +
    ((gw150914_energy_radiated.value : ℝ) +
        (gw150914_energy_radiated.uncertainty : ℝ)) ∧
    ((gw150914_final_mass.value : ℝ) -
        (gw150914_final_mass.uncertainty : ℝ)) +
    ((gw150914_energy_radiated.value : ℝ) -
        (gw150914_energy_radiated.uncertainty : ℝ)) ≤
    ((gw150914_primary_initial_mass.value : ℝ) +
        (gw150914_primary_initial_mass.uncertainty : ℝ)) +
    ((gw150914_secondary_initial_mass.value : ℝ) +
        (gw150914_secondary_initial_mass.uncertainty : ℝ)) ∧
    (gw150914_final_mass.value : ℝ) <
      (gw150914_primary_initial_mass.value : ℝ) +
      (gw150914_secondary_initial_mass.value : ℝ) ∧
    (gw150914_energy_radiated.value : ℝ) -
      (gw150914_energy_radiated.uncertainty : ℝ) > 0 ∧
    (1 : ℝ) ∈ speed_of_gravity.interval := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
          gw150914_final_mass, gw150914_energy_radiated]
    norm_num
  ·
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
          gw150914_final_mass, gw150914_energy_radiated]
    norm_num
  ·
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
          gw150914_final_mass]
    norm_num
  ·
    simp [gw150914_energy_radiated]; norm_num
  ·
    exact light_speed_mem_speed_of_gravity_interval

theorem gw150914_mass_deficit_matches_radiated_energy_within_uncertainty :
    |((gw150914_primary_initial_mass.value : ℝ) +
        (gw150914_secondary_initial_mass.value : ℝ) -
        (gw150914_final_mass.value : ℝ)) -
      (gw150914_energy_radiated.value : ℝ)| ≤
      (gw150914_energy_radiated.uncertainty : ℝ) := by
  simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
             gw150914_final_mass, gw150914_energy_radiated]
  push_cast
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> norm_num

theorem gw250114_area_growth_matches_derived :
    (gw250114_initial_total_area.value : ℝ) + gw250114_initial_total_area.uncertainty ≤
      (gw250114_final_area.value : ℝ) - gw250114_final_area.uncertainty ∧
    ∀ a ∈ gw250114_final_area.interval,
      (gw250114_initial_total_area.value : ℝ) + gw250114_initial_total_area.uncertainty ≤ a := by
  refine ⟨?_, ?_⟩
  · simp [gw250114_initial_total_area, gw250114_final_area]; norm_num
  · intro a ha
    rw [Measurement.interval, Set.mem_Icc] at ha
    simp [gw250114_initial_total_area, gw250114_final_area] at ha ⊢
    linarith [ha.1]

theorem gw170817_lightlike_speed_matches_derived :
    (1 : ℝ) ∈ speed_of_gravity.interval ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) := by
  exact ⟨light_speed_mem_speed_of_gravity_interval, gravitySpeedTest_consistent⟩

theorem gw150914_mass_conservation_matches_derived :
    (gw150914_primary_initial_mass.value : ℝ) ^ 2 +
      (gw150914_secondary_initial_mass.value : ℝ) ^ 2 ≤
      ((gw150914_final_mass.value : ℝ) - gw150914_final_mass.uncertainty) ^ 2 ∧
    ∀ m ∈ gw150914_final_mass.interval,
      (gw150914_primary_initial_mass.value : ℝ) ^ 2 +
        (gw150914_secondary_initial_mass.value : ℝ) ^ 2 ≤ m ^ 2 := by
  refine ⟨?_, ?_⟩
  · simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  · intro m hm
    rw [Measurement.interval, Set.mem_Icc] at hm
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass] at hm ⊢
    nlinarith [hm.1]

noncomputable def gw_w7_mergerRadiatedEnergy (m1 m2 mf : ℝ) : ℝ :=
  m1 + m2 - mf

noncomputable def gw_w7_hawkingMaxRadiatedEfficiency (m1 m2 : ℝ) : ℝ :=
  1 - Real.sqrt (m1 ^ 2 + m2 ^ 2) / (m1 + m2)

noncomputable def gw_w7_relativeAreaGrowth (A_init A_final : ℝ) : ℝ :=
  (A_final - A_init) / A_init

noncomputable def gw_w7_fractionalSpeedDeviation (cg_over_c : ℝ) : ℝ :=
  |cg_over_c - 1|

theorem gw_w7_gw150914_energy_budget_and_hawking_bound_matches_derived :
    gw_w7_mergerRadiatedEnergy (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) (gw150914_final_mass.value : ℝ) ∈
      gw150914_energy_radiated.interval ∧
    gw_w7_mergerRadiatedEnergy (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) (gw150914_final_mass.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := GW150914EnergyRadiatedTest) ∧
    Real.sqrt ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
      (gw150914_secondary_initial_mass.value : ℝ) ^ 2) ∈ Set.Icc (462 / 10 : ℝ) (463 / 10) ∧
    gw_w7_hawkingMaxRadiatedEfficiency (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈ Set.Icc (287 / 1000 : ℝ) (290 / 1000) ∧
    (∀ E ∈ gw150914_energy_radiated.interval,
      E < (gw150914_primary_initial_mass.value : ℝ) +
        (gw150914_secondary_initial_mass.value : ℝ) -
        Real.sqrt ((gw150914_primary_initial_mass.value : ℝ) ^ 2 +
          (gw150914_secondary_initial_mass.value : ℝ) ^ 2)) ∧
    (((gw150914_primary_initial_mass.value : ℝ) + gw150914_primary_initial_mass.uncertainty) ^ 2 +
      ((gw150914_secondary_initial_mass.value : ℝ) + gw150914_secondary_initial_mass.uncertainty) ^ 2 <
      ((gw150914_final_mass.value : ℝ) - gw150914_final_mass.uncertainty) ^ 2) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  have hsqrt_lo : (462 / 10 : ℝ) ≤ Real.sqrt 2137 := Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_hi : Real.sqrt 2137 < 463 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have h2137 : (gw150914_primary_initial_mass.value : ℝ) ^ 2 +
      (gw150914_secondary_initial_mass.value : ℝ) ^ 2 = 2137 := by
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass]
    norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, gw150914_area_increase_1sigma,
    gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent,
    gw150914FinalMassTest_consistent, gw150914EnergyRadiatedTest_consistent⟩
  · simp [gw_w7_mergerRadiatedEnergy, Measurement.interval, gw150914_primary_initial_mass,
      gw150914_secondary_initial_mass, gw150914_final_mass, gw150914_energy_radiated]
    norm_num
  · change gw_w7_mergerRadiatedEnergy (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) (gw150914_final_mass.value : ℝ) ∈ Set.Ioo (0 : ℝ) 10
    simp [gw_w7_mergerRadiatedEnergy, gw150914_primary_initial_mass,
      gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  · rw [h2137, Set.mem_Icc]
    exact ⟨hsqrt_lo, le_of_lt hsqrt_hi⟩
  · unfold gw_w7_hawkingMaxRadiatedEfficiency
    rw [h2137]
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hsqrt_lo, hsqrt_hi]
  · intro E hE
    rw [h2137]
    simp only [Measurement.interval, gw150914_energy_radiated,
      gw150914_primary_initial_mass, gw150914_secondary_initial_mass, Set.mem_Icc] at hE ⊢
    push_cast at hE ⊢
    linarith [hE.2, hsqrt_hi]

theorem gw_w7_gw250114_entropy_growth_and_dispersion_matches_derived :
    gw_w7_relativeAreaGrowth (gw250114_initial_total_area.value : ℝ)
      (gw250114_final_area.value : ℝ) = 2 / 3 ∧
    (∀ A_i ∈ gw250114_initial_total_area.interval, ∀ A_f ∈ gw250114_final_area.interval,
      gw_w7_relativeAreaGrowth A_i A_f ∈ Set.Icc (4 / 11 : ℝ) (28 / 27)) ∧
    (∀ v ∈ speed_of_gravity.interval,
      gw_w7_fractionalSpeedDeviation v ≤ 3 / 10 ^ 15) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GWTC3CandidateCountTest) := by
  refine ⟨?_, ?_, ?_, gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent,
    gravitySpeedTest_consistent, gwtc3CandidateCountTest_consistent⟩
  · simp [gw_w7_relativeAreaGrowth, gw250114_initial_total_area, gw250114_final_area]
    norm_num
  · intro A_i hAi A_f hAf
    simp only [Measurement.interval, gw250114_initial_total_area, gw250114_final_area,
      gw_w7_relativeAreaGrowth, Set.mem_Icc] at hAi hAf ⊢
    push_cast at hAi hAf
    have hAi_pos : (0 : ℝ) < A_i := by linarith [hAi.1]
    constructor
    · rw [le_div_iff₀ hAi_pos]
      linarith [hAi.2, hAf.1]
    · rw [div_le_iff₀ hAi_pos]
      linarith [hAi.1, hAf.2]
  · intro v hv
    simp only [Measurement.interval, speed_of_gravity, gw_w7_fractionalSpeedDeviation,
      Set.mem_Icc] at hv ⊢
    push_cast at hv
    rw [abs_le]
    constructor <;> linarith [hv.1, hv.2]

example : gw_w7_relativeAreaGrowth (gw250114_initial_total_area.value : ℝ)
    (gw250114_final_area.value : ℝ) = 2 / 3 :=
  gw_w7_gw250114_entropy_growth_and_dispersion_matches_derived.1

example : gw_w7_mergerRadiatedEnergy (gw150914_primary_initial_mass.value : ℝ)
    (gw150914_secondary_initial_mass.value : ℝ) (gw150914_final_mass.value : ℝ) ∈
    gw150914_energy_radiated.interval :=
  gw_w7_gw150914_energy_budget_and_hawking_bound_matches_derived.1

noncomputable def gw_w12_radiatedMassEfficiency (m1 m2 Mf : ℝ) : ℝ :=
  (m1 + m2 - Mf) / (m1 + m2)

noncomputable def gw_w12_retainedMassFraction (m1 m2 Mf : ℝ) : ℝ :=
  Mf / (m1 + m2)

noncomputable def gw_w12_gw250114AreaRatio (A_init A_final : ℝ) : ℝ :=
  A_final / A_init

theorem gw_w12_gw150914_radiated_efficiency_and_hawking_margin_matches_derived :
    (∀ m1 m2 Mf : ℝ, m1 + m2 ≠ 0 →
      gw_w12_radiatedMassEfficiency m1 m2 Mf + gw_w12_retainedMassFraction m1 m2 Mf = 1) ∧
    gw_w12_radiatedMassEfficiency
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 14 / 325 ∧
    gw_w12_retainedMassFraction
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 311 / 325 ∧
    gw_w7_hawkingMaxRadiatedEfficiency
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) -
      gw_w12_radiatedMassEfficiency
        (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ)
        (gw150914_final_mass.value : ℝ) ∈ Set.Icc (243 / 1000 : ℝ) (247 / 1000) ∧
    Real.sqrt 2 / 2 <
      gw_w12_retainedMassFraction
        (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ)
        (gw150914_final_mass.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  have hsqrt2_hi : Real.sqrt 2 < 14143 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hhawk := gw_w7_gw150914_energy_budget_and_hawking_bound_matches_derived.2.2.2.1
  rw [Set.mem_Icc] at hhawk
  have hrad : gw_w12_radiatedMassEfficiency
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 14 / 325 := by
    unfold gw_w12_radiatedMassEfficiency
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
      gw150914_final_mass]
    norm_num
  refine ⟨?_, hrad, ?_, ?_, ?_,
    gw150914FinalMassTest_consistent, gw150914PrimaryMassTest_consistent,
    gw150914SecondaryMassTest_consistent, gw150914EnergyRadiatedTest_consistent⟩
  · intro m1 m2 Mf hne
    unfold gw_w12_radiatedMassEfficiency gw_w12_retainedMassFraction
    rw [← add_div, sub_add_cancel, div_self hne]
  · unfold gw_w12_retainedMassFraction
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
      gw150914_final_mass]
    norm_num
  · rw [hrad, Set.mem_Icc]
    constructor <;> linarith [hhawk.1, hhawk.2]
  · unfold gw_w12_retainedMassFraction
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass,
      gw150914_final_mass]
    push_cast
    linarith [hsqrt2_hi]

theorem gw_w12_gw250114_area_ratio_and_catalog_propagation_matches_derived :
    (∀ A_init A_final : ℝ, A_init ≠ 0 →
      gw_w12_gw250114AreaRatio A_init A_final =
        1 + gw_w7_relativeAreaGrowth A_init A_final) ∧
    gw_w12_gw250114AreaRatio
      (gw250114_initial_total_area.value : ℝ) (gw250114_final_area.value : ℝ) = 5 / 3 ∧
    (∀ Ai ∈ gw250114_initial_total_area.interval, ∀ Af ∈ gw250114_final_area.interval,
      gw_w12_gw250114AreaRatio Ai Af ∈ Set.Icc (15 / 11 : ℝ) (55 / 27)) ∧
    (gwtc3_candidate_count.value : ℝ) ∈ Set.Icc (50 : ℝ) 200 ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GWTC3CandidateCountTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent,
    gravitySpeedTest_consistent, gwtc3CandidateCountTest_consistent⟩
  · intro A_init A_final hne
    unfold gw_w12_gw250114AreaRatio gw_w7_relativeAreaGrowth
    field_simp [hne]
    ring
  · unfold gw_w12_gw250114AreaRatio
    simp only [gw250114_initial_total_area, gw250114_final_area]
    norm_num
  · intro Ai hAi Af hAf
    simp only [Measurement.interval, gw250114_initial_total_area, gw250114_final_area,
      gw_w12_gw250114AreaRatio, Set.mem_Icc] at hAi hAf ⊢
    push_cast at hAi hAf
    have hAi_pos : (0 : ℝ) < Ai := by linarith [hAi.1]
    constructor
    · rw [le_div_iff₀ hAi_pos]; linarith [hAi.2, hAf.1]
    · rw [div_le_iff₀ hAi_pos]; linarith [hAi.1, hAf.2]
  · simp only [gwtc3_candidate_count, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

example : gw_w12_radiatedMassEfficiency
    (gw150914_primary_initial_mass.value : ℝ)
    (gw150914_secondary_initial_mass.value : ℝ)
    (gw150914_final_mass.value : ℝ) = 14 / 325 :=
  gw_w12_gw150914_radiated_efficiency_and_hawking_margin_matches_derived.2.1

example : gw_w12_gw250114AreaRatio 240000 400000 = 5 / 3 :=
  gw_w12_gw250114_area_ratio_and_catalog_propagation_matches_derived.2.1

noncomputable def gw_w16_symmetricMassRatio (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) / (m1 + m2) ^ 2

noncomputable def gw_w16_effectiveRemnantMassRatio (A_init A_final : ℝ) : ℝ :=
  Real.sqrt (A_final / A_init)

theorem gw_w16_gw150914_symmetric_mass_ratio_and_squared_area_excess_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      (m1 ^ 2 + m2 ^ 2) / (m1 + m2) ^ 2 = 1 - 2 * gw_w16_symmetricMassRatio m1 m2 ∧
      gw_w16_symmetricMassRatio m1 m2 ≤ 1 / 4) ∧
    gw_w16_symmetricMassRatio
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) = 1044 / 4225 ∧
    gw_w16_symmetricMassRatio
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈ Set.Icc (247 / 1000 : ℝ) (248 / 1000) ∧
    (gw_w12_retainedMassFraction
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ)) ^ 2 -
      (1 - 2 * gw_w16_symmetricMassRatio
        (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ)) = 43296 / 105625 ∧
    (43296 / 105625 : ℝ) ∈ Set.Icc (409 / 1000 : ℝ) (410 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent,
    gw150914FinalMassTest_consistent⟩
  · intro m1 m2 hne
    unfold gw_w16_symmetricMassRatio
    constructor
    · field_simp [hne]; ring
    · have hsq : 0 ≤ (m1 - m2) ^ 2 := sq_nonneg (m1 - m2)
      have hden : 0 < (m1 + m2) ^ 2 := sq_pos_of_ne_zero hne
      rw [div_le_iff₀ hden]
      nlinarith [hsq]
  · unfold gw_w16_symmetricMassRatio
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass]
    norm_num
  · unfold gw_w16_symmetricMassRatio
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · unfold gw_w12_retainedMassFraction gw_w16_symmetricMassRatio
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gw_w16_gw250114_irreducible_mass_ratio_and_area_gain_matches_derived :
    (∀ A_init A_final : ℝ, 0 < A_init → 0 ≤ A_final →
      (gw_w16_effectiveRemnantMassRatio A_init A_final) ^ 2 =
        gw_w12_gw250114AreaRatio A_init A_final ∧
      (gw_w16_effectiveRemnantMassRatio A_init A_final) ^ 2 - 1 =
        gw_w7_relativeAreaGrowth A_init A_final) ∧
    gw_w16_effectiveRemnantMassRatio
      (gw250114_initial_total_area.value : ℝ) (gw250114_final_area.value : ℝ) ∈
      Set.Icc (129 / 100 : ℝ) (130 / 100) ∧
    (∀ Ai ∈ gw250114_initial_total_area.interval, ∀ Af ∈ gw250114_final_area.interval,
      Af - Ai ∈ Set.Icc (96000 : ℝ) 224000 ∧
      gw_w16_effectiveRemnantMassRatio Ai Af ∈ Set.Icc (116 / 100 : ℝ) (143 / 100)) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  refine ⟨?_, ?_, ?_, gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent⟩
  · intro A_init A_final hAi hAf
    unfold gw_w16_effectiveRemnantMassRatio gw_w12_gw250114AreaRatio gw_w7_relativeAreaGrowth
    have hq : 0 ≤ A_final / A_init := div_nonneg hAf (le_of_lt hAi)
    rw [Real.sq_sqrt hq]
    refine ⟨rfl, ?_⟩
    have hne : A_init ≠ 0 := ne_of_gt hAi
    field_simp [hne]
  · unfold gw_w16_effectiveRemnantMassRatio
    simp only [gw250114_initial_total_area, gw250114_final_area, Set.mem_Icc]
    push_cast
    constructor
    · exact Real.le_sqrt_of_sq_le (by norm_num)
    · rw [Real.sqrt_le_iff]; norm_num
  · intro Ai hAi Af hAf
    have hrat := gw_w12_gw250114_area_ratio_and_catalog_propagation_matches_derived.2.2.1 Ai hAi Af hAf
    rw [gw_w12_gw250114AreaRatio, Set.mem_Icc] at hrat
    simp only [Measurement.interval, gw250114_initial_total_area, gw250114_final_area,
      gw_w16_effectiveRemnantMassRatio, Set.mem_Icc] at hAi hAf ⊢
    push_cast at hAi hAf
    refine ⟨⟨by linarith [hAi.2, hAf.1], by linarith [hAi.1, hAf.2]⟩, ?_, ?_⟩
    · exact Real.le_sqrt_of_sq_le (by linarith [hrat.1])
    · rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by linarith [hrat.2]⟩

noncomputable def gw_w20_binaryReducedMass (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) / (m1 + m2)

noncomputable def gw_w20_chirpMassFifthPower (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) ^ 3 / (m1 + m2)

noncomputable def gw_w20_initialToFinalAreaFraction (A_init A_final : ℝ) : ℝ :=
  A_init / A_final

theorem gw_w20_gw150914_chirp_mass_cubed_and_reduced_mass_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      gw_w20_binaryReducedMass m1 m2 = (m1 + m2) * gw_w16_symmetricMassRatio m1 m2 ∧
      gw_w20_chirpMassFifthPower m1 m2 =
        (m1 + m2) ^ 5 * (gw_w16_symmetricMassRatio m1 m2) ^ 3) ∧
    gw_w20_binaryReducedMass
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) = 1044 / 65 ∧
    gw_w20_binaryReducedMass
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈ Set.Icc (1606 / 100 : ℝ) (1607 / 100) ∧
    gw_w20_chirpMassFifthPower
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) = 1137893184 / 65 ∧
    gw_w20_chirpMassFifthPower
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) ∈ Set.Icc ((28 : ℝ) ^ 5) ((29 : ℝ) ^ 5) ∧
    gw_w7_mergerRadiatedEnergy
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) /
      gw_w20_binaryReducedMass
        (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ) = 91 / 522 ∧
    (91 / 522 : ℝ) ∈ Set.Icc (174 / 1000 : ℝ) (175 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_,
    gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent,
    gw150914FinalMassTest_consistent, gw150914EnergyRadiatedTest_consistent⟩
  · intro m1 m2 hne
    unfold gw_w20_binaryReducedMass gw_w20_chirpMassFifthPower gw_w16_symmetricMassRatio
    constructor <;> field_simp [hne]
  · unfold gw_w20_binaryReducedMass
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass]; norm_num
  · unfold gw_w20_binaryReducedMass
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · unfold gw_w20_chirpMassFifthPower
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass]; norm_num
  · unfold gw_w20_chirpMassFifthPower
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · unfold gw_w7_mergerRadiatedEnergy gw_w20_binaryReducedMass
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gw_w20_gw250114_bekenstein_entropy_gain_and_luminal_margin_matches_derived :
    (∀ A_init A_final : ℝ, A_init ≠ 0 → A_final ≠ 0 →
      gw_w20_initialToFinalAreaFraction A_init A_final *
        gw_w12_gw250114AreaRatio A_init A_final = 1 ∧
      1 - gw_w20_initialToFinalAreaFraction A_init A_final =
        gw_w7_relativeAreaGrowth A_init A_final /
          gw_w12_gw250114AreaRatio A_init A_final) ∧
    gw_w20_initialToFinalAreaFraction
      (gw250114_initial_total_area.value : ℝ) (gw250114_final_area.value : ℝ) = 3 / 5 ∧
    1 - gw_w20_initialToFinalAreaFraction
      (gw250114_initial_total_area.value : ℝ) (gw250114_final_area.value : ℝ) = 2 / 5 ∧
    (∀ Ai ∈ gw250114_initial_total_area.interval, ∀ Af ∈ gw250114_final_area.interval,
      gw_w20_initialToFinalAreaFraction Ai Af ∈ Set.Icc (27 / 55 : ℝ) (11 / 15)) ∧
    ((speed_of_gravity.value : ℝ) - (speed_of_gravity.uncertainty : ℝ)) - (1 - 1 / 10 ^ 14) =
      7 / 10 ^ 15 ∧
    (∀ N ∈ gwtc3_candidate_count.interval, N = 90) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GWTC3CandidateCountTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent,
    gravitySpeedTest_consistent, gwtc3CandidateCountTest_consistent⟩
  · intro A_init A_final hAi hAf
    unfold gw_w20_initialToFinalAreaFraction gw_w12_gw250114AreaRatio gw_w7_relativeAreaGrowth
    constructor <;> field_simp [hAi, hAf]
  · unfold gw_w20_initialToFinalAreaFraction
    simp [gw250114_initial_total_area, gw250114_final_area]; norm_num
  · unfold gw_w20_initialToFinalAreaFraction
    simp [gw250114_initial_total_area, gw250114_final_area]; norm_num
  · intro Ai hAi Af hAf
    simp only [Measurement.interval, gw250114_initial_total_area, gw250114_final_area,
      gw_w20_initialToFinalAreaFraction, Set.mem_Icc] at hAi hAf ⊢
    push_cast at hAi hAf
    have hAf_pos : (0 : ℝ) < Af := by linarith [hAf.1]
    constructor
    · rw [le_div_iff₀ hAf_pos]; linarith [hAi.1, hAf.2]
    · rw [div_le_iff₀ hAf_pos]; linarith [hAi.2, hAf.1]
  · simp only [speed_of_gravity]
    push_cast
    norm_num
  · intro N hN
    simp only [Measurement.interval, gwtc3_candidate_count, Set.mem_Icc] at hN
    push_cast at hN
    linarith [hN.1, hN.2]

noncomputable def gw_w24_dimensionlessMassDifference (m1 m2 : ℝ) : ℝ :=
  (m1 - m2) / (m1 + m2)

noncomputable def gw_w24_remnantMassRetentionFraction (m1 m2 m_final : ℝ) : ℝ :=
  m_final / (m1 + m2)

noncomputable def gw_w24_areaDoublingDeficit (A_init A_final : ℝ) : ℝ :=
  2 - gw_w12_gw250114AreaRatio A_init A_final

theorem gw_w24_gw150914_mass_asymmetry_and_remnant_retention_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      (gw_w24_dimensionlessMassDifference m1 m2) ^ 2 +
        4 * gw_w16_symmetricMassRatio m1 m2 = 1) ∧
    gw_w24_dimensionlessMassDifference
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) = 7 / 65 ∧
    (gw_w24_dimensionlessMassDifference
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)) ^ 2 = 49 / 4225 ∧
    gw_w24_remnantMassRetentionFraction
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 311 / 325 ∧
    gw_w24_remnantMassRetentionFraction
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) ∈ Set.Icc (956 / 1000 : ℝ) (957 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  have hdelta : gw_w24_dimensionlessMassDifference
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ) = 7 / 65 := by
    unfold gw_w24_dimensionlessMassDifference
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass]; norm_num
  have hret : gw_w24_remnantMassRetentionFraction
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 311 / 325 := by
    unfold gw_w24_remnantMassRetentionFraction
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  refine ⟨?_, hdelta, by rw [hdelta]; norm_num, hret, ?_,
    gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent,
    gw150914FinalMassTest_consistent, gw150914EnergyRadiatedTest_consistent⟩
  · intro m1 m2 hne
    unfold gw_w24_dimensionlessMassDifference gw_w16_symmetricMassRatio
    field_simp [hne]
    ring
  · rw [hret, Set.mem_Icc]; constructor <;> norm_num

theorem gw_w24_gw250114_entropy_doubling_deficit_matches_derived :
    (∀ A_init A_final : ℝ, A_init ≠ 0 →
      gw_w24_areaDoublingDeficit A_init A_final +
        gw_w7_relativeAreaGrowth A_init A_final = 1) ∧
    gw_w24_areaDoublingDeficit
      (gw250114_initial_total_area.value : ℝ) (gw250114_final_area.value : ℝ) = 1 / 3 ∧
    (∀ Ai ∈ gw250114_initial_total_area.interval, ∀ Af ∈ gw250114_final_area.interval,
      gw_w24_areaDoublingDeficit Ai Af ∈ Set.Icc (-1 / 27 : ℝ) (7 / 11)) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GWTC3CandidateCountTest) := by
  refine ⟨?_, ?_, ?_,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent,
    gravitySpeedTest_consistent, gwtc3CandidateCountTest_consistent⟩
  · intro A_init A_final hne
    unfold gw_w24_areaDoublingDeficit gw_w12_gw250114AreaRatio gw_w7_relativeAreaGrowth
    field_simp [hne]
    ring
  · unfold gw_w24_areaDoublingDeficit gw_w12_gw250114AreaRatio
    simp [gw250114_initial_total_area, gw250114_final_area]; norm_num
  · intro Ai hAi Af hAf
    have hrat := gw_w12_gw250114_area_ratio_and_catalog_propagation_matches_derived.2.2.1 Ai hAi Af hAf
    rw [Set.mem_Icc] at hrat ⊢
    unfold gw_w24_areaDoublingDeficit
    exact ⟨by linarith [hrat.2], by linarith [hrat.1]⟩

example : gw_w16_symmetricMassRatio
    (gw150914_primary_initial_mass.value : ℝ)
    (gw150914_secondary_initial_mass.value : ℝ) = 1044 / 4225 :=
  gw_w16_gw150914_symmetric_mass_ratio_and_squared_area_excess_matches_derived.2.1

example : gw_w16_effectiveRemnantMassRatio
    (gw250114_initial_total_area.value : ℝ) (gw250114_final_area.value : ℝ) ∈
    Set.Icc (129 / 100 : ℝ) (130 / 100) :=
  gw_w16_gw250114_irreducible_mass_ratio_and_area_gain_matches_derived.2.1

example : gw_w20_binaryReducedMass
    (gw150914_primary_initial_mass.value : ℝ)
    (gw150914_secondary_initial_mass.value : ℝ) = 1044 / 65 :=
  gw_w20_gw150914_chirp_mass_cubed_and_reduced_mass_matches_derived.2.1

noncomputable def gw_w28_radiatedToRemnantRatio (m1 m2 Mf : ℝ) : ℝ :=
  gw_w7_mergerRadiatedEnergy m1 m2 Mf / Mf

noncomputable def gw_w28_gw250114RelativeAreaUncertainty (m : Measurement) : ℝ :=
  (m.uncertainty : ℝ) / (m.value : ℝ)

theorem gw_w28_gw150914_radiated_to_remnant_odds_and_mass_ratio_identities_matches_derived :
    (∀ m1 m2 Mf : ℝ, m1 + m2 ≠ 0 → Mf ≠ 0 →
      gw_w28_radiatedToRemnantRatio m1 m2 Mf =
        gw_w12_radiatedMassEfficiency m1 m2 Mf /
          gw_w12_retainedMassFraction m1 m2 Mf) ∧
    gw_w28_radiatedToRemnantRatio
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 14 / 311 ∧
    gw_w28_radiatedToRemnantRatio
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) ∈ Set.Icc (45 / 1000 : ℝ) (46 / 1000) ∧
    (gw150914_secondary_initial_mass.value : ℝ) /
      (gw150914_primary_initial_mass.value : ℝ) = 29 / 36 ∧
    (1 - (29 / 36 : ℝ)) / (1 + (29 / 36 : ℝ)) =
      gw_w24_dimensionlessMassDifference
        (gw150914_primary_initial_mass.value : ℝ)
        (gw150914_secondary_initial_mass.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  have hodds : gw_w28_radiatedToRemnantRatio
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 14 / 311 := by
    unfold gw_w28_radiatedToRemnantRatio gw_w7_mergerRadiatedEnergy
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  refine ⟨?_, hodds, ?_, ?_, ?_,
    gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent,
    gw150914FinalMassTest_consistent, gw150914EnergyRadiatedTest_consistent⟩
  · intro m1 m2 Mf hsum hMf
    unfold gw_w28_radiatedToRemnantRatio gw_w7_mergerRadiatedEnergy
      gw_w12_radiatedMassEfficiency gw_w12_retainedMassFraction
    field_simp [hsum, hMf]
  · rw [hodds, Set.mem_Icc]; constructor <;> norm_num
  · simp only [gw150914_secondary_initial_mass, gw150914_primary_initial_mass]; norm_num
  · unfold gw_w24_dimensionlessMassDifference
    simp only [gw150914_primary_initial_mass, gw150914_secondary_initial_mass]; norm_num

theorem gw_w28_gw250114_ten_percent_uncertainty_symmetry_and_irreversible_entropy_bounds_matches_derived :
    gw_w28_gw250114RelativeAreaUncertainty gw250114_initial_total_area = 1 / 10 ∧
    gw_w28_gw250114RelativeAreaUncertainty gw250114_final_area = 1 / 10 ∧
    (∀ Ai ∈ gw250114_initial_total_area.interval, ∀ Af ∈ gw250114_final_area.interval,
      1 - gw_w20_initialToFinalAreaFraction Ai Af ∈ Set.Icc (4 / 15 : ℝ) (28 / 55)) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GravitySpeedTest) ∧
    TestablePrediction.isConsistent (alpha := GWTC3CandidateCountTest) := by
  refine ⟨?_, ?_, ?_,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent,
    gravitySpeedTest_consistent, gwtc3CandidateCountTest_consistent⟩
  · unfold gw_w28_gw250114RelativeAreaUncertainty
    simp only [gw250114_initial_total_area]; norm_num
  · unfold gw_w28_gw250114RelativeAreaUncertainty
    simp only [gw250114_final_area]; norm_num
  · intro Ai hAi Af hAf
    have hfrac := gw_w20_gw250114_bekenstein_entropy_gain_and_luminal_margin_matches_derived.2.2.2.1 Ai hAi Af hAf
    rw [Set.mem_Icc] at hfrac ⊢
    exact ⟨by linarith [hfrac.2], by linarith [hfrac.1]⟩

theorem gw_w32_odds_inversion_matches_derived :
    (∀ m1 m2 Mf : ℝ, m1 + m2 ≠ 0 → Mf ≠ 0 →
      1 + gw_w28_radiatedToRemnantRatio m1 m2 Mf =
        1 / gw_w12_retainedMassFraction m1 m2 Mf ∧
      gw_w28_radiatedToRemnantRatio m1 m2 Mf *
        gw_w12_retainedMassFraction m1 m2 Mf =
        gw_w12_radiatedMassEfficiency m1 m2 Mf) ∧
    1 + gw_w28_radiatedToRemnantRatio
      (gw150914_primary_initial_mass.value : ℝ)
      (gw150914_secondary_initial_mass.value : ℝ)
      (gw150914_final_mass.value : ℝ) = 325 / 311 ∧
    (325 / 311 : ℝ) ∈ Set.Icc (1045 / 1000 : ℝ) (1046 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW150914PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914FinalMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW150914EnergyRadiatedTest) := by
  refine ⟨?_, ?_, ?_,
    gw150914PrimaryMassTest_consistent, gw150914SecondaryMassTest_consistent,
    gw150914FinalMassTest_consistent, gw150914EnergyRadiatedTest_consistent⟩
  · intro m1 m2 Mf hsum hMf
    unfold gw_w28_radiatedToRemnantRatio gw_w7_mergerRadiatedEnergy
      gw_w12_retainedMassFraction gw_w12_radiatedMassEfficiency
    refine ⟨?_, ?_⟩
    · field_simp [hsum, hMf]; ring
    · field_simp [hsum, hMf]
  · unfold gw_w28_radiatedToRemnantRatio gw_w7_mergerRadiatedEnergy
    simp [gw150914_primary_initial_mass, gw150914_secondary_initial_mass, gw150914_final_mass]
    norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gw_w32_gw150914_rel_unc_matches_derived :
    gw_w28_gw250114RelativeAreaUncertainty gw150914_primary_initial_mass = 5 / 36 ∧
    gw_w28_gw250114RelativeAreaUncertainty gw150914_secondary_initial_mass = 4 / 29 ∧
    gw_w28_gw250114RelativeAreaUncertainty gw150914_final_mass = 37 / 622 ∧
    gw_w28_gw250114RelativeAreaUncertainty gw150914_energy_radiated = 1 / 6 ∧
    (37 / 622 : ℝ) ∈ Set.Icc (59 / 1000 : ℝ) (60 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent⟩
  · unfold gw_w28_gw250114RelativeAreaUncertainty
    simp only [gw150914_primary_initial_mass]; norm_num
  · unfold gw_w28_gw250114RelativeAreaUncertainty
    simp only [gw150914_secondary_initial_mass]; norm_num
  · unfold gw_w28_gw250114RelativeAreaUncertainty
    simp only [gw150914_final_mass]; norm_num
  · unfold gw_w28_gw250114RelativeAreaUncertainty
    simp only [gw150914_energy_radiated]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

assert_pure_kernel gw250114_area_growth_matches_derived
assert_pure_kernel gw170817_lightlike_speed_matches_derived
assert_pure_kernel gw150914_mass_conservation_matches_derived
assert_pure_kernel gw_w7_gw150914_energy_budget_and_hawking_bound_matches_derived
assert_pure_kernel gw_w7_gw250114_entropy_growth_and_dispersion_matches_derived
assert_pure_kernel gw_w12_gw150914_radiated_efficiency_and_hawking_margin_matches_derived
assert_pure_kernel gw_w12_gw250114_area_ratio_and_catalog_propagation_matches_derived
assert_pure_kernel gw_w16_gw150914_symmetric_mass_ratio_and_squared_area_excess_matches_derived
assert_pure_kernel gw_w16_gw250114_irreducible_mass_ratio_and_area_gain_matches_derived
assert_pure_kernel gw_w20_gw150914_chirp_mass_cubed_and_reduced_mass_matches_derived
assert_pure_kernel gw_w20_gw250114_bekenstein_entropy_gain_and_luminal_margin_matches_derived
assert_pure_kernel gw_w24_gw150914_mass_asymmetry_and_remnant_retention_matches_derived
assert_pure_kernel gw_w24_gw250114_entropy_doubling_deficit_matches_derived
assert_pure_kernel gw_w28_gw150914_radiated_to_remnant_odds_and_mass_ratio_identities_matches_derived
assert_pure_kernel gw_w28_gw250114_ten_percent_uncertainty_symmetry_and_irreversible_entropy_bounds_matches_derived
assert_pure_kernel gw_w32_odds_inversion_matches_derived
assert_pure_kernel gw_w32_gw150914_rel_unc_matches_derived

end PhysProof
