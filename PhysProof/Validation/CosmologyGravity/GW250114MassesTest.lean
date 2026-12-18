import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Validation.CosmologyGravity.GravitationalWaveTest
import PhysProof.Validation.QuantumGravity.BekensteinTest
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! GW250114 Masses Test — The two GW250114 component masses from the LVK abstract (m₁ = 33.6 M☉, m₂ = 32.2 M☉; PRL 135, 2025, DOI 10.1103/kw5g-d732) recorded as Measurements. -/

set_option linter.style.longLine false
namespace PhysProof

def gw250114_primary_mass : Measurement where
  experimentName := "GW250114 primary component mass m₁"
  source := "LIGO-Virgo-KAGRA, Phys. Rev. Lett. 135 (2025); arXiv:2509.08054"
  doi := "10.1103/kw5g-d732"
  year := 2025
  value := 336 / 10
  uncertainty := 12 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def gw250114_secondary_mass : Measurement where
  experimentName := "GW250114 secondary component mass m₂"
  source := "LIGO-Virgo-KAGRA, Phys. Rev. Lett. 135 (2025); arXiv:2509.08054"
  doi := "10.1103/kw5g-d732"
  year := 2025
  value := 322 / 10
  uncertainty := 13 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.mass_

def gw250114_gmSunOverC2_km : ℚ := 132712440000000000000 / (299792458 ^ 2 * 1000)

theorem gw250114_gmSunOverC2_km_cast :
    (gw250114_gmSunOverC2_km : ℝ) = 132712440000000000000 / (299792458 ^ 2 * 1000) := by
  unfold gw250114_gmSunOverC2_km; norm_num

noncomputable def gw250114_derivedInitialArea_km2 : ℝ :=
  schwarzschildHorizonArea ((gw250114_primary_mass.value : ℝ) * gw250114_gmSunOverC2_km) +
    schwarzschildHorizonArea ((gw250114_secondary_mass.value : ℝ) * gw250114_gmSunOverC2_km)

theorem gw250114_area_sum_factored (m₁ m₂ K : ℝ) :
    schwarzschildHorizonArea (m₁ * K) + schwarzschildHorizonArea (m₂ * K) =
      16 * Real.pi * K ^ 2 * (m₁ ^ 2 + m₂ ^ 2) := by
  unfold schwarzschildHorizonArea schwarzschildRadius; ring

theorem gw250114_initial_area_derived_pi_coefficient :
    gw250114_derivedInitialArea_km2 =
      Real.pi * (15887276622434880000000000000000000 / 210266782409998183810490440081 : ℝ) := by
  unfold gw250114_derivedInitialArea_km2
  rw [gw250114_area_sum_factored, gw250114_gmSunOverC2_km_cast]
  simp only [gw250114_primary_mass, gw250114_secondary_mass]
  push_cast
  have h : (16 : ℝ) * (132712440000000000000 / (299792458 ^ 2 * 1000)) ^ 2 *
      ((336 / 10) ^ 2 + (322 / 10) ^ 2) =
      15887276622434880000000000000000000 / 210266782409998183810490440081 := by
    norm_num
  linear_combination Real.pi * h

theorem gw250114_initial_area_derived_bounds :
    237371 < gw250114_derivedInitialArea_km2 ∧ gw250114_derivedInitialArea_km2 < 237372 := by
  rw [gw250114_initial_area_derived_pi_coefficient]
  constructor
  · nlinarith [Real.pi_gt_d6]
  · nlinarith [Real.pi_lt_d6]

theorem gw250114_initial_area_matches_derived :
    gw250114_derivedInitialArea_km2 ∈ gw250114_initial_total_area.interval := by
  obtain ⟨hlo, hhi⟩ := gw250114_initial_area_derived_bounds
  simp only [Measurement.interval, gw250114_initial_total_area, Set.mem_Icc]
  push_cast
  constructor <;> linarith

theorem gw250114_initial_area_within_band_on_mass_box :
    ∀ m₁ ∈ gw250114_primary_mass.interval, ∀ m₂ ∈ gw250114_secondary_mass.interval,
      schwarzschildHorizonArea (m₁ * gw250114_gmSunOverC2_km) +
        schwarzschildHorizonArea (m₂ * gw250114_gmSunOverC2_km) ∈
        gw250114_initial_total_area.interval := by
  intro m₁ h₁ m₂ h₂
  rw [gw250114_area_sum_factored, gw250114_gmSunOverC2_km_cast]
  simp only [Measurement.interval, gw250114_primary_mass, gw250114_secondary_mass,
    gw250114_initial_total_area, Set.mem_Icc] at h₁ h₂ ⊢
  push_cast at h₁ h₂ ⊢
  obtain ⟨h₁l, h₁u⟩ := h₁
  obtain ⟨h₂l, h₂u⟩ := h₂
  have hm₁lo : (324 / 10 : ℝ) ^ 2 ≤ m₁ ^ 2 := by nlinarith
  have hm₁hi : m₁ ^ 2 ≤ (348 / 10 : ℝ) ^ 2 := by nlinarith
  have hm₂lo : (309 / 10 : ℝ) ^ 2 ≤ m₂ ^ 2 := by nlinarith
  have hm₂hi : m₂ ^ 2 ≤ (335 / 10 : ℝ) ^ 2 := by nlinarith
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add hm₁lo hm₂lo) (le_of_lt Real.pi_pos),
      mul_le_mul_of_nonneg_right (le_of_lt hpi_lo)
        (add_nonneg (sq_nonneg (324 / 10 : ℝ)) (sq_nonneg (309 / 10 : ℝ)))]
  · nlinarith [mul_le_mul_of_nonneg_left (add_le_add hm₁hi hm₂hi) (le_of_lt Real.pi_pos),
      mul_le_mul_of_nonneg_right (le_of_lt hpi_hi)
        (add_nonneg (sq_nonneg (348 / 10 : ℝ)) (sq_nonneg (335 / 10 : ℝ)))]

theorem gw250114_derived_initial_area_below_remnant_area :
    gw250114_derivedInitialArea_km2 <
      (gw250114_final_area.value : ℝ) - gw250114_final_area.uncertainty := by
  obtain ⟨_, hhi⟩ := gw250114_initial_area_derived_bounds
  simp only [gw250114_final_area]
  push_cast
  linarith

theorem gw250114_rival_primary_mass_exceeds_remnant_area :
    ∀ m₁ : ℝ, 52 ≤ m₁ → ∀ m₂ ∈ gw250114_secondary_mass.interval,
      (gw250114_final_area.value : ℝ) <
        schwarzschildHorizonArea (m₁ * gw250114_gmSunOverC2_km) +
          schwarzschildHorizonArea (m₂ * gw250114_gmSunOverC2_km) := by
  intro m₁ h₁ m₂ h₂
  rw [gw250114_area_sum_factored, gw250114_gmSunOverC2_km_cast]
  simp only [Measurement.interval, gw250114_secondary_mass, gw250114_final_area,
    Set.mem_Icc] at h₂ ⊢
  push_cast at h₂ ⊢
  obtain ⟨h₂l, _⟩ := h₂
  have hm₁lo : (52 : ℝ) ^ 2 ≤ m₁ ^ 2 := by nlinarith
  have hm₂lo : (309 / 10 : ℝ) ^ 2 ≤ m₂ ^ 2 := by nlinarith
  have hpi_lo := Real.pi_gt_d6
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add hm₁lo hm₂lo) (le_of_lt Real.pi_pos),
    mul_le_mul_of_nonneg_right (le_of_lt hpi_lo)
      (add_nonneg (sq_nonneg (52 : ℝ)) (sq_nonneg (309 / 10 : ℝ)))]

theorem gw250114_primary_mass_refutes_area_violating_band :
    ¬ gw250114_primary_mass.consistentWith (Set.Ici 52) := by
  intro h
  have hmem : ((gw250114_primary_mass.value : ℝ) - gw250114_primary_mass.uncertainty) ∈
      gw250114_primary_mass.interval :=
    ⟨le_refl _, gw250114_primary_mass.interval_nonempty⟩
  have hin := h hmem
  simp only [gw250114_primary_mass, Set.mem_Ici] at hin
  push_cast at hin
  norm_num at hin

theorem gw250114_area_violating_mass_theory_falsified (T : Prop)
    (hT : T → gw250114_primary_mass.consistentWith (Set.Ici 52)) : ¬ T :=
  fun h => gw250114_primary_mass_refutes_area_violating_band (hT h)

inductive GW250114PrimaryMassTest : Type
inductive GW250114SecondaryMassTest : Type

noncomputable instance : TestablePrediction GW250114PrimaryMassTest where
  theoreticalBound := Set.Icc 25 40
  measurement := gw250114_primary_mass

instance : PriorRegimeOf GW250114PrimaryMassTest where
  priorRegime := .ConditionalBranch
  priorNote := "Full-IMR GR waveform parameter estimate for GW250114 primary mass (LVK PRL 135, 111403, 2025); conditional on GR waveform templates."

noncomputable instance : TestablePrediction GW250114SecondaryMassTest where
  theoreticalBound := Set.Icc 25 40
  measurement := gw250114_secondary_mass

instance : PriorRegimeOf GW250114SecondaryMassTest where
  priorRegime := .ConditionalBranch
  priorNote := "Full-IMR GR waveform parameter estimate for GW250114 secondary mass (LVK PRL 135, 111403, 2025); conditional on GR waveform templates."

theorem gw250114PrimaryMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) := by
  change gw250114_primary_mass.consistentWith (Set.Icc 25 40)
  apply Measurement.consistentWith_Icc
  · simp [gw250114_primary_mass]; norm_num
  · simp [gw250114_primary_mass]; norm_num

theorem gw250114SecondaryMassTest_consistent :
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  change gw250114_secondary_mass.consistentWith (Set.Icc 25 40)
  apply Measurement.consistentWith_Icc
  · simp [gw250114_secondary_mass]; norm_num
  · simp [gw250114_secondary_mass]; norm_num

theorem gw250114_masses_dimensions :
    gw250114_primary_mass.dimension = Dimension.mass_ ∧
    gw250114_secondary_mass.dimension = Dimension.mass_ ∧
    gw250114_initial_total_area.dimension = Dimension.area := ⟨rfl, rfl, rfl⟩

example : schwarzschildHorizonArea (1 * 1) + schwarzschildHorizonArea (1 * 1) =
    32 * Real.pi := by
  rw [gw250114_area_sum_factored]; ring

example : gw250114_derivedInitialArea_km2 < (gw250114_final_area.value : ℝ) := by
  have h := gw250114_derived_initial_area_below_remnant_area
  have hu : (0 : ℝ) ≤ gw250114_final_area.uncertainty := by
    exact_mod_cast gw250114_final_area.uncertainty_nonneg
  linarith

theorem gw250114_mass_box_area_matches_derived :
    gw250114_derivedInitialArea_km2 =
      Real.pi * (15887276622434880000000000000000000 / 210266782409998183810490440081 : ℝ) ∧
    (∀ m₁ ∈ gw250114_primary_mass.interval, ∀ m₂ ∈ gw250114_secondary_mass.interval,
      schwarzschildHorizonArea (m₁ * gw250114_gmSunOverC2_km) +
        schwarzschildHorizonArea (m₂ * gw250114_gmSunOverC2_km) ∈
        gw250114_initial_total_area.interval) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) :=
  ⟨gw250114_initial_area_derived_pi_coefficient,
   gw250114_initial_area_within_band_on_mass_box,
   gw250114PrimaryMassTest_consistent,
   gw250114SecondaryMassTest_consistent⟩

theorem gw250114_mass_hawking_floor_matches_derived :
    gw250114_derivedInitialArea_km2 ∈ gw250114_initial_total_area.interval ∧
    gw250114_derivedInitialArea_km2 <
      (gw250114_final_area.value : ℝ) - gw250114_final_area.uncertainty ∧
    (∀ m₁ : ℝ, 52 ≤ m₁ → ∀ m₂ ∈ gw250114_secondary_mass.interval,
      (gw250114_final_area.value : ℝ) <
        schwarzschildHorizonArea (m₁ * gw250114_gmSunOverC2_km) +
          schwarzschildHorizonArea (m₂ * gw250114_gmSunOverC2_km)) ∧
    ¬ gw250114_primary_mass.consistentWith (Set.Ici 52) :=
  ⟨gw250114_initial_area_matches_derived,
   gw250114_derived_initial_area_below_remnant_area,
   gw250114_rival_primary_mass_exceeds_remnant_area,
   gw250114_primary_mass_refutes_area_violating_band⟩

example : gw250114_derivedInitialArea_km2 ∈ gw250114_initial_total_area.interval :=
  gw250114_mass_hawking_floor_matches_derived.1

noncomputable def gwmass_w7_componentSchwarzschildRadius_km (m_sun : ℝ) : ℝ :=
  schwarzschildRadius (m_sun * gw250114_gmSunOverC2_km)

noncomputable def gwmass_w7_componentHorizonArea_km2 (m_sun : ℝ) : ℝ :=
  schwarzschildHorizonArea (m_sun * gw250114_gmSunOverC2_km)

noncomputable def gwmass_w7_kerrAreaFactor (chi : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - chi ^ 2)) / 2

noncomputable def gwmass_w7_kerrInitialArea_km2 (chi : ℝ) : ℝ :=
  gw250114_derivedInitialArea_km2 * gwmass_w7_kerrAreaFactor chi

noncomputable def gwmass_w7_symmetricMassRatio (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) / (m1 + m2) ^ 2

theorem gwmass_w7_component_radii_and_bekenstein_area_matches_derived :
    (∀ m_sun : ℝ,
      bekensteinHawkingEntropy (m_sun * gw250114_gmSunOverC2_km) =
        gwmass_w7_componentHorizonArea_km2 m_sun / 4 ∧
      bekensteinHawkingEntropy (m_sun * gw250114_gmSunOverC2_km) =
        bekensteinBound (gwmass_w7_componentSchwarzschildRadius_km m_sun)
          (m_sun * gw250114_gmSunOverC2_km)) ∧
    gwmass_w7_componentSchwarzschildRadius_km (gw250114_primary_mass.value : ℝ) ∈
      Set.Icc (992 / 10 : ℝ) (993 / 10) ∧
    gwmass_w7_componentSchwarzschildRadius_km (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (950 / 10 : ℝ) (952 / 10) ∧
    gwmass_w7_componentHorizonArea_km2 (gw250114_primary_mass.value : ℝ) ∈
      Set.Icc (123733 : ℝ) 123735 ∧
    gwmass_w7_componentHorizonArea_km2 (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (113637 : ℝ) 113639 ∧
    gw250114_derivedInitialArea_km2 ∈
      TestablePrediction.theoreticalBound (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent,
    gw250114InitialAreaTest_consistent⟩
  · intro m_sun
    exact ⟨bekensteinHawking_eq_area_div_four (m_sun * gw250114_gmSunOverC2_km),
      bh_entropy_saturates_bekenstein (m_sun * gw250114_gmSunOverC2_km)⟩
  · unfold gwmass_w7_componentSchwarzschildRadius_km schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold gwmass_w7_componentSchwarzschildRadius_km schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> norm_num
  · unfold gwmass_w7_componentHorizonArea_km2 schwarzschildHorizonArea schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hpi_lo, hpi_hi]
  · unfold gwmass_w7_componentHorizonArea_km2 schwarzschildHorizonArea schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hpi_lo, hpi_hi]
  · change gw250114_derivedInitialArea_km2 ∈ Set.Icc (100000 : ℝ) 500000
    rw [Set.mem_Icc]
    constructor <;> linarith [hA_lo, hA_hi]

theorem gwmass_w7_kerr_spin_bound_and_mass_ratio_matches_derived :
    gwmass_w7_kerrAreaFactor (26 / 100) ∈ Set.Icc (9828 / 10000 : ℝ) (98285 / 100000) ∧
    gwmass_w7_kerrInitialArea_km2 (26 / 100) ∈ Set.Icc (233288 : ℝ) 233302 ∧
    gwmass_w7_kerrInitialArea_km2 (26 / 100) ∈ gw250114_initial_total_area.interval ∧
    gwmass_w7_kerrInitialArea_km2 (26 / 100) <
      (gw250114_final_area.value : ℝ) - gw250114_final_area.uncertainty ∧
    gwmass_w7_symmetricMassRatio (gw250114_primary_mass.value : ℝ)
      (gw250114_secondary_mass.value : ℝ) ∈ Set.Icc (2498 / 10000 : ℝ) (1 / 4) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  have hsqrt_lo : (9656 / 10000 : ℝ) ≤ Real.sqrt (1 - (26 / 100 : ℝ) ^ 2) :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hsqrt_hi : Real.sqrt (1 - (26 / 100 : ℝ) ^ 2) < 9657 / 10000 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hfac : gwmass_w7_kerrAreaFactor (26 / 100) ∈
      Set.Icc (9828 / 10000 : ℝ) (98285 / 100000) := by
    unfold gwmass_w7_kerrAreaFactor
    rw [Set.mem_Icc]
    constructor <;> linarith [hsqrt_lo, hsqrt_hi]
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  have hkerr_bounds : gwmass_w7_kerrInitialArea_km2 (26 / 100) ∈
      Set.Icc (233288 : ℝ) 233302 := by
    unfold gwmass_w7_kerrInitialArea_km2
    rw [Set.mem_Icc] at hfac ⊢
    constructor <;> nlinarith [hfac.1, hfac.2, hA_lo, hA_hi]
  refine ⟨hfac, hkerr_bounds, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · rw [Set.mem_Icc] at hkerr_bounds
    simp only [Measurement.interval, gw250114_initial_total_area, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hkerr_bounds.1, hkerr_bounds.2]
  · rw [Set.mem_Icc] at hkerr_bounds
    simp only [gw250114_final_area]
    push_cast
    linarith [hkerr_bounds.2]
  · unfold gwmass_w7_symmetricMassRatio
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> norm_num

example : gwmass_w7_kerrInitialArea_km2 (26 / 100) ∈ gw250114_initial_total_area.interval :=
  gwmass_w7_kerr_spin_bound_and_mass_ratio_matches_derived.2.2.1

example : gwmass_w7_componentSchwarzschildRadius_km (gw250114_primary_mass.value : ℝ) ∈
    Set.Icc (992 / 10 : ℝ) (993 / 10) :=
  gwmass_w7_component_radii_and_bekenstein_area_matches_derived.2.1

assert_no_sorry gw250114_area_sum_factored
assert_no_sorry gw250114_gmSunOverC2_km_cast
assert_no_sorry gw250114_initial_area_derived_pi_coefficient
assert_no_sorry gw250114_initial_area_derived_bounds
assert_no_sorry gw250114_initial_area_matches_derived
assert_no_sorry gw250114_initial_area_within_band_on_mass_box
assert_no_sorry gw250114_derived_initial_area_below_remnant_area
assert_no_sorry gw250114_rival_primary_mass_exceeds_remnant_area
assert_no_sorry gw250114_primary_mass_refutes_area_violating_band
assert_no_sorry gw250114_area_violating_mass_theory_falsified
assert_no_sorry gw250114PrimaryMassTest_consistent
assert_no_sorry gw250114SecondaryMassTest_consistent
assert_no_sorry gw250114_masses_dimensions

noncomputable def gwmass_w12_equalMassLimitArea_km2 (M_tot : ℝ) : ℝ :=
  8 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * M_tot ^ 2

noncomputable def gwmass_w12_mergedNoLossArea_km2 (m1 m2 : ℝ) : ℝ :=
  schwarzschildHorizonArea ((m1 + m2) * gw250114_gmSunOverC2_km)

theorem gwmass_w12_equal_mass_area_decomposition_and_excess_matches_derived :
    (∀ m1 m2 : ℝ,
      gwmass_w7_componentHorizonArea_km2 m1 + gwmass_w7_componentHorizonArea_km2 m2 =
        gwmass_w12_equalMassLimitArea_km2 (m1 + m2) +
          8 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * (m1 - m2) ^ 2) ∧
    (∀ m1 m2 : ℝ,
      gwmass_w12_equalMassLimitArea_km2 (m1 + m2) ≤
        gwmass_w7_componentHorizonArea_km2 m1 + gwmass_w7_componentHorizonArea_km2 m2) ∧
    gwmass_w12_equalMassLimitArea_km2
      ((gw250114_primary_mass.value : ℝ) + (gw250114_secondary_mass.value : ℝ)) ∈
      Set.Icc (237264 : ℝ) 237266 ∧
    gwmass_w12_equalMassLimitArea_km2
      ((gw250114_primary_mass.value : ℝ) + (gw250114_secondary_mass.value : ℝ)) ∈
      gw250114_initial_total_area.interval ∧
    gw250114_derivedInitialArea_km2 -
      gwmass_w12_equalMassLimitArea_km2
        ((gw250114_primary_mass.value : ℝ) + (gw250114_secondary_mass.value : ℝ)) ∈
      Set.Icc (106 : ℝ) 108 ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hdecomp : ∀ m1 m2 : ℝ,
      gwmass_w7_componentHorizonArea_km2 m1 + gwmass_w7_componentHorizonArea_km2 m2 =
        gwmass_w12_equalMassLimitArea_km2 (m1 + m2) +
          8 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * (m1 - m2) ^ 2 := by
    intro m1 m2
    unfold gwmass_w7_componentHorizonArea_km2 gwmass_w12_equalMassLimitArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    ring
  have heq_bounds : gwmass_w12_equalMassLimitArea_km2
      ((gw250114_primary_mass.value : ℝ) + (gw250114_secondary_mass.value : ℝ)) ∈
      Set.Icc (237264 : ℝ) 237266 := by
    unfold gwmass_w12_equalMassLimitArea_km2
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hpi_lo, hpi_hi]
  refine ⟨hdecomp, ?_, heq_bounds, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · intro m1 m2
    rw [hdecomp m1 m2]
    have hnonneg : 0 ≤ 8 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * (m1 - m2) ^ 2 := by
      positivity
    linarith
  · rw [Set.mem_Icc] at heq_bounds
    simp only [Measurement.interval, gw250114_initial_total_area, Set.mem_Icc]
    push_cast
    constructor <;> linarith [heq_bounds.1, heq_bounds.2]
  · have hdiff : gw250114_derivedInitialArea_km2 -
        gwmass_w12_equalMassLimitArea_km2
          ((gw250114_primary_mass.value : ℝ) + (gw250114_secondary_mass.value : ℝ)) =
        8 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 *
          ((gw250114_primary_mass.value : ℝ) - (gw250114_secondary_mass.value : ℝ)) ^ 2 := by
      unfold gw250114_derivedInitialArea_km2
      have h := hdecomp (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ)
      unfold gwmass_w7_componentHorizonArea_km2 at h
      linarith
    rw [hdiff, gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hpi_lo, hpi_hi]

theorem gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived :
    (∀ m1 m2 : ℝ,
      gwmass_w12_mergedNoLossArea_km2 m1 m2 =
        gwmass_w7_componentHorizonArea_km2 m1 + gwmass_w7_componentHorizonArea_km2 m2 +
          32 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * m1 * m2) ∧
    (∀ m1 m2 : ℝ,
      gwmass_w12_mergedNoLossArea_km2 m1 m2 =
        2 * gwmass_w12_equalMassLimitArea_km2 (m1 + m2)) ∧
    gwmass_w12_mergedNoLossArea_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (474528 : ℝ) 474531 ∧
    (gw250114_final_area.value : ℝ) <
      gwmass_w12_mergedNoLossArea_km2
        (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∧
    (gw250114_final_area.value : ℝ) / gw250114_derivedInitialArea_km2 ∈
      Set.Icc (168 / 100 : ℝ) (169 / 100) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  have hA_pos : (0 : ℝ) < gw250114_derivedInitialArea_km2 := by linarith
  have h2eq : ∀ m1 m2 : ℝ,
      gwmass_w12_mergedNoLossArea_km2 m1 m2 =
        2 * gwmass_w12_equalMassLimitArea_km2 (m1 + m2) := by
    intro m1 m2
    unfold gwmass_w12_mergedNoLossArea_km2 gwmass_w12_equalMassLimitArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    ring
  have hmerged : gwmass_w12_mergedNoLossArea_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (474528 : ℝ) 474531 := by
    unfold gwmass_w12_mergedNoLossArea_km2 schwarzschildHorizonArea schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hpi_lo, hpi_hi]
  refine ⟨?_, h2eq, hmerged, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent,
    gw250114FinalAreaTest_consistent⟩
  · intro m1 m2
    unfold gwmass_w12_mergedNoLossArea_km2 gwmass_w7_componentHorizonArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    ring
  · rw [Set.mem_Icc] at hmerged
    simp only [gw250114_final_area]
    push_cast
    linarith [hmerged.1]
  · simp only [gw250114_final_area, Set.mem_Icc]
    push_cast
    constructor
    · rw [le_div_iff₀ hA_pos]; linarith
    · rw [div_le_iff₀ hA_pos]; linarith

example : gwmass_w12_mergedNoLossArea_km2 33.6 32.2 =
    2 * gwmass_w12_equalMassLimitArea_km2 (33.6 + 32.2) :=
  gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived.2.1 33.6 32.2

example : (gw250114_final_area.value : ℝ) / gw250114_derivedInitialArea_km2 ∈
    Set.Icc (168 / 100 : ℝ) (169 / 100) :=
  gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived.2.2.2.2.1

noncomputable def gwmass_w16_componentAreaDifference_km2 (m1 m2 : ℝ) : ℝ :=
  gwmass_w7_componentHorizonArea_km2 m1 - gwmass_w7_componentHorizonArea_km2 m2

noncomputable def gwmass_w16_radiativeAreaDeficit_km2 (m1 m2 A_rem : ℝ) : ℝ :=
  gwmass_w12_mergedNoLossArea_km2 m1 m2 - A_rem

theorem gwmass_w16_component_area_difference_and_ratio_matches_derived :
    (∀ m1 m2 : ℝ,
      gwmass_w16_componentAreaDifference_km2 m1 m2 =
        16 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * (m1 + m2) * (m1 - m2)) ∧
    (∀ m1 m2 : ℝ, m2 ≠ 0 →
      gwmass_w7_componentHorizonArea_km2 m1 / gwmass_w7_componentHorizonArea_km2 m2 =
        (m1 / m2) ^ 2) ∧
    gwmass_w16_componentAreaDifference_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (10095 : ℝ) 10097 ∧
    gwmass_w7_componentHorizonArea_km2 (gw250114_primary_mass.value : ℝ) /
      gwmass_w7_componentHorizonArea_km2 (gw250114_secondary_mass.value : ℝ) = 576 / 529 ∧
    (576 / 529 : ℝ) ∈ Set.Icc (1088 / 1000 : ℝ) (1089 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hK_ne : (gw250114_gmSunOverC2_km : ℝ) ≠ 0 := by
    rw [gw250114_gmSunOverC2_km_cast]; norm_num
  have hrat : ∀ m1 m2 : ℝ, m2 ≠ 0 →
      gwmass_w7_componentHorizonArea_km2 m1 / gwmass_w7_componentHorizonArea_km2 m2 =
        (m1 / m2) ^ 2 := by
    intro m1 m2 hm2
    unfold gwmass_w7_componentHorizonArea_km2 schwarzschildHorizonArea schwarzschildRadius
    field_simp [hm2, hpi_ne, hK_ne]
  refine ⟨?_, hrat, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · intro m1 m2
    unfold gwmass_w16_componentAreaDifference_km2 gwmass_w7_componentHorizonArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    ring
  · unfold gwmass_w16_componentAreaDifference_km2 gwmass_w7_componentHorizonArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast
    constructor <;> nlinarith [hpi_lo, hpi_hi]
  · rw [hrat (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ)
      (by simp [gw250114_secondary_mass])]
    simp [gw250114_primary_mass, gw250114_secondary_mass]
    norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gwmass_w16_radiative_area_deficit_and_entropy_gain_matches_derived :
    (∀ m1 m2 A_rem : ℝ,
      (A_rem - (gwmass_w7_componentHorizonArea_km2 m1 + gwmass_w7_componentHorizonArea_km2 m2)) +
        gwmass_w16_radiativeAreaDeficit_km2 m1 m2 A_rem =
        32 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * m1 * m2) ∧
    gwmass_w16_radiativeAreaDeficit_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ)
      (gw250114_final_area.value : ℝ) ∈ Set.Icc (74528 : ℝ) 74531 ∧
    (gw250114_final_area.value : ℝ) - gw250114_derivedInitialArea_km2 ∈
      Set.Icc (162627 : ℝ) 162629 ∧
    ((gw250114_final_area.value : ℝ) - gw250114_derivedInitialArea_km2) / 4 ∈
      Set.Icc (40656 : ℝ) 40658 ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  have hmerged := gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived.2.2.1
  rw [Set.mem_Icc] at hmerged
  refine ⟨?_, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent⟩
  · intro m1 m2 A_rem
    unfold gwmass_w16_radiativeAreaDeficit_km2 gwmass_w12_mergedNoLossArea_km2
      gwmass_w7_componentHorizonArea_km2 schwarzschildHorizonArea schwarzschildRadius
    ring
  · unfold gwmass_w16_radiativeAreaDeficit_km2
    simp only [gw250114_final_area, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hmerged.1, hmerged.2]
  · simp only [gw250114_final_area, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hA_lo, hA_hi]
  · simp only [gw250114_final_area, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hA_lo, hA_hi]

noncomputable def gwmass_w20_chirpMassFifthPower (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) ^ 3 / (m1 + m2)

noncomputable def gwmass_w20_crossTermArea_km2 (m1 m2 : ℝ) : ℝ :=
  32 * Real.pi * (gw250114_gmSunOverC2_km : ℝ) ^ 2 * m1 * m2

noncomputable def gwmass_w20_centralAreaResidual_km2 : ℝ :=
  (gw250114_initial_total_area.value : ℝ) - gw250114_derivedInitialArea_km2

theorem gwmass_w20_chirp_mass_fifth_power_and_reduced_horizon_area_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      gwmass_w20_crossTermArea_km2 m1 m2 =
        gwmass_w12_mergedNoLossArea_km2 m1 m2 -
          (gwmass_w7_componentHorizonArea_km2 m1 + gwmass_w7_componentHorizonArea_km2 m2) ∧
      gwmass_w20_crossTermArea_km2 m1 m2 / gwmass_w12_mergedNoLossArea_km2 m1 m2 =
        2 * gwmass_w7_symmetricMassRatio m1 m2) ∧
    gwmass_w20_crossTermArea_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (237156 : ℝ) 237160 ∧
    gwmass_w20_chirpMassFifthPower
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc ((28 : ℝ) ^ 5) ((29 : ℝ) ^ 5) ∧
    (gw250114_secondary_mass.value : ℝ) / (gw250114_primary_mass.value : ℝ) = 23 / 24 ∧
    (23 / 24 : ℝ) ∈ Set.Icc (958 / 1000 : ℝ) (959 / 1000) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hK_ne : (gw250114_gmSunOverC2_km : ℝ) ≠ 0 := by
    rw [gw250114_gmSunOverC2_km_cast]; norm_num
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  have hmerged := gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived.2.2.1
  rw [Set.mem_Icc] at hmerged
  have hcross_eq : gwmass_w20_crossTermArea_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) =
      gwmass_w12_mergedNoLossArea_km2
        (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) -
        gw250114_derivedInitialArea_km2 := by
    unfold gwmass_w20_crossTermArea_km2 gwmass_w12_mergedNoLossArea_km2
      gw250114_derivedInitialArea_km2 schwarzschildHorizonArea schwarzschildRadius
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · intro m1 m2 hne
    unfold gwmass_w20_crossTermArea_km2 gwmass_w12_mergedNoLossArea_km2
      gwmass_w7_componentHorizonArea_km2 gwmass_w7_symmetricMassRatio
      schwarzschildHorizonArea schwarzschildRadius
    refine ⟨by ring, ?_⟩
    field_simp [hne, hpi_ne, hK_ne]
    ring
  · rw [hcross_eq, Set.mem_Icc]
    constructor <;> linarith [hmerged.1, hmerged.2, hA_lo, hA_hi]
  · unfold gwmass_w20_chirpMassFifthPower
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · simp [gw250114_secondary_mass, gw250114_primary_mass]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gwmass_w20_kerr_spin_corridor_and_central_area_residual_matches_derived :
    (∀ chi ∈ Set.Icc (0 : ℝ) (26 / 100),
      gwmass_w7_kerrAreaFactor (26 / 100) ≤ gwmass_w7_kerrAreaFactor chi ∧
      gwmass_w7_kerrAreaFactor chi ≤ 1 ∧
      gwmass_w7_kerrInitialArea_km2 chi ∈ Set.Icc (233288 : ℝ) 237372 ∧
      gwmass_w7_kerrInitialArea_km2 chi ∈ gw250114_initial_total_area.interval) ∧
    gwmass_w20_centralAreaResidual_km2 ∈ Set.Icc (2628 : ℝ) 2629 ∧
    gwmass_w20_centralAreaResidual_km2 ≤
      (11 / 100 : ℝ) * (gw250114_initial_total_area.uncertainty : ℝ) ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) ∧
    ¬ gw250114_primary_mass.consistentWith (Set.Ici 52) := by
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  have hkerr26 := gwmass_w7_kerr_spin_bound_and_mass_ratio_matches_derived.2.1
  rw [Set.mem_Icc] at hkerr26
  refine ⟨?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent,
    gw250114_primary_mass_refutes_area_violating_band⟩
  · intro chi hchi
    rw [Set.mem_Icc] at hchi
    have hsq_le : chi ^ 2 ≤ (26 / 100 : ℝ) ^ 2 := by nlinarith [hchi.1, hchi.2]
    have hsq_nonneg : (0 : ℝ) ≤ chi ^ 2 := sq_nonneg chi
    have hsqrt_lo : Real.sqrt (1 - (26 / 100 : ℝ) ^ 2) ≤ Real.sqrt (1 - chi ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsqrt_hi : Real.sqrt (1 - chi ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]
      linarith
    have hfac_lo : gwmass_w7_kerrAreaFactor (26 / 100) ≤ gwmass_w7_kerrAreaFactor chi := by
      unfold gwmass_w7_kerrAreaFactor; linarith
    have hfac_hi : gwmass_w7_kerrAreaFactor chi ≤ 1 := by
      unfold gwmass_w7_kerrAreaFactor; linarith
    have hA_pos : (0 : ℝ) ≤ gw250114_derivedInitialArea_km2 := by linarith
    have hk_lo : gwmass_w7_kerrInitialArea_km2 (26 / 100) ≤ gwmass_w7_kerrInitialArea_km2 chi := by
      unfold gwmass_w7_kerrInitialArea_km2
      exact mul_le_mul_of_nonneg_left hfac_lo hA_pos
    have hk_hi : gwmass_w7_kerrInitialArea_km2 chi ≤ gw250114_derivedInitialArea_km2 := by
      unfold gwmass_w7_kerrInitialArea_km2
      nlinarith
    refine ⟨hfac_lo, hfac_hi, ⟨by linarith [hkerr26.1, hk_lo], by linarith [hk_hi, hA_hi]⟩, ?_⟩
    simp only [Measurement.interval, gw250114_initial_total_area, Set.mem_Icc]
    push_cast
    exact ⟨by linarith [hkerr26.1, hk_lo], by linarith [hk_hi, hA_hi]⟩
  · unfold gwmass_w20_centralAreaResidual_km2
    simp only [gw250114_initial_total_area, Set.mem_Icc]
    push_cast
    exact ⟨by linarith [hA_hi], by linarith [hA_lo]⟩
  · unfold gwmass_w20_centralAreaResidual_km2
    simp only [gw250114_initial_total_area]
    push_cast
    linarith [hA_lo]

noncomputable def gwmass_w24_massAsymmetry (m1 m2 : ℝ) : ℝ :=
  (m1 - m2) / (m1 + m2)

noncomputable def gwmass_w24_kerrSpinAreaReduction_km2 (chi : ℝ) : ℝ :=
  gw250114_derivedInitialArea_km2 - gwmass_w7_kerrInitialArea_km2 chi

theorem gwmass_w24_mass_asymmetry_and_equal_mass_area_fraction_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      (gwmass_w24_massAsymmetry m1 m2) ^ 2 +
        4 * gwmass_w7_symmetricMassRatio m1 m2 = 1) ∧
    gwmass_w24_massAsymmetry
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) = 1 / 47 ∧
    gwmass_w7_symmetricMassRatio
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) = 552 / 2209 ∧
    (gwmass_w7_componentHorizonArea_km2 (gw250114_primary_mass.value : ℝ) +
      gwmass_w7_componentHorizonArea_km2 (gw250114_secondary_mass.value : ℝ)) /
      gwmass_w12_mergedNoLossArea_km2
        (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) =
      1105 / 2209 ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hK_ne : (gw250114_gmSunOverC2_km : ℝ) ≠ 0 := by
    rw [gw250114_gmSunOverC2_km_cast]; norm_num
  refine ⟨?_, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · intro m1 m2 hne
    unfold gwmass_w24_massAsymmetry gwmass_w7_symmetricMassRatio
    field_simp [hne]
    ring
  · unfold gwmass_w24_massAsymmetry
    simp [gw250114_primary_mass, gw250114_secondary_mass]; norm_num
  · unfold gwmass_w7_symmetricMassRatio
    simp [gw250114_primary_mass, gw250114_secondary_mass]; norm_num
  · unfold gwmass_w7_componentHorizonArea_km2 gwmass_w12_mergedNoLossArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    simp only [gw250114_primary_mass, gw250114_secondary_mass]
    push_cast
    field_simp [hpi_ne, hK_ne]
    ring

theorem gwmass_w24_kerr_spin_area_reduction_and_remnant_margin_matches_derived :
    (∀ chi : ℝ,
      gwmass_w24_kerrSpinAreaReduction_km2 chi =
        ((1 - Real.sqrt (1 - chi ^ 2)) / 2) * gw250114_derivedInitialArea_km2 ∧
      gwmass_w7_kerrInitialArea_km2 chi + gwmass_w24_kerrSpinAreaReduction_km2 chi =
        gw250114_derivedInitialArea_km2) ∧
    gwmass_w24_kerrSpinAreaReduction_km2 0 = 0 ∧
    gwmass_w24_kerrSpinAreaReduction_km2 (26 / 100) ∈ Set.Icc (4069 : ℝ) 4084 ∧
    (∀ chi ∈ Set.Icc (0 : ℝ) (26 / 100),
      (gw250114_final_area.value : ℝ) - gwmass_w7_kerrInitialArea_km2 chi ∈
        Set.Icc (162628 : ℝ) 166712) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  obtain ⟨hA_lo, hA_hi⟩ := gw250114_initial_area_derived_bounds
  have hkerr26 := gwmass_w7_kerr_spin_bound_and_mass_ratio_matches_derived.2.1
  rw [Set.mem_Icc] at hkerr26
  have hcorr := gwmass_w20_kerr_spin_corridor_and_central_area_residual_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent⟩
  · intro chi
    unfold gwmass_w24_kerrSpinAreaReduction_km2 gwmass_w7_kerrInitialArea_km2
      gwmass_w7_kerrAreaFactor
    exact ⟨by ring, by ring⟩
  · unfold gwmass_w24_kerrSpinAreaReduction_km2 gwmass_w7_kerrInitialArea_km2
      gwmass_w7_kerrAreaFactor
    norm_num
  · unfold gwmass_w24_kerrSpinAreaReduction_km2
    rw [Set.mem_Icc]
    exact ⟨by linarith [hA_lo, hkerr26.2], by linarith [hA_hi, hkerr26.1]⟩
  · intro chi hchi
    have hc := (hcorr chi hchi).2.2.1
    rw [Set.mem_Icc] at hc ⊢
    simp only [gw250114_final_area]
    push_cast
    exact ⟨by linarith [hc.2], by linarith [hc.1]⟩

example : gwmass_w7_componentHorizonArea_km2 (gw250114_primary_mass.value : ℝ) /
    gwmass_w7_componentHorizonArea_km2 (gw250114_secondary_mass.value : ℝ) = 576 / 529 :=
  gwmass_w16_component_area_difference_and_ratio_matches_derived.2.2.2.1

example : (gw250114_final_area.value : ℝ) - gw250114_derivedInitialArea_km2 ∈
    Set.Icc (162627 : ℝ) 162629 :=
  gwmass_w16_radiative_area_deficit_and_entropy_gain_matches_derived.2.2.1

example : (gw250114_secondary_mass.value : ℝ) / (gw250114_primary_mass.value : ℝ) = 23 / 24 :=
  gwmass_w20_chirp_mass_fifth_power_and_reduced_horizon_area_matches_derived.2.2.2.1

noncomputable def gwmass_w28_binaryReducedMass (m1 m2 : ℝ) : ℝ :=
  (m1 * m2) / (m1 + m2)

noncomputable def gwmass_w28_componentRadiusRatio (m1 m2 : ℝ) : ℝ :=
  gwmass_w7_componentSchwarzschildRadius_km m1 / gwmass_w7_componentSchwarzschildRadius_km m2

theorem gwmass_w28_binary_reduced_mass_and_component_radius_ratio_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      gwmass_w28_binaryReducedMass m1 m2 =
        (m1 + m2) * gwmass_w7_symmetricMassRatio m1 m2) ∧
    (∀ m1 m2 : ℝ, m2 ≠ 0 →
      gwmass_w28_componentRadiusRatio m1 m2 = m1 / m2 ∧
      (gwmass_w28_componentRadiusRatio m1 m2) ^ 2 =
        gwmass_w7_componentHorizonArea_km2 m1 / gwmass_w7_componentHorizonArea_km2 m2) ∧
    gwmass_w28_binaryReducedMass
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) = 3864 / 235 ∧
    gwmass_w28_binaryReducedMass
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (1644 / 100 : ℝ) (1645 / 100) ∧
    gwmass_w28_componentRadiusRatio
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) = 24 / 23 ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hK_ne : (gw250114_gmSunOverC2_km : ℝ) ≠ 0 := by
    rw [gw250114_gmSunOverC2_km_cast]; norm_num
  have hred : gwmass_w28_binaryReducedMass
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) = 3864 / 235 := by
    unfold gwmass_w28_binaryReducedMass
    simp [gw250114_primary_mass, gw250114_secondary_mass]; norm_num
  have hrrat : ∀ m1 m2 : ℝ, m2 ≠ 0 →
      gwmass_w28_componentRadiusRatio m1 m2 = m1 / m2 ∧
      (gwmass_w28_componentRadiusRatio m1 m2) ^ 2 =
        gwmass_w7_componentHorizonArea_km2 m1 / gwmass_w7_componentHorizonArea_km2 m2 := by
    intro m1 m2 hm2
    unfold gwmass_w28_componentRadiusRatio gwmass_w7_componentSchwarzschildRadius_km
      gwmass_w7_componentHorizonArea_km2 schwarzschildHorizonArea schwarzschildRadius
    refine ⟨by field_simp [hm2, hK_ne], by field_simp [hm2, hK_ne, hpi_ne]⟩
  refine ⟨?_, hrrat, hred, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · intro m1 m2 hne
    unfold gwmass_w28_binaryReducedMass gwmass_w7_symmetricMassRatio
    field_simp [hne]
  · rw [hred, Set.mem_Icc]; constructor <;> norm_num
  · rw [(hrrat (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ)
      (by simp [gw250114_secondary_mass])).1]
    simp [gw250114_primary_mass, gw250114_secondary_mass]; norm_num

theorem gwmass_w28_component_area_difference_to_sum_ratio_and_relative_mass_uncertainties_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      gwmass_w16_componentAreaDifference_km2 m1 m2 /
        gwmass_w12_mergedNoLossArea_km2 m1 m2 =
        gwmass_w24_massAsymmetry m1 m2) ∧
    gwmass_w16_componentAreaDifference_km2
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) /
      (gwmass_w7_componentHorizonArea_km2 (gw250114_primary_mass.value : ℝ) +
        gwmass_w7_componentHorizonArea_km2 (gw250114_secondary_mass.value : ℝ)) =
      47 / 1105 ∧
    (47 / 1105 : ℝ) ∈ Set.Icc (42 / 1000 : ℝ) (43 / 1000) ∧
    (gw250114_primary_mass.uncertainty : ℝ) / (gw250114_primary_mass.value : ℝ) = 1 / 28 ∧
    (gw250114_secondary_mass.uncertainty : ℝ) / (gw250114_secondary_mass.value : ℝ) = 13 / 322 ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hK_ne : (gw250114_gmSunOverC2_km : ℝ) ≠ 0 := by
    rw [gw250114_gmSunOverC2_km_cast]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent,
    gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent⟩
  · intro m1 m2 hne
    unfold gwmass_w16_componentAreaDifference_km2 gwmass_w7_componentHorizonArea_km2
      gwmass_w12_mergedNoLossArea_km2 gwmass_w24_massAsymmetry
      schwarzschildHorizonArea schwarzschildRadius
    field_simp [hne, hpi_ne, hK_ne]
    ring
  · unfold gwmass_w16_componentAreaDifference_km2 gwmass_w7_componentHorizonArea_km2
      schwarzschildHorizonArea schwarzschildRadius
    simp only [gw250114_primary_mass, gw250114_secondary_mass]
    push_cast
    field_simp [hpi_ne, hK_ne]
    ring
  · rw [Set.mem_Icc]; constructor <;> norm_num
  · simp only [gw250114_primary_mass]; norm_num
  · simp only [gw250114_secondary_mass]; norm_num

theorem gwmass_w32_chirp_reduced_matches_derived :
    (∀ m1 m2 : ℝ, m1 + m2 ≠ 0 →
      gwmass_w20_chirpMassFifthPower m1 m2 =
        (m1 + m2) ^ 2 * (gwmass_w28_binaryReducedMass m1 m2) ^ 3 ∧
      gwmass_w28_binaryReducedMass m1 m2 / (m1 + m2) =
        gwmass_w7_symmetricMassRatio m1 m2) ∧
    gwmass_w20_chirpMassFifthPower
      (gw250114_primary_mass.value : ℝ) (gw250114_secondary_mass.value : ℝ) =
      2826880390656 / 146875 ∧
    (2826880390656 / 146875 : ℝ) ∈ Set.Icc (19246845 : ℝ) 19246846 ∧
    TestablePrediction.isConsistent (alpha := GW250114PrimaryMassTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114SecondaryMassTest) := by
  refine ⟨?_, ?_, ?_,
    gw250114PrimaryMassTest_consistent, gw250114SecondaryMassTest_consistent⟩
  · intro m1 m2 hne
    unfold gwmass_w20_chirpMassFifthPower gwmass_w28_binaryReducedMass
      gwmass_w7_symmetricMassRatio
    refine ⟨?_, ?_⟩
    · field_simp [hne]
    · field_simp [hne]
  · unfold gwmass_w20_chirpMassFifthPower
    simp [gw250114_primary_mass, gw250114_secondary_mass]; norm_num
  · rw [Set.mem_Icc]; constructor <;> norm_num

theorem gwmass_w32_radius_sum_matches_derived :
    (∀ m1 m2 : ℝ,
      gwmass_w7_componentSchwarzschildRadius_km m1 +
        gwmass_w7_componentSchwarzschildRadius_km m2 =
        gwmass_w7_componentSchwarzschildRadius_km (m1 + m2) ∧
      gwmass_w7_componentSchwarzschildRadius_km m1 -
        gwmass_w7_componentSchwarzschildRadius_km m2 =
        gwmass_w7_componentSchwarzschildRadius_km (m1 - m2)) ∧
    gwmass_w7_componentSchwarzschildRadius_km (gw250114_primary_mass.value : ℝ) +
      gwmass_w7_componentSchwarzschildRadius_km (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (1943 / 10 : ℝ) (1944 / 10) ∧
    gwmass_w7_componentSchwarzschildRadius_km (gw250114_primary_mass.value : ℝ) -
      gwmass_w7_componentSchwarzschildRadius_km (gw250114_secondary_mass.value : ℝ) ∈
      Set.Icc (41 / 10 : ℝ) (42 / 10) ∧
    TestablePrediction.isConsistent (alpha := GW250114InitialAreaTest) ∧
    TestablePrediction.isConsistent (alpha := GW250114FinalAreaTest) := by
  refine ⟨?_, ?_, ?_, gw250114InitialAreaTest_consistent, gw250114FinalAreaTest_consistent⟩
  · intro m1 m2
    unfold gwmass_w7_componentSchwarzschildRadius_km schwarzschildRadius
    exact ⟨by ring, by ring⟩
  · unfold gwmass_w7_componentSchwarzschildRadius_km schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · unfold gwmass_w7_componentSchwarzschildRadius_km schwarzschildRadius
    rw [gw250114_gmSunOverC2_km_cast]
    simp only [gw250114_primary_mass, gw250114_secondary_mass, Set.mem_Icc]
    push_cast; constructor <;> norm_num

assert_no_sorry gw250114_mass_box_area_matches_derived
assert_no_sorry gw250114_mass_hawking_floor_matches_derived
assert_no_sorry gwmass_w7_component_radii_and_bekenstein_area_matches_derived
assert_no_sorry gwmass_w7_kerr_spin_bound_and_mass_ratio_matches_derived
assert_no_sorry gwmass_w12_equal_mass_area_decomposition_and_excess_matches_derived
assert_no_sorry gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived
assert_no_sorry gwmass_w16_component_area_difference_and_ratio_matches_derived
assert_no_sorry gwmass_w16_radiative_area_deficit_and_entropy_gain_matches_derived
assert_no_sorry gwmass_w20_chirp_mass_fifth_power_and_reduced_horizon_area_matches_derived
assert_no_sorry gwmass_w20_kerr_spin_corridor_and_central_area_residual_matches_derived
assert_no_sorry gwmass_w24_mass_asymmetry_and_equal_mass_area_fraction_matches_derived
assert_no_sorry gwmass_w24_kerr_spin_area_reduction_and_remnant_margin_matches_derived
assert_no_sorry gwmass_w28_binary_reduced_mass_and_component_radius_ratio_matches_derived
assert_no_sorry gwmass_w28_component_area_difference_to_sum_ratio_and_relative_mass_uncertainties_matches_derived
assert_no_sorry gwmass_w32_chirp_reduced_matches_derived
assert_no_sorry gwmass_w32_radius_sum_matches_derived

assert_pure_kernel gw250114_area_sum_factored
assert_pure_kernel gw250114_gmSunOverC2_km_cast
assert_pure_kernel gw250114_initial_area_derived_pi_coefficient
assert_pure_kernel gw250114_initial_area_derived_bounds
assert_pure_kernel gw250114_initial_area_matches_derived
assert_pure_kernel gw250114_initial_area_within_band_on_mass_box
assert_pure_kernel gw250114_derived_initial_area_below_remnant_area
assert_pure_kernel gw250114_rival_primary_mass_exceeds_remnant_area
assert_pure_kernel gw250114_primary_mass_refutes_area_violating_band
assert_pure_kernel gw250114_area_violating_mass_theory_falsified
assert_pure_kernel gw250114PrimaryMassTest_consistent
assert_pure_kernel gw250114SecondaryMassTest_consistent
assert_pure_kernel gw250114_masses_dimensions
assert_pure_kernel gw250114_mass_box_area_matches_derived
assert_pure_kernel gw250114_mass_hawking_floor_matches_derived
assert_pure_kernel gwmass_w7_component_radii_and_bekenstein_area_matches_derived
assert_pure_kernel gwmass_w7_kerr_spin_bound_and_mass_ratio_matches_derived
assert_pure_kernel gwmass_w12_equal_mass_area_decomposition_and_excess_matches_derived
assert_pure_kernel gwmass_w12_zero_loss_merger_area_and_cross_term_gain_matches_derived
assert_pure_kernel gwmass_w16_component_area_difference_and_ratio_matches_derived
assert_pure_kernel gwmass_w16_radiative_area_deficit_and_entropy_gain_matches_derived
assert_pure_kernel gwmass_w20_chirp_mass_fifth_power_and_reduced_horizon_area_matches_derived
assert_pure_kernel gwmass_w20_kerr_spin_corridor_and_central_area_residual_matches_derived
assert_pure_kernel gwmass_w24_mass_asymmetry_and_equal_mass_area_fraction_matches_derived
assert_pure_kernel gwmass_w24_kerr_spin_area_reduction_and_remnant_margin_matches_derived
assert_pure_kernel gwmass_w28_binary_reduced_mass_and_component_radius_ratio_matches_derived
assert_pure_kernel gwmass_w28_component_area_difference_to_sum_ratio_and_relative_mass_uncertainties_matches_derived
assert_pure_kernel gwmass_w32_chirp_reduced_matches_derived
assert_pure_kernel gwmass_w32_radius_sum_matches_derived

end PhysProof
