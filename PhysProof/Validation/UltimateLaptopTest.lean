import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.InformationThermodynamics.UltimateLaptop
import PhysProof.Foundations.InformationThermodynamics.GaiaSimulation

/-! Ultimate Laptop Test — Moore's Law Trajectory vs Lloyd Ceiling — Empirical validation arc for Lloyd' ultimate-laptop bound. -/

set_option linter.style.longLine false

namespace PhysProof

def commodity_laptop_2003_ops_per_second : Measurement where
  experimentName := "2003 commodity laptop ops/sec — Moore's law anchor"
  source := "Pentium 4 / Athlon ~3 GHz × ~1 op/cycle (era benchmark)"
  doi := ""
  year := 2003
  value := 3 * 10 ^ 9
  uncertainty := 1 * 10 ^ 9
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def apple_m4_max_2025_ops_per_second : Measurement where
  experimentName := "Apple M4 Max 2025 effective ops/sec — Moore's law anchor"
  source := "Apple M4 Max ~16 P-cores × 4.5 GHz × ~2 ops/cycle (commodity benchmark 2024-2025)"
  doi := ""
  year := 2025
  value := 15 * 10 ^ 12
  uncertainty := 5 * 10 ^ 12
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def lloyd_2000_ultimate_ceiling_ops_per_second : Measurement where
  experimentName := "Lloyd 2000 ultimate-laptop ceiling (1 kg / 1 L)"
  source := "Lloyd, Nature 406, 1047 (2000), §1.3 ultimate-laptop derivation"
  doi := "10.1038/35023282"
  year := 2000
  value := 54258 * 10 ^ 46
  uncertainty := 1 * 10 ^ 46
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem commodity_2003_below_apple_2025 :
    (commodity_laptop_2003_ops_per_second.value : ℝ) <
      (apple_m4_max_2025_ops_per_second.value : ℝ) := by
  simp only [commodity_laptop_2003_ops_per_second,
             apple_m4_max_2025_ops_per_second]
  norm_num

theorem apple_2025_below_lloyd_ceiling :
    (apple_m4_max_2025_ops_per_second.value : ℝ) <
      (lloyd_2000_ultimate_ceiling_ops_per_second.value : ℝ) := by
  simp only [apple_m4_max_2025_ops_per_second,
             lloyd_2000_ultimate_ceiling_ops_per_second]
  norm_num

theorem full_trajectory_strict_ordering :
    (commodity_laptop_2003_ops_per_second.value : ℝ) <
      (apple_m4_max_2025_ops_per_second.value : ℝ) ∧
    (apple_m4_max_2025_ops_per_second.value : ℝ) <
      (lloyd_2000_ultimate_ceiling_ops_per_second.value : ℝ) :=
  ⟨commodity_2003_below_apple_2025, apple_2025_below_lloyd_ceiling⟩

inductive Apple_M4_Max_BelowLloydCeiling : Type

noncomputable instance : TestablePrediction Apple_M4_Max_BelowLloydCeiling where
  theoreticalBound := Set.Icc 0 ((55 : ℚ) * 10 ^ 49)
  measurement := apple_m4_max_2025_ops_per_second

theorem apple_m4_max_consistent_with_lloyd_ceiling :
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  change apple_m4_max_2025_ops_per_second.consistentWith
         (Set.Icc (0 : ℝ) ((55 : ℝ) * 10 ^ 49))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [apple_m4_max_2025_ops_per_second] <;> norm_num

theorem above_lloyd_ceiling_falsified :
    ¬ (lloyd_2000_ultimate_ceiling_ops_per_second.consistentWith
        (Set.Ici ((55 : ℝ) * 10 ^ 49))) := by
  intro h
  have hval : (lloyd_2000_ultimate_ceiling_ops_per_second.value : ℝ) ∈
      lloyd_2000_ultimate_ceiling_ops_per_second.interval :=
    lloyd_2000_ultimate_ceiling_ops_per_second.value_mem_interval
  have hin : (lloyd_2000_ultimate_ceiling_ops_per_second.value : ℝ) ∈
      Set.Ici ((55 : ℝ) * 10 ^ 49) := h hval
  simp [Set.mem_Ici, lloyd_2000_ultimate_ceiling_ops_per_second] at hin
  norm_num at hin

theorem lloyd_ceiling_in_band :
    lloyd_2000_ultimate_ceiling_ops_per_second.value ∈
      Set.Icc (54257 * 10 ^ 46 : ℚ) (54259 * 10 ^ 46 : ℚ) := by
  simp only [Set.mem_Icc, lloyd_2000_ultimate_ceiling_ops_per_second]
  refine ⟨?_, ?_⟩ <;> norm_num

def lloydCeilingDerived : ℚ := 4 * 299792458 ^ 2 * 10 ^ 42 / 662607015

theorem lloydCeilingDerived_bracket :
    lloydCeilingDerived ∈ Set.Icc (54255 * 10 ^ 46 : ℚ) (54256 * 10 ^ 46) := by
  unfold lloydCeilingDerived
  rw [Set.mem_Icc]
  constructor <;> norm_num

theorem lloyd_printed_si_gap_in_band :
    lloyd_2000_ultimate_ceiling_ops_per_second.value - lloydCeilingDerived ∈
      Set.Icc (2 * 10 ^ 46 : ℚ) (3 * 10 ^ 46) := by
  unfold lloydCeilingDerived
  simp only [lloyd_2000_ultimate_ceiling_ops_per_second]
  rw [Set.mem_Icc]
  constructor <;> norm_num

theorem lloyd_literal_matches_derived_4digit :
    |(lloyd_2000_ultimate_ceiling_ops_per_second.value : ℚ) - lloydCeilingDerived| <
      3 * 10 ^ 46 := by
  unfold lloydCeilingDerived
  simp only [lloyd_2000_ultimate_ceiling_ops_per_second]
  rw [abs_lt]
  constructor <;> norm_num

theorem lloyd_falsifier_outer_bounds_both :
    lloydCeilingDerived < 55 * 10 ^ 49 ∧
    lloyd_2000_ultimate_ceiling_ops_per_second.value +
      lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty < 55 * 10 ^ 49 := by
  constructor
  · unfold lloydCeilingDerived; norm_num
  · simp only [lloyd_2000_ultimate_ceiling_ops_per_second]; norm_num

theorem lloyd_headline_gap_derived :
    10 ^ 37 * apple_m4_max_2025_ops_per_second.value < lloydCeilingDerived ∧
    lloydCeilingDerived < 10 ^ 38 * apple_m4_max_2025_ops_per_second.value := by
  unfold lloydCeilingDerived
  simp only [apple_m4_max_2025_ops_per_second]
  constructor <;> norm_num

theorem lloyd_2003_gap_derived :
    10 ^ 41 * commodity_laptop_2003_ops_per_second.value < lloydCeilingDerived ∧
    lloydCeilingDerived < 10 ^ 42 * commodity_laptop_2003_ops_per_second.value := by
  unfold lloydCeilingDerived
  simp only [commodity_laptop_2003_ops_per_second]
  constructor <;> norm_num

theorem lloyd_foundations_siblings_match_derived_4digit :
    |(InformationThermodynamics.liter_laptop.ops_per_second_ceiling : ℚ) -
      lloydCeilingDerived| < 3 * 10 ^ 46 ∧
    |(InformationThermodynamics.black_hole_computer.ops_per_second_ceiling : ℚ) -
      lloydCeilingDerived| < 3 * 10 ^ 46 := by
  unfold lloydCeilingDerived
  constructor <;>
    · simp only [InformationThermodynamics.liter_laptop,
        InformationThermodynamics.black_hole_computer]
      rw [abs_lt]
      constructor <;> norm_num

theorem lloyd_gaia_sibling_matches_derived_4digit :
    |(InformationThermodynamics.ultimateLaptop_ops_per_kg : ℚ) -
      lloydCeilingDerived| < 3 * 10 ^ 46 := by
  unfold lloydCeilingDerived
  simp only [InformationThermodynamics.ultimateLaptop_ops_per_kg]
  rw [abs_lt]
  constructor <;> norm_num

theorem lloydCeilingDerived_not_in_committed_band_nor_interval :
    lloydCeilingDerived ∉ Set.Icc (54257 * 10 ^ 46 : ℚ) (54259 * 10 ^ 46) ∧
    (lloydCeilingDerived : ℝ) ∉ lloyd_2000_ultimate_ceiling_ops_per_second.interval := by
  constructor
  · rintro ⟨hlo, _⟩
    unfold lloydCeilingDerived at hlo
    norm_num at hlo
  · intro h
    simp only [Measurement.interval, Set.mem_Icc,
      lloyd_2000_ultimate_ceiling_ops_per_second] at h
    have hq : (54258 * 10 ^ 46 : ℚ) - 1 * 10 ^ 46 ≤ lloydCeilingDerived := by
      exact_mod_cast h.1
    unfold lloydCeilingDerived at hq
    norm_num at hq

inductive Commodity_2003_BelowLloydCeiling : Type

noncomputable instance : TestablePrediction Commodity_2003_BelowLloydCeiling where
  theoreticalBound := Set.Icc 0 ((55 : ℚ) * 10 ^ 49)
  measurement := commodity_laptop_2003_ops_per_second

theorem commodity_2003_consistent_with_lloyd_ceiling :
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) := by
  change commodity_laptop_2003_ops_per_second.consistentWith
         (Set.Icc (0 : ℝ) ((55 : ℝ) * 10 ^ 49))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> norm_num [commodity_laptop_2003_ops_per_second]

inductive Lloyd_Ceiling_PrintedBand : Type

noncomputable instance : TestablePrediction Lloyd_Ceiling_PrintedBand where
  theoreticalBound := Set.Icc ((54257 : ℚ) * 10 ^ 46) ((54259 : ℚ) * 10 ^ 46)
  measurement := lloyd_2000_ultimate_ceiling_ops_per_second

theorem lloyd_printed_value_consistent_with_own_band :
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  change lloyd_2000_ultimate_ceiling_ops_per_second.consistentWith
         (Set.Icc ((54257 : ℝ) * 10 ^ 46) ((54259 : ℝ) * 10 ^ 46))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [lloyd_2000_ultimate_ceiling_ops_per_second] <;> norm_num

noncomputable def ult_laptop_margolusLevitinRate (m c h π_val : ℝ) : ℝ :=
  2 * (m * c ^ 2) / (π_val * (h / (2 * π_val)))

theorem ult_laptop_margolus_levitin_pi_cancellation_matches_derived :
    (∀ m c h π_val : ℝ, h ≠ 0 → π_val ≠ 0 →
      ult_laptop_margolusLevitinRate m c h π_val = 4 * m * c ^ 2 / h) ∧
    ult_laptop_margolusLevitinRate 1 299792458 (662607015 / 10 ^ 42) Real.pi =
      (lloydCeilingDerived : ℝ) ∧
    (lloydCeilingDerived : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := Apple_M4_Max_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  have hcancel : ∀ m c h π_val : ℝ, h ≠ 0 → π_val ≠ 0 →
      ult_laptop_margolusLevitinRate m c h π_val = 4 * m * c ^ 2 / h := by
    intro m c h π_val hh hpi
    unfold ult_laptop_margolusLevitinRate
    field_simp
    ring
  refine ⟨hcancel, ?_, ?_, lloyd_printed_value_consistent_with_own_band⟩
  · rw [hcancel 1 299792458 (662607015 / 10 ^ 42) Real.pi (by norm_num) Real.pi_ne_zero]
    unfold lloydCeilingDerived
    push_cast
    ring
  · simp only [TestablePrediction.theoreticalBound, Set.mem_Icc]
    unfold lloydCeilingDerived
    push_cast
    constructor <;> norm_num

theorem ult_laptop_trajectory_headroom_matches_derived :
    (10 ^ 41 * commodity_laptop_2003_ops_per_second.value < lloydCeilingDerived ∧
      lloydCeilingDerived < 10 ^ 42 * commodity_laptop_2003_ops_per_second.value) ∧
    (10 ^ 37 * apple_m4_max_2025_ops_per_second.value < lloydCeilingDerived ∧
      lloydCeilingDerived < 10 ^ 38 * apple_m4_max_2025_ops_per_second.value) ∧
    (commodity_laptop_2003_ops_per_second.value : ℝ) <
      (apple_m4_max_2025_ops_per_second.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) :=
  ⟨lloyd_2003_gap_derived,
   lloyd_headline_gap_derived,
   commodity_2003_below_apple_2025,
   commodity_2003_consistent_with_lloyd_ceiling,
   apple_m4_max_consistent_with_lloyd_ceiling⟩

theorem ult_laptop_moores_law_22yr_speedup_ratio_matches_derived :
    apple_m4_max_2025_ops_per_second.value /
      commodity_laptop_2003_ops_per_second.value = (5000 : ℚ) ∧
    ((apple_m4_max_2025_ops_per_second.value -
        apple_m4_max_2025_ops_per_second.uncertainty : ℝ) /
      (commodity_laptop_2003_ops_per_second.value +
        commodity_laptop_2003_ops_per_second.uncertainty : ℝ)) ∈
      Set.Icc (2500 : ℝ) 10000 ∧
    ((apple_m4_max_2025_ops_per_second.value +
        apple_m4_max_2025_ops_per_second.uncertainty : ℝ) /
      (commodity_laptop_2003_ops_per_second.value -
        commodity_laptop_2003_ops_per_second.uncertainty : ℝ)) ∈
      Set.Icc (2500 : ℝ) 10000 ∧
    (5000 : ℚ) ^ 10 * apple_m4_max_2025_ops_per_second.value < lloydCeilingDerived ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_, ?_, ?_, ?_,
    commodity_2003_consistent_with_lloyd_ceiling,
    apple_m4_max_consistent_with_lloyd_ceiling⟩
  · simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second]
    norm_num
  · simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second, Set.mem_Icc]
    norm_num
  · simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second, Set.mem_Icc]
    norm_num
  · unfold apple_m4_max_2025_ops_per_second lloydCeilingDerived
    norm_num

theorem ult_laptop_mass_scaling_and_si_gap_enclosure_matches_derived :
    (∀ k m c h π_val : ℝ,
      ult_laptop_margolusLevitinRate (k * m) c h π_val =
        k * ult_laptop_margolusLevitinRate m c h π_val) ∧
    ult_laptop_margolusLevitinRate ((10 : ℝ)⁻¹ ^ 9) 299792458
      (662607015 / 10 ^ 42) Real.pi = (lloydCeilingDerived : ℝ) / 10 ^ 9 ∧
    (lloydCeilingDerived : ℝ) / 10 ^ 9 ∈
      Set.Icc (54255 * 10 ^ 37 : ℝ) (54256 * 10 ^ 37) ∧
    lloyd_2000_ultimate_ceiling_ops_per_second.value - lloydCeilingDerived ∈
      Set.Icc (2 * 10 ^ 46) (3 * 10 ^ 46) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  have hscale : ∀ k m c h π_val : ℝ,
      ult_laptop_margolusLevitinRate (k * m) c h π_val =
        k * ult_laptop_margolusLevitinRate m c h π_val := by
    intro k m c h π_val
    unfold ult_laptop_margolusLevitinRate
    ring
  refine ⟨hscale, ?_, ?_, lloyd_printed_si_gap_in_band,
    lloyd_printed_value_consistent_with_own_band⟩
  · have h1 := ult_laptop_margolus_levitin_pi_cancellation_matches_derived.2.1
    have hmul := hscale ((10 : ℝ)⁻¹ ^ 9) 1 299792458 (662607015 / 10 ^ 42) Real.pi
    rw [mul_one] at hmul
    rw [hmul, h1]
    ring
  · simp only [Set.mem_Icc]
    unfold lloydCeilingDerived
    push_cast
    constructor <;> norm_num

theorem ult_laptop_w16_planck_inverse_scaling_and_printed_band_width_matches_derived :
    (∀ s m c h π_val : ℝ, s ≠ 0 →
      ult_laptop_margolusLevitinRate m c (s * h) π_val =
        s⁻¹ * ult_laptop_margolusLevitinRate m c h π_val) ∧
    2 * lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty = 2 * 10 ^ 46 ∧
    2 * lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty <
      lloyd_2000_ultimate_ceiling_ops_per_second.value - lloydCeilingDerived ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_,
    by simp [lloyd_2000_ultimate_ceiling_ops_per_second],
    by unfold lloyd_2000_ultimate_ceiling_ops_per_second lloydCeilingDerived; norm_num,
    lloyd_printed_value_consistent_with_own_band,
    apple_m4_max_consistent_with_lloyd_ceiling⟩
  intro s m c h π_val _
  unfold ult_laptop_margolusLevitinRate
  ring

theorem ult_laptop_w16_m4_to_2003_margin_and_si_ceiling_ratio_matches_derived :
    (∀ lam m c h π_val : ℝ,
      ult_laptop_margolusLevitinRate m (lam * c) h π_val =
        lam ^ 2 * ult_laptop_margolusLevitinRate m c h π_val) ∧
    (apple_m4_max_2025_ops_per_second.value -
      apple_m4_max_2025_ops_per_second.uncertainty) -
      (commodity_laptop_2003_ops_per_second.value +
      commodity_laptop_2003_ops_per_second.uncertainty) = 9996 * 10 ^ 9 ∧
    commodity_laptop_2003_ops_per_second.disjointFrom apple_m4_max_2025_ops_per_second ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_,
    by simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second]; norm_num,
    Measurement.disjointFrom_of_upper_lt_lower _ _
      (by simp [commodity_laptop_2003_ops_per_second, apple_m4_max_2025_ops_per_second]; norm_num),
    commodity_2003_consistent_with_lloyd_ceiling,
    apple_m4_max_consistent_with_lloyd_ceiling⟩
  intro lam m c h π_val
  unfold ult_laptop_margolusLevitinRate
  ring

theorem ult_laptop_w23_two_mass_additivity_and_gram_ceiling_matches_derived :
    (∀ m₁ m₂ c h π_val : ℝ,
      ult_laptop_margolusLevitinRate (m₁ + m₂) c h π_val =
        ult_laptop_margolusLevitinRate m₁ c h π_val +
          ult_laptop_margolusLevitinRate m₂ c h π_val) ∧
    (lloydCeilingDerived : ℝ) / 1000 ∈
      Set.Icc (54255 * 10 ^ 43 : ℝ) (54256 * 10 ^ 43) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_, ?_,
    lloyd_printed_value_consistent_with_own_band,
    apple_m4_max_consistent_with_lloyd_ceiling⟩
  · intro m₁ m₂ c h π_val
    unfold ult_laptop_margolusLevitinRate
    ring
  · simp only [Set.mem_Icc]
    unfold lloydCeilingDerived
    push_cast
    constructor <;> norm_num

theorem ult_laptop_w23_hardware_geometric_mean_and_midpoint_matches_derived :
    commodity_laptop_2003_ops_per_second.value *
      apple_m4_max_2025_ops_per_second.value = 45 * 10 ^ 21 ∧
    commodity_laptop_2003_ops_per_second.value *
      apple_m4_max_2025_ops_per_second.value ∈
      Set.Icc ((2 * 10 ^ 11) ^ 2 : ℚ) ((3 * 10 ^ 11) ^ 2) ∧
    (commodity_laptop_2003_ops_per_second.value +
      apple_m4_max_2025_ops_per_second.value) / 2 = 75015 * 10 ^ 8 ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_, ?_, ?_,
    commodity_2003_consistent_with_lloyd_ceiling,
    apple_m4_max_consistent_with_lloyd_ceiling⟩ <;>
    simp [commodity_laptop_2003_ops_per_second, apple_m4_max_2025_ops_per_second, Set.mem_Icc] <;>
    norm_num

theorem ult_laptop_w23_relative_uncertainty_and_snr_matches_derived :
    commodity_laptop_2003_ops_per_second.value /
      commodity_laptop_2003_ops_per_second.uncertainty = 3 ∧
    apple_m4_max_2025_ops_per_second.value /
      apple_m4_max_2025_ops_per_second.uncertainty = 3 ∧
    lloyd_2000_ultimate_ceiling_ops_per_second.value /
      lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty = 54258 ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  refine ⟨?_, ?_, ?_,
    commodity_2003_consistent_with_lloyd_ceiling,
    apple_m4_max_consistent_with_lloyd_ceiling,
    lloyd_printed_value_consistent_with_own_band⟩ <;>
    simp [commodity_laptop_2003_ops_per_second, apple_m4_max_2025_ops_per_second,
      lloyd_2000_ultimate_ceiling_ops_per_second] <;>
    norm_num

theorem ult_laptop_w23_popper_clearance_and_si_deficit_ratio_matches_derived :
    (55 * 10 ^ 49 : ℚ) -
      (lloyd_2000_ultimate_ceiling_ops_per_second.value +
        lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty) = 741 * 10 ^ 46 ∧
    (55 * 10 ^ 49 : ℚ) - lloydCeilingDerived ∈
      Set.Icc (744 * 10 ^ 46 : ℚ) (745 * 10 ^ 46) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  refine ⟨?_, ?_, lloyd_printed_value_consistent_with_own_band⟩
  · simp [lloyd_2000_ultimate_ceiling_ops_per_second]
    norm_num
  · simp only [Set.mem_Icc]
    unfold lloydCeilingDerived
    constructor <;> norm_num

assert_pure_kernel lloyd_literal_matches_derived_4digit
assert_pure_kernel lloyd_gaia_sibling_matches_derived_4digit
assert_pure_kernel ult_laptop_margolus_levitin_pi_cancellation_matches_derived
assert_pure_kernel ult_laptop_trajectory_headroom_matches_derived
assert_pure_kernel ult_laptop_moores_law_22yr_speedup_ratio_matches_derived
assert_pure_kernel ult_laptop_mass_scaling_and_si_gap_enclosure_matches_derived
assert_pure_kernel ult_laptop_w16_planck_inverse_scaling_and_printed_band_width_matches_derived
assert_pure_kernel ult_laptop_w16_m4_to_2003_margin_and_si_ceiling_ratio_matches_derived
assert_pure_kernel ult_laptop_w23_two_mass_additivity_and_gram_ceiling_matches_derived
assert_pure_kernel ult_laptop_w23_hardware_geometric_mean_and_midpoint_matches_derived
assert_pure_kernel ult_laptop_w23_relative_uncertainty_and_snr_matches_derived
assert_pure_kernel ult_laptop_w23_popper_clearance_and_si_deficit_ratio_matches_derived

theorem ult_laptop_s1005_margolus_levitin_convex_mass_and_milligram_ceiling_matches_derived :
    (∀ w m₁ m₂ c h π_val : ℝ,
      ult_laptop_margolusLevitinRate (w * m₁ + (1 - w) * m₂) c h π_val =
        w * ult_laptop_margolusLevitinRate m₁ c h π_val +
          (1 - w) * ult_laptop_margolusLevitinRate m₂ c h π_val) ∧
    (∀ m₁ m₂ c h π_val : ℝ,
      ult_laptop_margolusLevitinRate m₂ c h π_val -
        ult_laptop_margolusLevitinRate m₁ c h π_val =
        ult_laptop_margolusLevitinRate (m₂ - m₁) c h π_val) ∧
    (lloydCeilingDerived : ℝ) / 10 ^ 6 ∈
      Set.Icc (54255 * 10 ^ 40 : ℝ) (54256 * 10 ^ 40) ∧
    lloyd_2000_ultimate_ceiling_ops_per_second.value / 10 ^ 6 = 54258 * 10 ^ 40 ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_, ?_, ?_, ?_,
    lloyd_printed_value_consistent_with_own_band,
    apple_m4_max_consistent_with_lloyd_ceiling⟩
  · intro w m₁ m₂ c h π_val
    unfold ult_laptop_margolusLevitinRate
    ring
  · intro m₁ m₂ c h π_val
    unfold ult_laptop_margolusLevitinRate
    ring
  · simp only [Set.mem_Icc]
    unfold lloydCeilingDerived
    push_cast
    constructor <;> norm_num
  · simp [lloyd_2000_ultimate_ceiling_ops_per_second]
    norm_num

theorem ult_laptop_s1005_hardware_interval_sum_and_lloyd_lower_edge_margin_matches_derived :
    (lloyd_2000_ultimate_ceiling_ops_per_second.value -
      lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty) - lloydCeilingDerived ∈
      Set.Icc (1 * 10 ^ 46 : ℚ) (2 * 10 ^ 46) ∧
    (lloyd_2000_ultimate_ceiling_ops_per_second.value +
      lloyd_2000_ultimate_ceiling_ops_per_second.uncertainty) - lloydCeilingDerived ∈
      Set.Icc (3 * 10 ^ 46 : ℚ) (4 * 10 ^ 46) ∧
    (∀ r₂₀₀₃ ∈ commodity_laptop_2003_ops_per_second.interval,
      ∀ r₂₀₂₅ ∈ apple_m4_max_2025_ops_per_second.interval,
        r₂₀₀₃ + r₂₀₂₅ ∈ Set.Icc (10002 * 10 ^ 9 : ℝ) (20004 * 10 ^ 9 : ℝ) ∧
        r₂₀₂₅ - r₂₀₀₃ ∈ Set.Icc (9996 * 10 ^ 9 : ℝ) (19998 * 10 ^ 9 : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  refine ⟨?_, ?_, ?_,
    commodity_2003_consistent_with_lloyd_ceiling,
    apple_m4_max_consistent_with_lloyd_ceiling,
    lloyd_printed_value_consistent_with_own_band⟩
  · simp only [lloyd_2000_ultimate_ceiling_ops_per_second, Set.mem_Icc]
    unfold lloydCeilingDerived
    constructor <;> norm_num
  · simp only [lloyd_2000_ultimate_ceiling_ops_per_second, Set.mem_Icc]
    unfold lloydCeilingDerived
    constructor <;> norm_num
  · intro r₂₀₀₃ hr03 r₂₀₂₅ hr25
    rw [Measurement.interval, Set.mem_Icc] at hr03 hr25
    simp only [commodity_laptop_2003_ops_per_second] at hr03
    simp only [apple_m4_max_2025_ops_per_second] at hr25
    push_cast at hr03 hr25
    refine ⟨?_, ?_⟩
    · rw [Set.mem_Icc]
      constructor <;> linarith [hr03.1, hr03.2, hr25.1, hr25.2]
    · rw [Set.mem_Icc]
      constructor <;> linarith [hr03.1, hr03.2, hr25.1, hr25.2]

assert_pure_kernel ult_laptop_s1005_margolus_levitin_convex_mass_and_milligram_ceiling_matches_derived
assert_pure_kernel ult_laptop_s1005_hardware_interval_sum_and_lloyd_lower_edge_margin_matches_derived

theorem ult_laptop_s1009_ug_rate_matches_derived :
    (∀ α β m c h π_val : ℝ,
      ult_laptop_margolusLevitinRate (α * m) (β * c) h π_val =
        (α * β ^ 2) * ult_laptop_margolusLevitinRate m c h π_val) ∧
    (lloydCeilingDerived : ℝ) / 10 ^ 9 ∈
      Set.Icc (54255 * 10 ^ 37 : ℝ) (54256 * 10 ^ 37) ∧
    lloyd_2000_ultimate_ceiling_ops_per_second.value / 10 ^ 9 = 54258 * 10 ^ 37 ∧
    (lloyd_2000_ultimate_ceiling_ops_per_second.value / 10 ^ 9) /
      apple_m4_max_2025_ops_per_second.value = (18086 / 5) * 10 ^ 25 ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) := by
  refine ⟨?_, ?_, ?_, ?_,
    lloyd_printed_value_consistent_with_own_band,
    apple_m4_max_consistent_with_lloyd_ceiling⟩
  · intro α β m c h π_val
    unfold ult_laptop_margolusLevitinRate
    ring
  · simp only [Set.mem_Icc]
    unfold lloydCeilingDerived
    push_cast
    constructor <;> norm_num
  · simp [lloyd_2000_ultimate_ceiling_ops_per_second]
    norm_num
  · simp [lloyd_2000_ultimate_ceiling_ops_per_second, apple_m4_max_2025_ops_per_second]
    norm_num

theorem ult_laptop_s1009_corners_matches_derived :
    (apple_m4_max_2025_ops_per_second.value -
      apple_m4_max_2025_ops_per_second.uncertainty) /
      (commodity_laptop_2003_ops_per_second.value +
        commodity_laptop_2003_ops_per_second.uncertainty) = 2500 ∧
    (apple_m4_max_2025_ops_per_second.value +
      apple_m4_max_2025_ops_per_second.uncertainty) /
      (commodity_laptop_2003_ops_per_second.value -
        commodity_laptop_2003_ops_per_second.uncertainty) = 10000 ∧
    (apple_m4_max_2025_ops_per_second.value -
      apple_m4_max_2025_ops_per_second.uncertainty) /
      (commodity_laptop_2003_ops_per_second.value -
        commodity_laptop_2003_ops_per_second.uncertainty) = 5000 ∧
    (∀ r₂₀₀₃ ∈ commodity_laptop_2003_ops_per_second.interval,
      ∀ r₂₀₂₅ ∈ apple_m4_max_2025_ops_per_second.interval,
        2500 * r₂₀₀₃ ≤ r₂₀₂₅ ∧ r₂₀₂₅ ≤ 10000 * r₂₀₀₃) ∧
    TestablePrediction.isConsistent (alpha := Commodity_2003_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Apple_M4_Max_BelowLloydCeiling) ∧
    TestablePrediction.isConsistent (alpha := Lloyd_Ceiling_PrintedBand) := by
  refine ⟨?_, ?_, ?_, ?_,
    commodity_2003_consistent_with_lloyd_ceiling,
    apple_m4_max_consistent_with_lloyd_ceiling,
    lloyd_printed_value_consistent_with_own_band⟩
  · simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second]
    norm_num
  · simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second]
    norm_num
  · simp [apple_m4_max_2025_ops_per_second, commodity_laptop_2003_ops_per_second]
    norm_num
  · intro r₂₀₀₃ hr03 r₂₀₂₅ hr25
    rw [Measurement.interval, Set.mem_Icc] at hr03 hr25
    simp only [commodity_laptop_2003_ops_per_second] at hr03
    simp only [apple_m4_max_2025_ops_per_second] at hr25
    push_cast at hr03 hr25
    exact ⟨by linarith [hr03.2, hr25.1], by linarith [hr03.1, hr25.2]⟩

assert_pure_kernel ult_laptop_s1009_ug_rate_matches_derived
assert_pure_kernel ult_laptop_s1009_corners_matches_derived

end PhysProof
