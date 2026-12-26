import PhysProof.Validation.LandauerLadderTest
import PhysProof.Validation.EmpiricalDischarge
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Landauer Erasure Validation — Joule floors, the floor for incomplete erasure and a made-up sub-Landauer claim, against the full-erasure work printed by Jun (2014). -/

set_option linter.style.longLine false
namespace PhysProof

def sub_landauer_mutant : Measurement where
  experimentName := "sub-Landauer MUTANT (docstring example 0.5 ± 0.05, deliberately hypothetical)"
  source := "Falsifier — hypothetical sub-Landauer complete-erasure claim (kernelizes the LandauerJun2014AsymptoticTest band)"
  doi := ""
  year := 2026
  value := 1/2
  uncertainty := 5/100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem sub_landauer_claim_falsified :
    ¬ sub_landauer_mutant.consistentWith
        (TestablePrediction.theoreticalBound (alpha := LandauerJun2014AsymptoticTest)) := by
  intro h
  change sub_landauer_mutant.consistentWith (Set.Icc (957 / 1000 : ℝ) 3) at h
  obtain ⟨h1, -⟩ := (Measurement.consistentWith_Icc_iff _ _ _).mp h
  simp only [sub_landauer_mutant] at h1
  push_cast at h1
  linarith

def landauerCompatible (q : ℚ) : Prop := 9/10 ≤ q ∧ q < 3/2

def junLandauerDischarge : EmpiricalDischarge landauerCompatible where
  lo := 9/10
  hi := 6/5
  derivation := fun _ hlo hhi => ⟨hlo, by linarith⟩
  refutable := ⟨0, by unfold landauerCompatible; norm_num⟩
  notTheWindow := ⟨7/5, Or.inr (by norm_num), by unfold landauerCompatible; norm_num⟩
  datum := landauer_jun2014_asymptotic
  cited := by unfold landauer_jun2014_asymptotic; simp
  resolved := by unfold landauer_jun2014_asymptotic; norm_num
  evidence := by unfold Measurement.withinBandQ landauer_jun2014_asymptotic; norm_num
  slackFactor := 4
  discriminating := by unfold landauer_jun2014_asymptotic; norm_num

theorem jun_is_landauer_compatible : landauerCompatible landauer_jun2014_asymptotic.value :=
  junLandauerDischarge.discharge

example : (9/10 : ℚ) ≤ landauer_jun2014_asymptotic.value ∧ landauer_jun2014_asymptotic.value < 3/2 :=
  jun_is_landauer_compatible

def landauer_w5_normalizedHeat (q_kT ln2_approx : ℚ) : ℚ :=
  q_kT / ln2_approx

noncomputable def landauer_w5_jouleFloor (kB T : ℝ) : ℝ :=
  kB * T * Real.log 2

theorem landauer_w5_jun_encoding_and_discharge_matches_derived :
    landauerCompatible landauer_jun2014_asymptotic.value ∧
    landauer_jun2014_asymptotic.withinBandQ 1 (9 / 10) (6 / 5) ∧
    (landauer_jun2014_asymptotic.value : ℝ) ∈ landauer_jun2014_asymptotic.interval ∧
    (landauer_jun2014_asymptotic.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := LandauerJun2014AsymptoticTest) ∧
    ((71 / 100 : ℝ) / Real.log 2 ∈ Set.Icc (102 / 100 : ℝ) (103 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog_pos : (0 : ℝ) < Real.log 2 := by linarith
  refine ⟨jun_is_landauer_compatible,
          junLandauerDischarge.evidence,
          ?_, ?_, ?_,
          landauerJun2014AsymptoticTest_consistent⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [landauer_jun2014_asymptotic]
    push_cast
    constructor <;> norm_num
  · change (landauer_jun2014_asymptotic.value : ℝ) ∈ Set.Icc (957 / 1000 : ℝ) 3
    rw [Set.mem_Icc]
    simp only [landauer_jun2014_asymptotic]
    push_cast; constructor <;> norm_num
  · rw [Set.mem_Icc]
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hlog_pos]
      linarith
    · rw [div_le_iff₀ hlog_pos]
      linarith

theorem landauer_w5_room_temp_joule_bound_matches_derived :
    (∀ kB T q : ℝ, 0 < kB → 0 < T →
      0 < landauer_w5_jouleFloor kB T ∧
      (q * landauer_w5_jouleFloor kB T) / landauer_w5_jouleFloor kB T = q) ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) 295 ∈
      Set.Icc (282 / 10 ^ 23 : ℝ) (283 / 10 ^ 23) ∧
    (landauer_jun2014_asymptotic.value : ℝ) *
        landauer_w5_jouleFloor (1380649 / 10 ^ 29) 295 /
        landauer_w5_jouleFloor (1380649 / 10 ^ 29) 295 ∈
      landauer_jun2014_asymptotic.interval ∧
    (sub_landauer_mutant.value : ℝ) ∉
      TestablePrediction.theoreticalBound (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hlog_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hfloor_pos : 0 < landauer_w5_jouleFloor (1380649 / 10 ^ 29) 295 := by
    unfold landauer_w5_jouleFloor
    positivity
  have hfloor_ne : landauer_w5_jouleFloor (1380649 / 10 ^ 29) 295 ≠ 0 :=
    ne_of_gt hfloor_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro kB T q hkB hT
    have hf : 0 < landauer_w5_jouleFloor kB T := by
      unfold landauer_w5_jouleFloor
      positivity
    exact ⟨hf, mul_div_cancel_right₀ q (ne_of_gt hf)⟩
  · rw [Set.mem_Icc]
    unfold landauer_w5_jouleFloor
    refine ⟨by linarith, by linarith⟩
  · rw [mul_div_cancel_right₀ _ hfloor_ne, Measurement.interval, Set.mem_Icc]
    simp only [landauer_jun2014_asymptotic]
    push_cast
    constructor <;> norm_num
  · change (sub_landauer_mutant.value : ℝ) ∉ Set.Icc (957 / 1000 : ℝ) 3
    rw [Set.mem_Icc]
    simp only [sub_landauer_mutant]
    intro h
    push_cast at h
    linarith [h.1]

example : landauerCompatible landauer_jun2014_asymptotic.value :=
  landauer_w5_jun_encoding_and_discharge_matches_derived.1

noncomputable def landauer_w6_generalizedFloorKT (r : ℝ) : ℝ :=
  Real.log 2 + r * Real.log r + (1 - r) * Real.log (1 - r)

theorem landauer_w6_incomplete_erasure_entropy_and_bound_rule_matches_derived :
    landauer_w6_generalizedFloorKT (1 / 2) = 0 ∧
    landauer_w6_generalizedFloorKT 1 = Real.log 2 ∧
    landauer_w6_generalizedFloorKT 1 / Real.log 2 = 1 ∧
    TestablePrediction.theoreticalBound (alpha := LandauerJun2014AsymptoticTest) =
      Set.Icc (1 - (landauer_jun2014_asymptotic.uncertainty : ℝ)) 3 ∧
    landauer_w6_generalizedFloorKT 1 / Real.log 2 ∈ landauer_jun2014_asymptotic.interval := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have h_half : landauer_w6_generalizedFloorKT (1 / 2) = 0 := by
    unfold landauer_w6_generalizedFloorKT
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
    rw [h12, one_div, Real.log_inv]
    ring
  have h_one : landauer_w6_generalizedFloorKT 1 = Real.log 2 := by
    unfold landauer_w6_generalizedFloorKT
    simp
  have h_norm : landauer_w6_generalizedFloorKT 1 / Real.log 2 = 1 := by
    rw [h_one, div_self hlog2_ne]
  refine ⟨h_half, h_one, h_norm, landauer_jun2014_band_lower_edge_matches_derived, ?_⟩
  rw [h_norm, Measurement.interval, Set.mem_Icc]
  simp only [landauer_jun2014_asymptotic]
  push_cast
  constructor <;> norm_num

theorem landauer_w6_nbit_scaling_matches_derived :
    (∀ kB T n : ℝ,
      n * landauer_w5_jouleFloor kB T = landauer_w5_jouleFloor kB (n * T)) ∧
    ¬ sub_landauer_mutant.consistentWith
        (TestablePrediction.theoreticalBound (alpha := LandauerJun2014AsymptoticTest)) := by
  refine ⟨?_, sub_landauer_claim_falsified⟩
  intro kB T n
  unfold landauer_w5_jouleFloor
  ring

theorem landauer_s991_incomplete_erasure_symmetry_and_cryogenic_matches_derived :
    (∀ r : ℝ,
      landauer_w6_generalizedFloorKT (1 - r) = landauer_w6_generalizedFloorKT r) ∧
    landauer_w6_generalizedFloorKT 0 = Real.log 2 ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) 1 ∈
      Set.Icc (956 / 10 ^ 26 : ℝ) (958 / 10 ^ 26) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨?_,
          by unfold landauer_w6_generalizedFloorKT; simp,
          ?_,
          landauerJun2014AsymptoticTest_consistent⟩
  · intro r
    unfold landauer_w6_generalizedFloorKT
    have h1 : 1 - (1 - r) = r := by ring
    rw [h1]
    ring
  · rw [Set.mem_Icc]
    unfold landauer_w5_jouleFloor
    constructor <;> linarith

theorem landauer_s991_rational_ln2_conversion_and_mutant_disjoint_matches_derived :
    landauer_w5_normalizedHeat (71 / 100) (693147 / 1000000) ∈
      Set.Icc (1024 / 1000 : ℚ) (1025 / 1000) ∧
    sub_landauer_mutant.disjointFrom landauer_jun2014_asymptotic ∧
    landauerCompatible landauer_jun2014_asymptotic.value :=
  ⟨by rw [Set.mem_Icc]; norm_num [landauer_w5_normalizedHeat],
   Measurement.disjointFrom_of_upper_lt_lower _ _
     (by norm_num [sub_landauer_mutant, landauer_jun2014_asymptotic]),
   jun_is_landauer_compatible⟩

theorem landauer_s995_temperature_linearity_and_liquid_nitrogen_floor_matches_derived :
    (∀ kB T₁ T₂ : ℝ,
      landauer_w5_jouleFloor kB (T₁ + T₂) =
        landauer_w5_jouleFloor kB T₁ + landauer_w5_jouleFloor kB T₂) ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) 77 ∈
      Set.Icc (736 / 10 ^ 24 : ℝ) (738 / 10 ^ 24) ∧
    landauerCompatible landauer_jun2014_asymptotic.value ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨?_,
          ?_,
          jun_is_landauer_compatible,
          landauerJun2014AsymptoticTest_consistent⟩
  · intro kB T₁ T₂
    unfold landauer_w5_jouleFloor
    ring
  · rw [Set.mem_Icc]
    unfold landauer_w5_jouleFloor
    constructor <;> linarith

theorem landauer_s995_jun_table1_conversion_matches_derived :
    (∀ q₁ q₂ ln2 : ℚ,
      landauer_w5_normalizedHeat (q₁ + q₂) ln2 =
        landauer_w5_normalizedHeat q₁ ln2 + landauer_w5_normalizedHeat q₂ ln2) ∧
    landauer_w5_normalizedHeat (3 / 100) (693147 / 1000000) ∈
      Set.Icc (43 / 1000 : ℚ) (44 / 1000) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  refine ⟨?_,
          by rw [Set.mem_Icc]; norm_num [landauer_w5_normalizedHeat],
          landauerJun2014AsymptoticTest_consistent⟩
  intro q₁ q₂ ln2
  unfold landauer_w5_normalizedHeat
  ring

theorem landauer_s999_boltzmann_scaling_and_physiological_310K_floor_matches_derived :
    (∀ c kB T : ℝ,
      landauer_w5_jouleFloor kB (c * T) = c * landauer_w5_jouleFloor kB T) ∧
    (∀ kB : ℝ,
      300 * landauer_w5_jouleFloor kB 310 = 310 * landauer_w5_jouleFloor kB 300) ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) 310 ∈
      Set.Icc (2966 / 10 ^ 24 : ℝ) (2967 / 10 ^ 24) ∧
    landauerCompatible landauer_jun2014_asymptotic.value ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, jun_is_landauer_compatible, landauerJun2014AsymptoticTest_consistent⟩
  · intro c kB T
    unfold landauer_w5_jouleFloor
    ring
  · intro kB
    unfold landauer_w5_jouleFloor
    ring
  · rw [Set.mem_Icc]
    unfold landauer_w5_jouleFloor
    constructor <;> linarith

theorem landauer_s1003_temperature_difference_and_room_to_cryogenic_gap_matches_derived :
    (∀ kB T₁ T₂ : ℝ,
      landauer_w5_jouleFloor kB (T₁ - T₂) =
        landauer_w5_jouleFloor kB T₁ - landauer_w5_jouleFloor kB T₂) ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) (300 - 77) ∈
      Set.Icc (2134 / 10 ^ 24 : ℝ) (2135 / 10 ^ 24) ∧
    landauerCompatible landauer_jun2014_asymptotic.value ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨?_, ?_, jun_is_landauer_compatible, landauerJun2014AsymptoticTest_consistent⟩
  · intro kB T₁ T₂
    unfold landauer_w5_jouleFloor
    ring
  · rw [Set.mem_Icc]
    unfold landauer_w5_jouleFloor
    constructor <;> linarith

theorem landauer_s1003_normalized_heat_scale_invariance_matches_derived (c q ln2 : ℚ) (hc : c ≠ 0) :
    landauer_w5_normalizedHeat (c * q) (c * ln2) = landauer_w5_normalizedHeat q ln2 := by
  unfold landauer_w5_normalizedHeat
  exact mul_div_mul_left q ln2 hc

theorem landauer_s1007_joule_floor_convex_combination_and_ice_point_floor_matches_derived :
    (∀ kB T₁ T₂ w : ℝ,
      landauer_w5_jouleFloor kB (w * T₁ + (1 - w) * T₂) =
        w * landauer_w5_jouleFloor kB T₁ + (1 - w) * landauer_w5_jouleFloor kB T₂) ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) (27315 / 100) ∈
      Set.Icc (2614 / 10 ^ 24 : ℝ) (2615 / 10 ^ 24) ∧
    landauerCompatible landauer_jun2014_asymptotic.value ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨?_, ?_, jun_is_landauer_compatible, landauerJun2014AsymptoticTest_consistent⟩
  · intro kB T₁ T₂ w
    unfold landauer_w5_jouleFloor
    ring
  · rw [Set.mem_Icc]
    unfold landauer_w5_jouleFloor
    constructor <;> linarith

theorem landauer_s1007_normalized_heat_difference_matches_derived (q₁ q₂ ln2 : ℚ) :
    landauer_w5_normalizedHeat (q₁ - q₂) ln2 =
      landauer_w5_normalizedHeat q₁ ln2 - landauer_w5_normalizedHeat q₂ ln2 := by
  unfold landauer_w5_normalizedHeat
  ring

theorem landauer_s1011_373K_floor_matches_derived :
    (∀ a b kB T : ℝ,
      landauer_w5_jouleFloor (a * kB) (b * T) = (a * b) * landauer_w5_jouleFloor kB T) ∧
    (∀ kB : ℝ,
      landauer_w5_jouleFloor kB (37315 / 100) - landauer_w5_jouleFloor kB (27315 / 100) =
        100 * landauer_w5_jouleFloor kB 1) ∧
    landauer_w5_jouleFloor (1380649 / 10 ^ 29) (37315 / 100) ∈
      Set.Icc (3571 / 10 ^ 24 : ℝ) (3572 / 10 ^ 24) ∧
    landauerCompatible landauer_jun2014_asymptotic.value ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  have hlog_lo : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog_hi : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨by intro a b kB T; unfold landauer_w5_jouleFloor; ring,
          by intro kB; unfold landauer_w5_jouleFloor; ring,
          ?_,
          by unfold landauerCompatible; norm_num [landauer_jun2014_asymptotic],
          landauerJun2014AsymptoticTest_consistent⟩
  rw [Set.mem_Icc]
  unfold landauer_w5_jouleFloor
  constructor <;> linarith

theorem landauer_s1011_heat_convex_matches_derived (w q₁ q₂ ln2 : ℚ) :
    landauer_w5_normalizedHeat (w * q₁ + (1 - w) * q₂) ln2 =
      w * landauer_w5_normalizedHeat q₁ ln2 + (1 - w) * landauer_w5_normalizedHeat q₂ ln2 := by
  unfold landauer_w5_normalizedHeat
  ring

assert_pure_kernel landauer_w5_jun_encoding_and_discharge_matches_derived
assert_pure_kernel landauer_w5_room_temp_joule_bound_matches_derived
assert_pure_kernel landauer_w6_incomplete_erasure_entropy_and_bound_rule_matches_derived
assert_pure_kernel landauer_w6_nbit_scaling_matches_derived
assert_pure_kernel landauer_s991_incomplete_erasure_symmetry_and_cryogenic_matches_derived
assert_pure_kernel landauer_s991_rational_ln2_conversion_and_mutant_disjoint_matches_derived
assert_pure_kernel landauer_s995_temperature_linearity_and_liquid_nitrogen_floor_matches_derived
assert_pure_kernel landauer_s995_jun_table1_conversion_matches_derived
assert_pure_kernel landauer_s999_boltzmann_scaling_and_physiological_310K_floor_matches_derived
assert_pure_kernel landauer_s1003_temperature_difference_and_room_to_cryogenic_gap_matches_derived
assert_pure_kernel landauer_s1003_normalized_heat_scale_invariance_matches_derived
assert_pure_kernel landauer_s1007_joule_floor_convex_combination_and_ice_point_floor_matches_derived
assert_pure_kernel landauer_s1007_normalized_heat_difference_matches_derived
assert_pure_kernel landauer_s1011_373K_floor_matches_derived
assert_pure_kernel landauer_s1011_heat_convex_matches_derived

end PhysProof
