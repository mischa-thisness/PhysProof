import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Foundations.Awareness.Thermo
import PhysProof.Foundations.InformationThermodynamics.MargolusLevitin
import PhysProof.Foundations.InformationThermodynamics.LandauerErasure
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel

/-! Landauer Ladder Test — Three Landauer-erasure data that the repo did not carry, each transcribed from its primary source and placed against the one floor the library already states. -/

set_option linter.style.longLine false
namespace PhysProof

def landauer_hong2016_nanomagnet : Measurement where
  experimentName := "Landauer erasure heat, nanomagnetic memory bits at 300 K (Hong 2016)"
  source := "Hong, Lambson, Dhuey, Bokor, Science Advances 2, e1501492 (2016)"
  doi := "10.1126/sciadv.1501492"
  year := 2016
  value := 209 / 100
  uncertainty := 50 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def landauer_jun2014_asymptotic : Measurement where
  experimentName := "Landauer erasure, asymptotic full-erasure work, feedback trap (Jun 2014, corrected value)"
  source := "Jun, Gavrilov, Bechhoefer, PRL 113, 190601 (2014), Table I"
  doi := "10.1103/PhysRevLett.113.190601"
  year := 2014
  value := 1024 / 1000
  uncertainty := 43 / 1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def landauer_gaudenzi2018_fe8 : Measurement where
  experimentName := "Quantum Landauer erasure, Fe8 molecular nanomagnets at 1 K (Gaudenzi 2018)"
  source := "Gaudenzi, Burzurí, Maegawa, van der Zant, Luis, Nature Physics 14, 565 (2018)"
  doi := "10.1038/s41567-018-0070-7"
  year := 2018
  value := 124 / 100
  uncertainty := 35 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem landauer_ladder_floor_matches_derived (T Q : ℝ) (hT : 0 < T) :
    (Awareness.kB_J_per_K : ℝ) * T * Real.log 2 ≤ Q ↔
      (1 : ℝ) ≤ Q / ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2) := by
  have hk : (0 : ℝ) < (Awareness.kB_J_per_K : ℝ) := by norm_num [Awareness.kB_J_per_K]
  have hlog : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hden : (0 : ℝ) < (Awareness.kB_J_per_K : ℝ) * T * Real.log 2 := by positivity
  rw [le_div_iff₀ hden, one_mul]

theorem landauerAccounted_ratio_clears_floor {P : Awareness.PhysicalSystem}
    {T : Awareness.ThermoAccounting P} (h : Awareness.LandauerAccounted T) :
    (1 : ℝ) ≤ (T.energyPerErasure_J : ℝ) /
      ((Awareness.kB_J_per_K : ℝ) * (T.temperature_K : ℝ) * Real.log 2) := by
  have hT : (0 : ℝ) < (T.temperature_K : ℝ) := by exact_mod_cast h.1
  exact (landauer_ladder_floor_matches_derived _ _ hT).mp h.real_bound

theorem landauer_hong2016_encoding_matches_derived :
    |(145 / 100 : ℝ) / Real.log 2 - (landauer_hong2016_nanomagnet.value : ℝ)| < 1 / 200 ∧
    |(35 / 100 : ℝ) / Real.log 2 - (landauer_hong2016_nanomagnet.uncertainty : ℝ)| < 1 / 200 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) hl
  constructor
  · rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
      simp only [landauer_hong2016_nanomagnet]
      push_cast
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
      simp only [landauer_hong2016_nanomagnet]
      push_cast
      nlinarith
  · rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
      simp only [landauer_hong2016_nanomagnet]
      push_cast
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
      simp only [landauer_hong2016_nanomagnet]
      push_cast
      nlinarith

theorem landauer_jun2014_encoding_matches_derived :
    |(71 / 100 : ℝ) / Real.log 2 - (landauer_jun2014_asymptotic.value : ℝ)| < 1 / 2000 ∧
    |(3 / 100 : ℝ) / Real.log 2 - (landauer_jun2014_asymptotic.uncertainty : ℝ)| < 1 / 2000 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hpos : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) hl
  constructor
  · rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
      simp only [landauer_jun2014_asymptotic]
      push_cast
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
      simp only [landauer_jun2014_asymptotic]
      push_cast
      nlinarith
  · rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hpos]
      simp only [landauer_jun2014_asymptotic]
      push_cast
      nlinarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hpos]
      simp only [landauer_jun2014_asymptotic]
      push_cast
      nlinarith

theorem landauer_gaudenzi2018_encoding_matches_derived :
    |(Awareness.kB_J_per_K : ℝ) * 10 ^ 23 * Real.log 2 - 9570 / 10000| < 1 / 20000 ∧
    |(11828 / 10000 : ℝ) / (9570 / 10000) - (landauer_gaudenzi2018_fe8.value : ℝ)| < 1 / 200 ∧
    |(3322 / 10000 : ℝ) / (9570 / 10000) - (landauer_gaudenzi2018_fe8.uncertainty : ℝ)| < 1 / 200 := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  have hk : (Awareness.kB_J_per_K : ℝ) * 10 ^ 23 = 1380649 / 10 ^ 6 := by
    norm_num [Awareness.kB_J_per_K]
  refine ⟨?_, ?_, ?_⟩
  · rw [hk, abs_lt]
    constructor <;> nlinarith
  · simp only [landauer_gaudenzi2018_fe8]
    push_cast
    rw [abs_lt]
    constructor <;> norm_num
  · simp only [landauer_gaudenzi2018_fe8]
    push_cast
    rw [abs_lt]
    constructor <;> norm_num

inductive LandauerHong2016Test : Type
inductive LandauerJun2014AsymptoticTest : Type
inductive LandauerGaudenzi2018Test : Type

noncomputable instance : TestablePrediction LandauerHong2016Test where
  theoreticalBound := Set.Icc (1 : ℝ) 3
  measurement := landauer_hong2016_nanomagnet

noncomputable instance : TestablePrediction LandauerJun2014AsymptoticTest where
  theoreticalBound := Set.Icc (957 / 1000 : ℝ) 3
  measurement := landauer_jun2014_asymptotic

noncomputable instance : TestablePrediction LandauerGaudenzi2018Test where
  theoreticalBound := Set.Icc (65 / 100 : ℝ) 3
  measurement := landauer_gaudenzi2018_fe8

theorem landauerHong2016Test_consistent :
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) := by
  change landauer_hong2016_nanomagnet.consistentWith (Set.Icc (1 : ℝ) 3)
  apply Measurement.consistentWith_Icc
  · simp [landauer_hong2016_nanomagnet]; norm_num
  · simp [landauer_hong2016_nanomagnet]; norm_num

theorem landauerJun2014AsymptoticTest_consistent :
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  change landauer_jun2014_asymptotic.consistentWith (Set.Icc (957 / 1000 : ℝ) 3)
  apply Measurement.consistentWith_Icc
  · simp [landauer_jun2014_asymptotic]; norm_num
  · simp [landauer_jun2014_asymptotic]; norm_num

theorem landauerGaudenzi2018Test_consistent :
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  change landauer_gaudenzi2018_fe8.consistentWith (Set.Icc (65 / 100 : ℝ) 3)
  apply Measurement.consistentWith_Icc
  · simp [landauer_gaudenzi2018_fe8]; norm_num
  · simp [landauer_gaudenzi2018_fe8]; norm_num

theorem landauer_hong2016_band_lower_edge_matches_derived :
    TestablePrediction.theoreticalBound (alpha := LandauerHong2016Test) = Set.Icc (1 : ℝ) 3 ∧
    ∀ T Q : ℝ, 0 < T →
      ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2 ≤ Q ↔
        (1 : ℝ) ≤ Q / ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2)) :=
  ⟨rfl, landauer_ladder_floor_matches_derived⟩

theorem landauer_jun2014_band_lower_edge_matches_derived :
    TestablePrediction.theoreticalBound (alpha := LandauerJun2014AsymptoticTest) =
      Set.Icc (1 - (landauer_jun2014_asymptotic.uncertainty : ℝ)) 3 := by
  change Set.Icc (957 / 1000 : ℝ) 3 = Set.Icc (1 - (landauer_jun2014_asymptotic.uncertainty : ℝ)) 3
  have h : (957 / 1000 : ℝ) = 1 - (landauer_jun2014_asymptotic.uncertainty : ℝ) := by
    simp [landauer_jun2014_asymptotic]; norm_num
  rw [h]

theorem landauer_gaudenzi2018_band_lower_edge_matches_derived :
    TestablePrediction.theoreticalBound (alpha := LandauerGaudenzi2018Test) =
      Set.Icc (1 - (landauer_gaudenzi2018_fe8.uncertainty : ℝ)) 3 := by
  change Set.Icc (65 / 100 : ℝ) 3 = Set.Icc (1 - (landauer_gaudenzi2018_fe8.uncertainty : ℝ)) 3
  have h : (65 / 100 : ℝ) = 1 - (landauer_gaudenzi2018_fe8.uncertainty : ℝ) := by
    simp [landauer_gaudenzi2018_fe8]; norm_num
  rw [h]

theorem landauer_ladder_floor_minus_sigma_band_iff (m : Measurement) (hi : ℝ) :
    m.consistentWith (Set.Icc (1 - (m.uncertainty : ℝ)) hi) ↔
      (1 : ℝ) ≤ m.value ∧ (m.value : ℝ) + m.uncertainty ≤ hi := by
  rw [Measurement.consistentWith_Icc_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, h2⟩

theorem landauer_hong2016_whole_interval_above_floor :
    (1 : ℝ) < (landauer_hong2016_nanomagnet.value : ℝ) - landauer_hong2016_nanomagnet.uncertainty := by
  norm_num [landauer_hong2016_nanomagnet]

theorem landauer_jun2014_asymptotic_straddles_floor :
    (landauer_jun2014_asymptotic.value : ℝ) - landauer_jun2014_asymptotic.uncertainty < 1 ∧
    (1 : ℝ) ≤ landauer_jun2014_asymptotic.value ∧
    (1 : ℝ) ≤ (landauer_jun2014_asymptotic.value : ℝ) + landauer_jun2014_asymptotic.uncertainty := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [landauer_jun2014_asymptotic]

theorem landauer_gaudenzi2018_fe8_straddles_floor :
    (landauer_gaudenzi2018_fe8.value : ℝ) - landauer_gaudenzi2018_fe8.uncertainty < 1 ∧
    (1 : ℝ) ≤ landauer_gaudenzi2018_fe8.value ∧
    (1 : ℝ) ≤ (landauer_gaudenzi2018_fe8.value : ℝ) + landauer_gaudenzi2018_fe8.uncertainty := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [landauer_gaudenzi2018_fe8]

theorem landauer_ladder_central_values_ordered :
    (landauer_jun2014_asymptotic.value : ℝ) < landauer_gaudenzi2018_fe8.value ∧
    (landauer_gaudenzi2018_fe8.value : ℝ) < landauer_hong2016_nanomagnet.value := by
  constructor <;>
    norm_num [landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8, landauer_hong2016_nanomagnet]

theorem landauer_hong2016_not_sub_landauer :
    ¬ landauer_hong2016_nanomagnet.consistentWith (Set.Iio (1 : ℝ)) := by
  intro h
  have hin := h landauer_hong2016_nanomagnet.value_mem_interval
  rw [Set.mem_Iio] at hin
  norm_num [landauer_hong2016_nanomagnet] at hin

theorem sub_landauer_erasure_falsified (T : Prop)
    (hT : T → landauer_hong2016_nanomagnet.consistentWith (Set.Iio (1 : ℝ))) : ¬ T :=
  Measurement.falsifies hT landauer_hong2016_not_sub_landauer

theorem landauer_floor_violating_theory_falsified (T : Prop)
    (hT : T → ¬ landauer_hong2016_nanomagnet.consistentWith (Set.Icc (1 : ℝ) 3)) : ¬ T :=
  fun h => absurd landauerHong2016Test_consistent (hT h)

example :
    ¬ ({ experimentName := "hypothetical sub-Landauer datum (not a measurement)"
         source := "none — falsifier shape only"
         doi := ""
         year := 2026
         value := 8 / 10
         uncertainty := 1 / 10
         uncertainty_nonneg := by norm_num
         dimension := Dimension.dimensionless : Measurement }).consistentWith (Set.Icc (1 : ℝ) 3) := by
  intro h
  have hin := h (Measurement.value_mem_interval _)
  rw [Set.mem_Icc] at hin
  norm_num at hin

theorem gaudenzi2018_action_product_clears_ml_floor :
    Axioms.piHbarHalfJouleSeconds ≤ (231 / 100 : ℝ) * (10 : ℝ) ^ (-30 : ℤ) ∧
    (10 : ℝ) ^ 4 * Axioms.piHbarHalfJouleSeconds ≤ (231 / 100 : ℝ) * (10 : ℝ) ^ (-30 : ℤ) := by
  rw [InformationThermodynamics.piHbarHalfJouleSeconds_eq_planck_div_four]
  constructor <;> norm_num

theorem landauer_ladder_dimensions :
    landauer_hong2016_nanomagnet.dimension = Dimension.dimensionless ∧
    landauer_jun2014_asymptotic.dimension = Dimension.dimensionless ∧
    landauer_gaudenzi2018_fe8.dimension = Dimension.dimensionless := ⟨rfl, rfl, rfl⟩

example : (1 : ℚ) ≤ landauer_jun2014_asymptotic.value := by
  norm_num [landauer_jun2014_asymptotic]

example : (65 / 100 : ℚ) = 1 - landauer_gaudenzi2018_fe8.uncertainty := by
  norm_num [landauer_gaudenzi2018_fe8]

theorem landauer_ladder_s990_overhead_excess_and_width_hierarchy_matches_derived :
    landauer_jun2014_asymptotic.value - 1 = 24 / 1000 ∧
    landauer_gaudenzi2018_fe8.value - 1 = 24 / 100 ∧
    landauer_hong2016_nanomagnet.value - 1 = 109 / 100 ∧
    landauer_gaudenzi2018_fe8.value - 1 =
      10 * (landauer_jun2014_asymptotic.value - 1) ∧
    (landauer_jun2014_asymptotic.uncertainty < landauer_gaudenzi2018_fe8.uncertainty ∧
     landauer_gaudenzi2018_fe8.uncertainty < landauer_hong2016_nanomagnet.uncertainty) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
          landauerHong2016Test_consistent,
          landauerJun2014AsymptoticTest_consistent,
          landauerGaudenzi2018Test_consistent⟩
  · norm_num [landauer_jun2014_asymptotic]
  · norm_num [landauer_gaudenzi2018_fe8]
  · norm_num [landauer_hong2016_nanomagnet]
  · norm_num [landauer_gaudenzi2018_fe8, landauer_jun2014_asymptotic]
  · norm_num [landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8,
              landauer_hong2016_nanomagnet]

theorem landauer_ladder_s990_room_to_cryo_kBT_ratio_and_ml_headroom_matches_derived :
    (∀ T : ℝ, 0 < T →
      ((Awareness.kB_J_per_K : ℝ) * (300 * T) * Real.log 2) /
        ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2) = 300) ∧
    (Axioms.piHbarHalfJouleSeconds ≤ (231 / 100 : ℝ) * (10 : ℝ) ^ (-30 : ℤ) ∧
     (10 : ℝ) ^ 4 * Axioms.piHbarHalfJouleSeconds ≤ (231 / 100 : ℝ) * (10 : ℝ) ^ (-30 : ℤ)) ∧
    ¬ landauer_hong2016_nanomagnet.consistentWith (Set.Iio 1) := by
  refine ⟨?_, gaudenzi2018_action_product_clears_ml_floor, landauer_hong2016_not_sub_landauer⟩
  intro T hT
  have hkB : (Awareness.kB_J_per_K : ℝ) ≠ 0 := by norm_num [Awareness.kB_J_per_K]
  have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hTne : T ≠ 0 := ne_of_gt hT
  field_simp

theorem landauer_ladder_w20_n_bit_kBT_floor_and_hong_jun_gap_matches_derived :
    (∀ n m T : ℝ, 0 < T →
      ((n + m) * (Awareness.kB_J_per_K : ℝ) * T * Real.log 2) /
        ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2) = n + m) ∧
    (Awareness.kB_J_per_K : ℝ) * (10 : ℝ) ^ (23 : ℕ) * Real.log 2 ∈
      Set.Icc (956 / 1000 : ℝ) (958 / 1000) ∧
    (Awareness.kB_J_per_K : ℝ) * 300 * (10 : ℝ) ^ (21 : ℕ) * Real.log 2 ∈
      Set.Icc (2870 / 1000 : ℝ) (2872 / 1000) ∧
    (landauer_hong2016_nanomagnet.value : ℝ) - (landauer_gaudenzi2018_fe8.value : ℝ) = 17 / 20 ∧
    (landauer_hong2016_nanomagnet.value : ℝ) - (landauer_jun2014_asymptotic.value : ℝ) = 1066 / 1000 ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · intro n m T hT
    have hkB : (Awareness.kB_J_per_K : ℝ) ≠ 0 := by norm_num [Awareness.kB_J_per_K]
    have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hTne : T ≠ 0 := ne_of_gt hT
    field_simp
  · simp only [Awareness.kB_J_per_K, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hl, hu]
  · simp only [Awareness.kB_J_per_K, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hl, hu]
  · norm_num [landauer_hong2016_nanomagnet, landauer_gaudenzi2018_fe8]
  · norm_num [landauer_hong2016_nanomagnet, landauer_jun2014_asymptotic]

theorem landauer_ladder_w20_signal_to_noise_excess_and_overlap_window_matches_derived :
    (∀ q σ : ℝ, σ ≠ 0 → ((q + σ - 1) - (q - σ - 1)) / (2 * σ) = 1) ∧
    (landauer_jun2014_asymptotic.value - 1) / landauer_jun2014_asymptotic.uncertainty = 24 / 43 ∧
    (landauer_gaudenzi2018_fe8.value - 1) / landauer_gaudenzi2018_fe8.uncertainty = 24 / 35 ∧
    (landauer_hong2016_nanomagnet.value - 1) / landauer_hong2016_nanomagnet.uncertainty = 109 / 50 ∧
    (1 : ℝ) ∈ landauer_jun2014_asymptotic.interval ∩ landauer_gaudenzi2018_fe8.interval ∧
    (159 / 100 : ℝ) ∈ landauer_gaudenzi2018_fe8.interval ∩ landauer_hong2016_nanomagnet.interval ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · intro q σ hσ
    field_simp
    ring
  · norm_num [landauer_jun2014_asymptotic]
  · norm_num [landauer_gaudenzi2018_fe8]
  · norm_num [landauer_hong2016_nanomagnet]
  · simp [Measurement.interval, landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8,
      Set.mem_Icc]; norm_num
  · simp [Measurement.interval, landauer_gaudenzi2018_fe8, landauer_hong2016_nanomagnet,
      Set.mem_Icc]; norm_num

theorem landauer_ladder_w24_multi_cycle_excess_scaling_and_combined_excess_envelope_matches_derived :
    (∀ N q T : ℝ, 0 < T →
      ((N * q * (Awareness.kB_J_per_K : ℝ) * T * Real.log 2) -
        N * ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2)) /
        ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2) = N * (q - 1)) ∧
    (∀ h ∈ landauer_hong2016_nanomagnet.interval,
      h - 1 ∈ Set.Icc (59 / 100 : ℝ) (159 / 100)) ∧
    (∀ j ∈ landauer_jun2014_asymptotic.interval,
      ∀ g ∈ landauer_gaudenzi2018_fe8.interval,
        (j - 1) + (g - 1) ∈ Set.Icc (-129 / 1000 : ℝ) (657 / 1000)) ∧
    ((landauer_jun2014_asymptotic.value : ℝ) +
      (landauer_gaudenzi2018_fe8.value : ℝ) +
      (landauer_hong2016_nanomagnet.value : ℝ)) / 3 = 2177 / 1500 ∧
    ((landauer_jun2014_asymptotic.value : ℝ) +
      (landauer_gaudenzi2018_fe8.value : ℝ) +
      (landauer_hong2016_nanomagnet.value : ℝ)) / 3 ∈
      landauer_gaudenzi2018_fe8.interval ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · intro N q T hT
    have hkB : (Awareness.kB_J_per_K : ℝ) ≠ 0 := by norm_num [Awareness.kB_J_per_K]
    have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hTne : T ≠ 0 := ne_of_gt hT
    field_simp
  · intro h hh
    simp only [Measurement.interval, landauer_hong2016_nanomagnet, Set.mem_Icc] at hh ⊢
    push_cast at hh
    constructor <;> linarith [hh.1, hh.2]
  · intro j hj g hg
    simp only [Measurement.interval, landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8,
      Set.mem_Icc] at hj hg ⊢
    push_cast at hj hg
    constructor <;> linarith [hj.1, hj.2, hg.1, hg.2]
  · norm_num [landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8, landauer_hong2016_nanomagnet]
  · simp [Measurement.interval, landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8,
      landauer_hong2016_nanomagnet, Set.mem_Icc]
    norm_num

theorem landauer_ladder_w24_relative_uncertainty_hierarchy_and_ml_action_ratio_matches_derived :
    (∀ v σ : ℝ, v ≠ 0 → ((v + σ) / v - (v - σ) / v) / 2 = σ / v) ∧
    landauer_jun2014_asymptotic.uncertainty / landauer_jun2014_asymptotic.value = 43 / 1024 ∧
    landauer_hong2016_nanomagnet.uncertainty / landauer_hong2016_nanomagnet.value = 50 / 209 ∧
    landauer_gaudenzi2018_fe8.uncertainty / landauer_gaudenzi2018_fe8.value = 35 / 124 ∧
    (landauer_jun2014_asymptotic.uncertainty / landauer_jun2014_asymptotic.value <
      landauer_hong2016_nanomagnet.uncertainty / landauer_hong2016_nanomagnet.value ∧
     landauer_hong2016_nanomagnet.uncertainty / landauer_hong2016_nanomagnet.value <
      landauer_gaudenzi2018_fe8.uncertainty / landauer_gaudenzi2018_fe8.value) ∧
    ((231 / 100 : ℝ) * (10 : ℝ) ^ (-30 : ℤ)) / Axioms.piHbarHalfJouleSeconds ∈
      Set.Icc (13900 : ℝ) 14000 ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · intro v σ hv
    field_simp
    ring
  · norm_num [landauer_jun2014_asymptotic]
  · norm_num [landauer_hong2016_nanomagnet]
  · norm_num [landauer_gaudenzi2018_fe8]
  · norm_num [landauer_jun2014_asymptotic, landauer_hong2016_nanomagnet, landauer_gaudenzi2018_fe8]
  · rw [InformationThermodynamics.piHbarHalfJouleSeconds_eq_planck_div_four, Set.mem_Icc]
    constructor <;> norm_num

theorem landauer_ladder_w28_two_bath_temperature_difference_and_pairwise_step_envelopes_matches_derived :
    (∀ n T₁ T₂ : ℝ,
      n * (Awareness.kB_J_per_K : ℝ) * T₁ * Real.log 2 -
        n * (Awareness.kB_J_per_K : ℝ) * T₂ * Real.log 2 =
        n * (Awareness.kB_J_per_K : ℝ) * (T₁ - T₂) * Real.log 2) ∧
    (Awareness.kB_J_per_K : ℝ) * (300 - 1) * (10 : ℝ) ^ (21 : ℕ) * Real.log 2 ∈
      Set.Icc (2860 / 1000 : ℝ) (2863 / 1000) ∧
    (∀ h ∈ landauer_hong2016_nanomagnet.interval,
      ∀ g ∈ landauer_gaudenzi2018_fe8.interval,
        h - g ∈ Set.Icc (0 : ℝ) (17 / 10)) ∧
    (∀ g ∈ landauer_gaudenzi2018_fe8.interval,
      ∀ j ∈ landauer_jun2014_asymptotic.interval,
        g - j ∈ Set.Icc (-177 / 1000 : ℝ) (609 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨?_, ?_, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · intro n T₁ T₂; ring
  · simp only [Awareness.kB_J_per_K, Set.mem_Icc]
    push_cast
    constructor <;> linarith [hl, hu]
  · intro h hh g hg
    simp only [Measurement.interval, landauer_hong2016_nanomagnet, landauer_gaudenzi2018_fe8,
      Set.mem_Icc] at hh hg ⊢
    push_cast at hh hg
    constructor <;> linarith [hh.1, hh.2, hg.1, hg.2]
  · intro g hg j hj
    simp only [Measurement.interval, landauer_gaudenzi2018_fe8, landauer_jun2014_asymptotic,
      Set.mem_Icc] at hg hj ⊢
    push_cast at hg hj
    constructor <;> linarith [hg.1, hg.2, hj.1, hj.2]

theorem landauer_ladder_w28_central_ratio_hierarchy_and_1sigma_ratio_envelopes_matches_derived :
    (∀ q₁ q₂ T : ℝ, 0 < T →
      (q₁ * (Awareness.kB_J_per_K : ℝ) * T * Real.log 2) /
        (q₂ * (Awareness.kB_J_per_K : ℝ) * T * Real.log 2) = q₁ / q₂) ∧
    (landauer_gaudenzi2018_fe8.value : ℝ) / (landauer_jun2014_asymptotic.value : ℝ) = 310 / 256 ∧
    (landauer_hong2016_nanomagnet.value : ℝ) / (landauer_gaudenzi2018_fe8.value : ℝ) = 209 / 124 ∧
    ((1 : ℝ) < (landauer_gaudenzi2018_fe8.value : ℝ) / (landauer_jun2014_asymptotic.value : ℝ) ∧
     (landauer_gaudenzi2018_fe8.value : ℝ) / (landauer_jun2014_asymptotic.value : ℝ) <
       (landauer_hong2016_nanomagnet.value : ℝ) / (landauer_gaudenzi2018_fe8.value : ℝ)) ∧
    (∀ h ∈ landauer_hong2016_nanomagnet.interval,
      ∀ j ∈ landauer_jun2014_asymptotic.interval,
        h / j ∈ Set.Icc (149 / 100 : ℝ) (265 / 100)) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · intro q₁ q₂ T hT
    have hkB : (Awareness.kB_J_per_K : ℝ) ≠ 0 := by norm_num [Awareness.kB_J_per_K]
    have hlog : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hTne : T ≠ 0 := ne_of_gt hT
    have hc : (Awareness.kB_J_per_K : ℝ) * T * Real.log 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero hkB hTne) hlog
    rw [show q₁ * (Awareness.kB_J_per_K : ℝ) * T * Real.log 2 =
          q₁ * ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2) by ring,
        show q₂ * (Awareness.kB_J_per_K : ℝ) * T * Real.log 2 =
          q₂ * ((Awareness.kB_J_per_K : ℝ) * T * Real.log 2) by ring,
        mul_div_mul_right q₁ q₂ hc]
  · norm_num [landauer_gaudenzi2018_fe8, landauer_jun2014_asymptotic]
  · norm_num [landauer_hong2016_nanomagnet, landauer_gaudenzi2018_fe8]
  · norm_num [landauer_gaudenzi2018_fe8, landauer_jun2014_asymptotic, landauer_hong2016_nanomagnet]
  · intro h hh j hj
    simp only [Measurement.interval, landauer_hong2016_nanomagnet, landauer_jun2014_asymptotic,
      Set.mem_Icc] at hh hj ⊢
    push_cast at hh hj
    have hj_pos : (0 : ℝ) < j := by linarith [hj.1]
    constructor
    · rw [le_div_iff₀ hj_pos]; linarith [hh.1, hj.2]
    · rw [div_le_iff₀ hj_pos]; linarith [hh.2, hj.1]

theorem landauer_w32_mean_excess_matches_derived :
    (∀ r₁ r₂ r₃ : ℝ,
      ((r₁ - Real.log 2) + (r₂ - Real.log 2) + (r₃ - Real.log 2)) / 3 =
        (r₁ + r₂ + r₃) / 3 - Real.log 2) ∧
    ((landauer_jun2014_asymptotic.value : ℝ) +
      (landauer_gaudenzi2018_fe8.value : ℝ) +
      (landauer_hong2016_nanomagnet.value : ℝ)) / 3 = 2177 / 1500 ∧
    (∀ j ∈ landauer_jun2014_asymptotic.interval,
      ∀ g ∈ landauer_gaudenzi2018_fe8.interval,
        ∀ h ∈ landauer_hong2016_nanomagnet.interval,
          (j + g + h) / 3 ∈ Set.Icc (3461 / 3000 : ℝ) (5247 / 3000) ∧
          (j + g + h) / 3 - Real.log 2 ∈ Set.Icc (460 / 1000 : ℝ) (1056 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) ∧
    TestablePrediction.isConsistent (alpha := LandauerGaudenzi2018Test) := by
  have hl := Real.log_two_gt_d9
  have hu := Real.log_two_lt_d9
  refine ⟨fun r₁ r₂ r₃ => by ring, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent,
    landauerGaudenzi2018Test_consistent⟩
  · simp [landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8, landauer_hong2016_nanomagnet]
    norm_num
  · intro j hj g hg h hh
    simp only [Measurement.interval, landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8,
      landauer_hong2016_nanomagnet, Set.mem_Icc] at hj hg hh ⊢
    push_cast at hj hg hh
    exact ⟨⟨by linarith [hj.1, hg.1, hh.1], by linarith [hj.2, hg.2, hh.2]⟩,
           ⟨by linarith [hj.1, hg.1, hh.1, hu], by linarith [hj.2, hg.2, hh.2, hl]⟩⟩

theorem landauer_w32_bath_midpoint_matches_derived :
    (∀ n T₁ T₂ : ℝ,
      ((n * Awareness.kB_J_per_K * T₁ * Real.log 2) +
        (n * Awareness.kB_J_per_K * T₂ * Real.log 2)) / 2 =
        n * Awareness.kB_J_per_K * ((T₁ + T₂) / 2) * Real.log 2) ∧
    (∀ j ∈ landauer_jun2014_asymptotic.interval,
      ∀ h ∈ landauer_hong2016_nanomagnet.interval,
        (j + h) / 2 ∈ Set.Icc (2571 / 2000 : ℝ) (3657 / 2000)) ∧
    (∀ j ∈ landauer_jun2014_asymptotic.interval,
      ∀ g ∈ landauer_gaudenzi2018_fe8.interval,
        (j + g) / 2 ∈ Set.Icc (1871 / 2000 : ℝ) (2657 / 2000)) ∧
    TestablePrediction.isConsistent (alpha := LandauerHong2016Test) ∧
    TestablePrediction.isConsistent (alpha := LandauerJun2014AsymptoticTest) := by
  refine ⟨fun n T₁ T₂ => by ring, ?_, ?_,
    landauerHong2016Test_consistent,
    landauerJun2014AsymptoticTest_consistent⟩
  · intro j hj h hh
    simp only [Measurement.interval, landauer_jun2014_asymptotic, landauer_hong2016_nanomagnet,
      Set.mem_Icc] at hj hh ⊢
    push_cast at hj hh
    constructor <;> linarith [hj.1, hj.2, hh.1, hh.2]
  · intro j hj g hg
    simp only [Measurement.interval, landauer_jun2014_asymptotic, landauer_gaudenzi2018_fe8,
      Set.mem_Icc] at hj hg ⊢
    push_cast at hj hg
    constructor <;> linarith [hj.1, hj.2, hg.1, hg.2]

theorem landauer_gaudenzi2018_swap_witness_mem_interval :
    (1 * LandauerErasure.bathHeat (LandauerErasure.twoLevel (Real.log 9))
        LandauerErasure.swapEraser InformationTheory.fairCoin
        (CanonicalFeedback.gibbs 1 (LandauerErasure.twoLevel (Real.log 9)))) / Real.log 2 ∈
      landauer_gaudenzi2018_fe8.interval := by
  have hprob : (CanonicalFeedback.gibbs 1 (LandauerErasure.twoLevel (Real.log 9))).prob true = 1 / 10 := by
    rw [LandauerErasure.gibbs_twoLevel_true, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 9)]
    norm_num
  have hheat : LandauerErasure.bathHeat (LandauerErasure.twoLevel (Real.log 9))
      LandauerErasure.swapEraser InformationTheory.fairCoin
      (CanonicalFeedback.gibbs 1 (LandauerErasure.twoLevel (Real.log 9))) = (2 / 5 : ℝ) * Real.log 9 := by
    rw [LandauerErasure.swap_bathHeat]
    simp only [LandauerErasure.meanEnergy, Fintype.sum_bool, LandauerErasure.twoLevel,
      InformationTheory.fairCoin, Bool.false_eq_true, ite_true, ite_false, hprob]
    ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : 3 * Real.log 2 < Real.log 9 := by
    rw [show (3 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hhi : 2 * Real.log 9 < 7 * Real.log 2 := by
    rw [show (2 : ℝ) * Real.log 9 = Real.log ((9 : ℝ) ^ (2 : ℕ)) by rw [Real.log_pow]; norm_num,
        show (7 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (7 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [hheat, one_mul, Measurement.interval, Set.mem_Icc]
  simp only [landauer_gaudenzi2018_fe8]
  push_cast
  constructor
  · rw [le_div_iff₀ hlog2]; linarith
  · rw [div_le_iff₀ hlog2]; linarith

theorem landauer_hong2016_swap_witness_mem_interval :
    (1 * LandauerErasure.bathHeat (LandauerErasure.twoLevel (Real.log 19))
        LandauerErasure.swapEraser InformationTheory.fairCoin
        (CanonicalFeedback.gibbs 1 (LandauerErasure.twoLevel (Real.log 19)))) / Real.log 2 ∈
      landauer_hong2016_nanomagnet.interval := by
  have hprob : (CanonicalFeedback.gibbs 1 (LandauerErasure.twoLevel (Real.log 19))).prob true = 1 / 20 := by
    rw [LandauerErasure.gibbs_twoLevel_true, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 19)]
    norm_num
  have hheat : LandauerErasure.bathHeat (LandauerErasure.twoLevel (Real.log 19))
      LandauerErasure.swapEraser InformationTheory.fairCoin
      (CanonicalFeedback.gibbs 1 (LandauerErasure.twoLevel (Real.log 19))) = (9 / 20 : ℝ) * Real.log 19 := by
    rw [LandauerErasure.swap_bathHeat]
    simp only [LandauerErasure.meanEnergy, Fintype.sum_bool, LandauerErasure.twoLevel,
      InformationTheory.fairCoin, Bool.false_eq_true, ite_true, ite_false, hprob]
    ring
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : 4 * Real.log 2 < Real.log 19 := by
    rw [show (4 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (4 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hhi : Real.log 19 < 5 * Real.log 2 := by
    rw [show (5 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (5 : ℕ)) by rw [Real.log_pow]; norm_num]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  rw [hheat, one_mul, Measurement.interval, Set.mem_Icc]
  simp only [landauer_hong2016_nanomagnet]
  push_cast
  constructor
  · rw [le_div_iff₀ hlog2]; linarith
  · rw [div_le_iff₀ hlog2]; linarith

theorem landauer_jun2014_lower_edge_cleared_by_reeb_wolf
    {B : Type*} [Fintype B] [Nonempty B] (β : ℝ) (E : B → ℝ)
    (U : (Bool × B) ≃ (Bool × B)) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (herr : LandauerErasure.erasureError U InformationTheory.fairCoin (CanonicalFeedback.gibbs β E) ≤ ε)
    (hbin : Real.binEntropy ε ≤ (1 - ((landauer_jun2014_asymptotic.value : ℝ) - landauer_jun2014_asymptotic.uncertainty)) * Real.log 2) :
    (landauer_jun2014_asymptotic.value : ℝ) - landauer_jun2014_asymptotic.uncertainty ≤
      (β * LandauerErasure.bathHeat E U InformationTheory.fairCoin (CanonicalFeedback.gibbs β E)) / Real.log 2 := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hrw := LandauerErasure.landauer_bit_erasure_bound β E U ε hε herr
  have hexp :
      (1 - ((landauer_jun2014_asymptotic.value : ℝ) - landauer_jun2014_asymptotic.uncertainty)) * Real.log 2 =
        Real.log 2 - ((landauer_jun2014_asymptotic.value : ℝ) - landauer_jun2014_asymptotic.uncertainty) * Real.log 2 := by
    ring
  rw [le_div_iff₀ hlog2]
  linarith

assert_no_sorry landauer_ladder_floor_matches_derived
assert_no_sorry landauerAccounted_ratio_clears_floor
assert_no_sorry landauer_hong2016_encoding_matches_derived
assert_no_sorry landauer_jun2014_encoding_matches_derived
assert_no_sorry landauer_gaudenzi2018_encoding_matches_derived
assert_no_sorry landauerHong2016Test_consistent
assert_no_sorry landauerJun2014AsymptoticTest_consistent
assert_no_sorry landauerGaudenzi2018Test_consistent
assert_no_sorry landauer_hong2016_band_lower_edge_matches_derived
assert_no_sorry landauer_jun2014_band_lower_edge_matches_derived
assert_no_sorry landauer_gaudenzi2018_band_lower_edge_matches_derived
assert_no_sorry landauer_ladder_floor_minus_sigma_band_iff
assert_no_sorry landauer_hong2016_whole_interval_above_floor
assert_no_sorry landauer_jun2014_asymptotic_straddles_floor
assert_no_sorry landauer_gaudenzi2018_fe8_straddles_floor
assert_no_sorry landauer_ladder_central_values_ordered
assert_no_sorry landauer_hong2016_not_sub_landauer
assert_no_sorry sub_landauer_erasure_falsified
assert_no_sorry landauer_floor_violating_theory_falsified
assert_no_sorry gaudenzi2018_action_product_clears_ml_floor
assert_no_sorry landauer_ladder_dimensions
assert_no_sorry landauer_ladder_s990_overhead_excess_and_width_hierarchy_matches_derived
assert_no_sorry landauer_ladder_s990_room_to_cryo_kBT_ratio_and_ml_headroom_matches_derived
assert_no_sorry landauer_ladder_w20_n_bit_kBT_floor_and_hong_jun_gap_matches_derived
assert_no_sorry landauer_ladder_w20_signal_to_noise_excess_and_overlap_window_matches_derived
assert_no_sorry landauer_ladder_w24_multi_cycle_excess_scaling_and_combined_excess_envelope_matches_derived
assert_no_sorry landauer_ladder_w24_relative_uncertainty_hierarchy_and_ml_action_ratio_matches_derived
assert_no_sorry landauer_ladder_w28_two_bath_temperature_difference_and_pairwise_step_envelopes_matches_derived
assert_no_sorry landauer_ladder_w28_central_ratio_hierarchy_and_1sigma_ratio_envelopes_matches_derived
assert_no_sorry landauer_w32_mean_excess_matches_derived
assert_no_sorry landauer_w32_bath_midpoint_matches_derived
assert_no_sorry landauer_gaudenzi2018_swap_witness_mem_interval
assert_no_sorry landauer_hong2016_swap_witness_mem_interval
assert_no_sorry landauer_jun2014_lower_edge_cleared_by_reeb_wolf

assert_pure_kernel landauer_ladder_floor_matches_derived
assert_pure_kernel landauerAccounted_ratio_clears_floor
assert_pure_kernel landauer_hong2016_encoding_matches_derived
assert_pure_kernel landauer_jun2014_encoding_matches_derived
assert_pure_kernel landauer_gaudenzi2018_encoding_matches_derived
assert_pure_kernel landauerHong2016Test_consistent
assert_pure_kernel landauerJun2014AsymptoticTest_consistent
assert_pure_kernel landauerGaudenzi2018Test_consistent
assert_pure_kernel landauer_hong2016_band_lower_edge_matches_derived
assert_pure_kernel landauer_jun2014_band_lower_edge_matches_derived
assert_pure_kernel landauer_gaudenzi2018_band_lower_edge_matches_derived
assert_pure_kernel landauer_ladder_floor_minus_sigma_band_iff
assert_pure_kernel landauer_hong2016_whole_interval_above_floor
assert_pure_kernel landauer_jun2014_asymptotic_straddles_floor
assert_pure_kernel landauer_gaudenzi2018_fe8_straddles_floor
assert_pure_kernel landauer_ladder_central_values_ordered
assert_pure_kernel landauer_hong2016_not_sub_landauer
assert_pure_kernel sub_landauer_erasure_falsified
assert_pure_kernel landauer_floor_violating_theory_falsified
assert_pure_kernel gaudenzi2018_action_product_clears_ml_floor
assert_pure_kernel landauer_ladder_dimensions
assert_pure_kernel landauer_ladder_s990_overhead_excess_and_width_hierarchy_matches_derived
assert_pure_kernel landauer_ladder_s990_room_to_cryo_kBT_ratio_and_ml_headroom_matches_derived
assert_pure_kernel landauer_ladder_w20_n_bit_kBT_floor_and_hong_jun_gap_matches_derived
assert_pure_kernel landauer_ladder_w20_signal_to_noise_excess_and_overlap_window_matches_derived
assert_pure_kernel landauer_ladder_w24_multi_cycle_excess_scaling_and_combined_excess_envelope_matches_derived
assert_pure_kernel landauer_ladder_w24_relative_uncertainty_hierarchy_and_ml_action_ratio_matches_derived
assert_pure_kernel landauer_ladder_w28_two_bath_temperature_difference_and_pairwise_step_envelopes_matches_derived
assert_pure_kernel landauer_ladder_w28_central_ratio_hierarchy_and_1sigma_ratio_envelopes_matches_derived
assert_pure_kernel landauer_w32_mean_excess_matches_derived
assert_pure_kernel landauer_w32_bath_midpoint_matches_derived
assert_pure_kernel landauer_gaudenzi2018_swap_witness_mem_interval
assert_pure_kernel landauer_hong2016_swap_witness_mem_interval
assert_pure_kernel landauer_jun2014_lower_edge_cleared_by_reeb_wolf

end PhysProof
