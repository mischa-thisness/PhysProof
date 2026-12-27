import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.EmpiricalDischarge

/-! Heisenberg-Limit Metrology — NOON-State Phase Estimation — Four quantum-metrology benchmarks confronting the Heisenberg-limit phase-estimation bound Δφ_HL = 1/N. -/

set_option linter.style.longLine false

namespace PhysProof

def heisenberg_to_sql_ratio_n4 : Measurement where
  experimentName := "Heisenberg/SQL phase-uncertainty ratio at N=4 (= 1/2)"
  source := "Giovannetti, Lloyd, Maccone, Science 306, 1330 (2004)"
  doi := "10.1126/science.1104149"
  year := 2004
  value := 5 / 10
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def heisenberg_to_sql_ratio_n3 : Measurement where
  experimentName := "Heisenberg/SQL phase-uncertainty ratio at N=3 (≈ 1/√3)"
  source := "GLM Science 306 (2004); Mitchell-Lundeen-Steinberg Nature 429 (2004)"
  doi := "10.1126/science.1104149"
  year := 2004
  value := 5774 / 10000
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def nagata_four_photon_visibility : Measurement where
  experimentName := "Okamoto 2008 four-photon fringe visibility"
  source := "Okamoto, Hofmann, Nagata, O'Brien, Sasaki, Takeuchi, New J. Phys. 10, 073033 (2008)"
  doi := "10.1088/1367-2630/10/7/073033"
  year := 2008
  value := 82 / 100
  uncertainty := 6 / 100
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def nagata_phase_sensitivity_multiple : Measurement where
  experimentName := "Okamoto 2008 phase-sensitivity multiple of SQL (× 1.3)"
  source := "Okamoto, Hofmann, Nagata, O'Brien, Sasaki, Takeuchi, New J. Phys. 10, 073033 (2008)"
  doi := "10.1088/1367-2630/10/7/073033"
  year := 2008
  value := 13 / 10
  uncertainty := 1 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem heisenberg_to_sql_ratio_n4_value :
    (heisenberg_to_sql_ratio_n4.value : ℝ) = 5 / 10 := by
  simp [heisenberg_to_sql_ratio_n4]

theorem heisenberg_to_sql_ratio_n3_value :
    (heisenberg_to_sql_ratio_n3.value : ℝ) = 5774 / 10000 := by
  simp [heisenberg_to_sql_ratio_n3]

theorem nagata_four_photon_visibility_value :
    (nagata_four_photon_visibility.value : ℝ) = 82 / 100 := by
  simp [nagata_four_photon_visibility]

theorem nagata_phase_sensitivity_multiple_value :
    (nagata_phase_sensitivity_multiple.value : ℝ) = 13 / 10 := by
  simp [nagata_phase_sensitivity_multiple]

theorem metrology_benchmarks_positive :
    (0 : ℝ) < (heisenberg_to_sql_ratio_n4.value : ℝ) ∧
    (0 : ℝ) < (heisenberg_to_sql_ratio_n3.value : ℝ) ∧
    (0 : ℝ) < (nagata_four_photon_visibility.value : ℝ) ∧
    (0 : ℝ) < (nagata_phase_sensitivity_multiple.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [heisenberg_to_sql_ratio_n4]
  · simp [heisenberg_to_sql_ratio_n3]
  · simp [nagata_four_photon_visibility]
  · simp [nagata_phase_sensitivity_multiple]

theorem heisenberg_ratio_decreasing :
    (heisenberg_to_sql_ratio_n4.value : ℝ) <
    (heisenberg_to_sql_ratio_n3.value : ℝ) := by
  simp [heisenberg_to_sql_ratio_n4, heisenberg_to_sql_ratio_n3]
  norm_num

inductive HeisenbergSQLRatioN4Test : Type
inductive HeisenbergSQLRatioN3Test : Type
inductive NagataVisibilityTest : Type
inductive NagataSensitivityTest : Type

noncomputable instance : TestablePrediction HeisenbergSQLRatioN4Test where
  theoreticalBound := Set.Icc (4999 / 10000) (5001 / 10000)
  measurement := heisenberg_to_sql_ratio_n4

noncomputable instance : TestablePrediction HeisenbergSQLRatioN3Test where
  theoreticalBound := Set.Icc (5773 / 10000) (5775 / 10000)
  measurement := heisenberg_to_sql_ratio_n3

noncomputable instance : TestablePrediction NagataVisibilityTest where
  theoreticalBound := Set.Icc (7071 / 10000) 1
  measurement := nagata_four_photon_visibility

noncomputable instance : TestablePrediction NagataSensitivityTest where
  theoreticalBound := Set.Icc 1 2
  measurement := nagata_phase_sensitivity_multiple

theorem heisenbergSQLRatioN4Test_consistent :
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) := by
  change heisenberg_to_sql_ratio_n4.consistentWith
    (Set.Icc (4999 / 10000) (5001 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [heisenberg_to_sql_ratio_n4] <;> norm_num

theorem heisenbergSQLRatioN3Test_consistent :
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) := by
  change heisenberg_to_sql_ratio_n3.consistentWith
    (Set.Icc (5773 / 10000) (5775 / 10000))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [heisenberg_to_sql_ratio_n3] <;> norm_num

noncomputable def glmHeisenbergSqlRatio (N : ℕ) : ℝ := 1 / Real.sqrt N

theorem heisenberg_to_sql_ratio_n4_matches_derived :
    glmHeisenbergSqlRatio 4 = (heisenberg_to_sql_ratio_n4.value : ℝ) := by
  rw [heisenberg_to_sql_ratio_n4_value]
  simp only [glmHeisenbergSqlRatio, Nat.cast_ofNat]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

theorem heisenberg_to_sql_ratio_n3_matches_derived :
    glmHeisenbergSqlRatio 3 ∈ Set.Icc (5773 / 10000 : ℝ) (5775 / 10000) ∧
      TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) := by
  refine ⟨?_, heisenbergSQLRatioN3Test_consistent⟩
  have hs : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h_lo : (17320 / 10000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h_hi : Real.sqrt 3 ≤ (17321 / 10000 : ℝ) :=
    le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  simp only [glmHeisenbergSqlRatio, Nat.cast_ofNat, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hs]; linarith [h_hi]
  · rw [div_le_iff₀ hs]; linarith [h_lo]

theorem nagataVisibilityTest_consistent :
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) := by
  change nagata_four_photon_visibility.consistentWith
    (Set.Icc (7071 / 10000) 1)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [nagata_four_photon_visibility] <;> norm_num

theorem nagataSensitivityTest_consistent :
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  change nagata_phase_sensitivity_multiple.consistentWith (Set.Icc 1 2)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [nagata_phase_sensitivity_multiple] <;> norm_num

theorem nagata_strictly_above_sql :
    (1 : ℝ) < (nagata_phase_sensitivity_multiple.value : ℝ) -
              nagata_phase_sensitivity_multiple.uncertainty := by
  simp [nagata_phase_sensitivity_multiple]
  norm_num

theorem nagata_strictly_below_heisenberg :
    (nagata_phase_sensitivity_multiple.value : ℝ) +
      nagata_phase_sensitivity_multiple.uncertainty < 2 := by
  simp [nagata_phase_sensitivity_multiple]
  norm_num

theorem nagata_visibility_above_threshold :
    (7071 / 10000 : ℝ) ≤
    (nagata_four_photon_visibility.value : ℝ) -
      nagata_four_photon_visibility.uncertainty := by
  simp [nagata_four_photon_visibility]
  norm_num

theorem supra_heisenberg_falsified :
    ¬ (nagata_phase_sensitivity_multiple.consistentWith
        (Set.Ici (4 : ℝ))) := by
  intro hc
  have hval : (nagata_phase_sensitivity_multiple.value : ℝ) ∈
      nagata_phase_sensitivity_multiple.interval :=
    nagata_phase_sensitivity_multiple.value_mem_interval
  have hin : (nagata_phase_sensitivity_multiple.value : ℝ) ∈
      Set.Ici (4 : ℝ) := hc hval
  simp [Set.mem_Ici, nagata_phase_sensitivity_multiple] at hin
  norm_num at hin

theorem perfect_visibility_falsified :
    ¬ (nagata_four_photon_visibility.consistentWith
        (Set.Ici (99 / 100 : ℝ))) := by
  intro hc
  have hval : (nagata_four_photon_visibility.value : ℝ) ∈
      nagata_four_photon_visibility.interval :=
    nagata_four_photon_visibility.value_mem_interval
  have hin : (nagata_four_photon_visibility.value : ℝ) ∈
      Set.Ici (99 / 100 : ℝ) := hc hval
  simp [Set.mem_Ici, nagata_four_photon_visibility] at hin
  norm_num at hin

theorem nagata_long_chain_quantum_metrology_1sigma_rectangle :
    (1 : ℝ) < (nagata_phase_sensitivity_multiple.value : ℝ) -
      (nagata_phase_sensitivity_multiple.uncertainty : ℝ) ∧
    (nagata_phase_sensitivity_multiple.value : ℝ) +
      (nagata_phase_sensitivity_multiple.uncertainty : ℝ) < 2 ∧
    (7071 / 10000 : ℝ) ≤
      (nagata_four_photon_visibility.value : ℝ) -
      (nagata_four_photon_visibility.uncertainty : ℝ) ∧
    (heisenberg_to_sql_ratio_n4.value : ℝ) = 5 / 10 :=
  ⟨nagata_strictly_above_sql,
   nagata_strictly_below_heisenberg,
   nagata_visibility_above_threshold,
   heisenberg_to_sql_ratio_n4_value⟩

theorem glmHeisenbergSqlRatio_strictAnti {m n : ℕ} (hm : 0 < m) (h : m < n) :
    glmHeisenbergSqlRatio n < glmHeisenbergSqlRatio m := by
  unfold glmHeisenbergSqlRatio
  have hm' : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast hm)
  have hsqrt : Real.sqrt m < Real.sqrt n := by
    apply Real.sqrt_lt_sqrt (by positivity)
    exact_mod_cast h
  exact one_div_lt_one_div_of_lt hm' hsqrt

theorem glm_ratio_4_lt_3 :
    glmHeisenbergSqlRatio 4 < glmHeisenbergSqlRatio 3 :=
  glmHeisenbergSqlRatio_strictAnti (by norm_num) (by norm_num)

theorem nagata_visibility_exact_threshold_matches_derived :
    nagata_four_photon_visibility.consistentWith (Set.Icc (1 / Real.sqrt 2) 1) ∧
    Set.Icc (1 / Real.sqrt 2) (1 : ℝ) ⊆ Set.Icc (7071 / 10000 : ℝ) 1 ∧
    (7071 / 10000 : ℝ) ≤ 1 / Real.sqrt 2 ∧
    1 / Real.sqrt 2 < 7072 / 10000 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_lo : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h_hi : Real.sqrt 2 ≤ (141422 / 100000 : ℝ) :=
    le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  have h3 : (7071 / 10000 : ℝ) ≤ 1 / Real.sqrt 2 := by
    rw [le_div_iff₀ hs]
    linarith [h_hi]
  have h4 : (1 : ℝ) / Real.sqrt 2 < 7072 / 10000 := by
    rw [div_lt_iff₀ hs]
    linarith [h_lo]
  refine ⟨?_, Set.Icc_subset_Icc h3 le_rfl, h3, h4⟩
  rw [Measurement.consistentWith_Icc_iff]
  constructor
  ·
    simp only [nagata_four_photon_visibility]; push_cast; linarith [h4]
  ·
    simp only [nagata_four_photon_visibility]; push_cast; norm_num

theorem inv_sqrt_two_lt_rat {r : ℚ} (h : (100000 : ℚ) < 141421 * r) :
    1 / Real.sqrt 2 < (r : ℝ) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_lo : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have hr : (100000 : ℝ) < 141421 * (r : ℝ) := by exact_mod_cast h
  have hrpos : (0 : ℝ) < (r : ℝ) := by linarith
  have hstep : (r : ℝ) * (141421 / 100000) ≤ (r : ℝ) * Real.sqrt 2 :=
    mul_le_mul_of_nonneg_left h_lo (le_of_lt hrpos)
  rw [div_lt_iff₀ hs]
  linarith

theorem half_le_inv_sqrt_two : (1 : ℝ) / 2 ≤ 1 / Real.sqrt 2 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h_hi : Real.sqrt 2 ≤ (141422 / 100000 : ℝ) :=
    le_of_lt ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num))
  exact one_div_le_one_div_of_le hs (by linarith)

def beatsSubSQLThresholdN4 (q : ℚ) : Prop :=
  1 / Real.sqrt 2 < (q : ℝ) ∧ (q : ℝ) ≤ 1

def nagataSubSQLDischarge : EmpiricalDischarge beatsSubSQLThresholdN4 where
  lo := 71 / 100
  hi := 1
  derivation := by
    intro q hlo hhi
    unfold beatsSubSQLThresholdN4
    refine ⟨inv_sqrt_two_lt_rat (by linarith), ?_⟩
    exact_mod_cast hhi
  refutable := ⟨1 / 2, by
    unfold beatsSubSQLThresholdN4
    rintro ⟨h, -⟩
    have hcast : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [hcast] at h
    linarith [half_le_inv_sqrt_two]⟩
  notTheWindow := ⟨177 / 250, Or.inl (by norm_num), by
    unfold beatsSubSQLThresholdN4
    refine ⟨inv_sqrt_two_lt_rat (by norm_num), ?_⟩
    push_cast
    norm_num⟩
  datum := nagata_four_photon_visibility
  cited := by unfold nagata_four_photon_visibility; simp
  resolved := by unfold nagata_four_photon_visibility; norm_num
  evidence := by
    unfold Measurement.withinBandQ nagata_four_photon_visibility; norm_num
  slackFactor := 5 / 2
  discriminating := by unfold nagata_four_photon_visibility; norm_num

theorem nagata_beats_subSQL_threshold :
    beatsSubSQLThresholdN4 nagata_four_photon_visibility.value :=
  nagataSubSQLDischarge.discharge

example : 1 / Real.sqrt 2 < (nagata_four_photon_visibility.value : ℝ) :=
  nagata_beats_subSQL_threshold.1

theorem nagata_sensitivity_glm_ceiling_matches_derived :
    glmHeisenbergSqlRatio 1 = 1 ∧
    (glmHeisenbergSqlRatio 4)⁻¹ = 2 ∧
    nagata_phase_sensitivity_multiple.consistentWith
      (Set.Icc (glmHeisenbergSqlRatio 1) (glmHeisenbergSqlRatio 4)⁻¹) ∧
    (nagata_phase_sensitivity_multiple.value - nagata_phase_sensitivity_multiple.uncertainty) - 1 =
      1 / 5 ∧
    2 - (nagata_phase_sensitivity_multiple.value + nagata_phase_sensitivity_multiple.uncertainty) =
      3 / 5 := by
  have h1 : glmHeisenbergSqlRatio 1 = 1 := by
    simp [glmHeisenbergSqlRatio]
  have h4 : (glmHeisenbergSqlRatio 4)⁻¹ = 2 := by
    rw [heisenberg_to_sql_ratio_n4_matches_derived, heisenberg_to_sql_ratio_n4_value]
    norm_num
  refine ⟨h1, h4, ?_,
          by simp [nagata_phase_sensitivity_multiple]; norm_num,
          by simp [nagata_phase_sensitivity_multiple]; norm_num⟩
  rw [h1, h4]
  exact nagataSensitivityTest_consistent

theorem glm_scaling_chain_and_disjoint_ratios_matches_derived :
    glmHeisenbergSqlRatio 4 < glmHeisenbergSqlRatio 3 ∧
    glmHeisenbergSqlRatio 3 < glmHeisenbergSqlRatio 2 ∧
    glmHeisenbergSqlRatio 2 < glmHeisenbergSqlRatio 1 ∧
    heisenberg_to_sql_ratio_n4.disjointFrom heisenberg_to_sql_ratio_n3 ∧
    nagata_four_photon_visibility.consistentWith
      (Set.Icc (glmHeisenbergSqlRatio 2) (glmHeisenbergSqlRatio 1)) := by
  refine ⟨glmHeisenbergSqlRatio_strictAnti (by norm_num) (by norm_num),
          glmHeisenbergSqlRatio_strictAnti (by norm_num) (by norm_num),
          glmHeisenbergSqlRatio_strictAnti (by norm_num) (by norm_num),
          Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [heisenberg_to_sql_ratio_n4, heisenberg_to_sql_ratio_n3]; norm_num),
          ?_⟩
  have h1 : glmHeisenbergSqlRatio 1 = 1 := by simp [glmHeisenbergSqlRatio]
  have h2 : glmHeisenbergSqlRatio 2 = 1 / Real.sqrt 2 := by simp [glmHeisenbergSqlRatio]
  rw [h1, h2]
  exact nagata_visibility_exact_threshold_matches_derived.1

theorem glm_variance_ratio_law_matches_derived :
    (∀ N : ℕ, glmHeisenbergSqlRatio N ^ 2 = 1 / (N : ℝ)) ∧
    glmHeisenbergSqlRatio 4 ^ 2 = (heisenberg_to_sql_ratio_n4.value : ℝ) ^ 2 ∧
    glmHeisenbergSqlRatio 3 ^ 2 = 1 / 3 ∧
    glmHeisenbergSqlRatio 2 ^ 2 = 1 / 2 ∧
    |(heisenberg_to_sql_ratio_n3.value : ℝ) ^ 2 - glmHeisenbergSqlRatio 3 ^ 2| < 6 / 100000 := by
  have hsq : ∀ N : ℕ, glmHeisenbergSqlRatio N ^ 2 = 1 / (N : ℝ) := by
    intro N
    unfold glmHeisenbergSqlRatio
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg N)]
  refine ⟨hsq, ?_, by rw [hsq]; norm_num, by rw [hsq]; norm_num, ?_⟩
  · rw [heisenberg_to_sql_ratio_n4_matches_derived]
  · rw [hsq 3, heisenberg_to_sql_ratio_n3_value, abs_lt]
    constructor <;> norm_num

theorem nagata_discharge_corners_and_slack_matches_derived :
    beatsSubSQLThresholdN4 nagata_four_photon_visibility.value ∧
    beatsSubSQLThresholdN4
      (nagata_four_photon_visibility.value - nagata_four_photon_visibility.uncertainty) ∧
    beatsSubSQLThresholdN4
      (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty) ∧
    (nagataSubSQLDischarge.hi - nagataSubSQLDischarge.lo) /
      (2 * nagata_four_photon_visibility.uncertainty) = 29 / 12 ∧
    glmHeisenbergSqlRatio 2 <
      (nagata_four_photon_visibility.value : ℝ) - nagata_four_photon_visibility.uncertainty := by
  have h := empirical_discharge_window_consistency_matches_derived nagataSubSQLDischarge
  refine ⟨h.2.1, h.2.2.1, h.2.2.2.1,
          by unfold nagataSubSQLDischarge nagata_four_photon_visibility; norm_num,
          ?_⟩
  have hlo := h.2.2.1.1
  simp only [glmHeisenbergSqlRatio, Nat.cast_ofNat]
  push_cast at hlo
  exact hlo

theorem glm_quadruple_photon_halving_and_n4_n3_ratio_matches_derived :
    (∀ N : ℕ, glmHeisenbergSqlRatio (4 * N) = (1 / 2) * glmHeisenbergSqlRatio N) ∧
    glmHeisenbergSqlRatio 4 = (1 / 2) * glmHeisenbergSqlRatio 1 ∧
    glmHeisenbergSqlRatio 8 = (1 / 2) * glmHeisenbergSqlRatio 2 ∧
    heisenberg_to_sql_ratio_n3.value / heisenberg_to_sql_ratio_n4.value = 2887 / 2500 ∧
    (heisenberg_to_sql_ratio_n3.value - heisenberg_to_sql_ratio_n3.uncertainty) -
      (heisenberg_to_sql_ratio_n4.value + heisenberg_to_sql_ratio_n4.uncertainty) = 193 / 2500 := by
  have hquad : ∀ N : ℕ, glmHeisenbergSqlRatio (4 * N) = (1 / 2) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4, ← one_div_mul_one_div]
  refine ⟨hquad, hquad 1, hquad 2,
          by simp [heisenberg_to_sql_ratio_n3, heisenberg_to_sql_ratio_n4]; norm_num,
          by simp [heisenberg_to_sql_ratio_n3, heisenberg_to_sql_ratio_n4]; norm_num⟩

theorem nagata_visibility_and_sensitivity_combined_margins_matches_derived :
    nagata_four_photon_visibility.disjointFrom nagata_phase_sensitivity_multiple ∧
    (nagata_phase_sensitivity_multiple.value - nagata_phase_sensitivity_multiple.uncertainty) -
      (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty) = 8 / 25 ∧
    1 - (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty) =
      2 * nagata_four_photon_visibility.uncertainty ∧
    (nagata_phase_sensitivity_multiple.value : ℝ) / (glmHeisenbergSqlRatio 4)⁻¹ = 13 / 20 ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨Measurement.disjointFrom_of_upper_lt_lower _ _
            (by simp [nagata_four_photon_visibility, nagata_phase_sensitivity_multiple]; norm_num),
          by simp [nagata_four_photon_visibility, nagata_phase_sensitivity_multiple]; norm_num,
          by simp [nagata_four_photon_visibility]; norm_num,
          ?_,
          nagataVisibilityTest_consistent,
          nagataSensitivityTest_consistent⟩
  rw [nagata_sensitivity_glm_ceiling_matches_derived.2.1]
  simp [nagata_phase_sensitivity_multiple]
  norm_num

theorem glm_s998_nine_photon_trisection_and_n9_ratio_matches_derived :
    (∀ N : ℕ, glmHeisenbergSqlRatio (9 * N) = (1 / 3 : ℝ) * glmHeisenbergSqlRatio N) ∧
    glmHeisenbergSqlRatio 9 = 1 / 3 ∧
    glmHeisenbergSqlRatio 36 = 1 / 6 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 3 = 1 / 6 ∧
    heisenberg_to_sql_ratio_n3.value - heisenberg_to_sql_ratio_n4.value = 387 / 5000 ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) := by
  have h9 : Real.sqrt 9 = 3 := by
    have : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have htri : ∀ N : ℕ, glmHeisenbergSqlRatio (9 * N) = (1 / 3 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 9), h9, ← one_div_mul_one_div]
  have h1 : glmHeisenbergSqlRatio 1 = 1 := by
    unfold glmHeisenbergSqlRatio
    simp
  have h9_val : glmHeisenbergSqlRatio 9 = 1 / 3 := by
    have h := htri 1
    simpa [h1] using h
  have h36_val : glmHeisenbergSqlRatio 36 = 1 / 6 := by
    have h := htri 4
    norm_num at h
    rw [h, heisenberg_to_sql_ratio_n4_matches_derived]
    simp [heisenberg_to_sql_ratio_n4]
    norm_num
  refine ⟨htri, h9_val, h36_val,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          by simp [heisenberg_to_sql_ratio_n3, heisenberg_to_sql_ratio_n4]; norm_num,
          heisenbergSQLRatioN4Test_consistent,
          heisenbergSQLRatioN3Test_consistent⟩

theorem nagata_s998_visibility_to_threshold_ratio_and_sensitivity_midpoint_matches_derived :
    nagata_four_photon_visibility.value / nagataSubSQLDischarge.lo = 82 / 71 ∧
    nagata_four_photon_visibility.value - nagataSubSQLDischarge.lo = 11 / 100 ∧
    (3 / 2 : ℚ) - nagata_phase_sensitivity_multiple.value =
      2 * nagata_phase_sensitivity_multiple.uncertainty ∧
    nagata_phase_sensitivity_multiple.uncertainty /
      nagata_four_photon_visibility.uncertainty = 5 / 3 ∧
    beatsSubSQLThresholdN4 nagata_four_photon_visibility.value ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨by simp [nagata_four_photon_visibility, nagataSubSQLDischarge]; norm_num,
          by simp [nagata_four_photon_visibility, nagataSubSQLDischarge]; norm_num,
          by simp [nagata_phase_sensitivity_multiple]; norm_num,
          by simp [nagata_phase_sensitivity_multiple, nagata_four_photon_visibility]; norm_num,
          nagata_beats_subSQL_threshold,
          nagataVisibilityTest_consistent,
          nagataSensitivityTest_consistent⟩

theorem glm_s1002_sixteen_photon_quartering_and_n16_n25_ratios_matches_derived :
    (∀ N : ℕ, glmHeisenbergSqlRatio (16 * N) = (1 / 4 : ℝ) * glmHeisenbergSqlRatio N) ∧
    (∀ N : ℕ, glmHeisenbergSqlRatio (25 * N) = (1 / 5 : ℝ) * glmHeisenbergSqlRatio N) ∧
    glmHeisenbergSqlRatio 16 = 1 / 4 ∧
    glmHeisenbergSqlRatio 25 = 1 / 5 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 4 = 1 / 4 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 5 = 3 / 10 ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) := by
  have h16 : Real.sqrt 16 = 4 := by
    have : (16 : ℝ) = 4 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have h25 : Real.sqrt 25 = 5 := by
    have : (25 : ℝ) = 5 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hquar : ∀ N : ℕ, glmHeisenbergSqlRatio (16 * N) = (1 / 4 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16), h16, ← one_div_mul_one_div]
  have hfifth : ∀ N : ℕ, glmHeisenbergSqlRatio (25 * N) = (1 / 5 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 25), h25, ← one_div_mul_one_div]
  have h1 : glmHeisenbergSqlRatio 1 = 1 := by
    unfold glmHeisenbergSqlRatio
    simp
  have h16_val : glmHeisenbergSqlRatio 16 = 1 / 4 := by
    have h := hquar 1
    simpa [h1] using h
  have h25_val : glmHeisenbergSqlRatio 25 = 1 / 5 := by
    have h := hfifth 1
    simpa [h1] using h
  refine ⟨hquar, hfifth, h16_val, h25_val,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          heisenbergSQLRatioN4Test_consistent,
          heisenbergSQLRatioN3Test_consistent⟩

theorem nagata_s1002_visibility_discharge_span_ratio_and_sensitivity_zscore_matches_derived :
    (nagataSubSQLDischarge.hi - nagataSubSQLDischarge.lo) /
      (2 * nagata_four_photon_visibility.uncertainty) = 29 / 12 ∧
    nagataSubSQLDischarge.slackFactor - 29 / 12 = 1 / 12 ∧
    nagata_phase_sensitivity_multiple.value - 1 =
      3 * nagata_phase_sensitivity_multiple.uncertainty ∧
    2 - nagata_phase_sensitivity_multiple.value =
      7 * nagata_phase_sensitivity_multiple.uncertainty ∧
    beatsSubSQLThresholdN4 nagata_four_photon_visibility.value ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨by simp [nagataSubSQLDischarge, nagata_four_photon_visibility]; norm_num,
          by simp [nagataSubSQLDischarge]; norm_num,
          by simp [nagata_phase_sensitivity_multiple]; norm_num,
          by simp [nagata_phase_sensitivity_multiple]; norm_num,
          nagata_beats_subSQL_threshold,
          nagataVisibilityTest_consistent,
          nagataSensitivityTest_consistent⟩

theorem glm_s1006_thirty_six_photon_sixth_and_n36_n49_ratios_matches_derived :
    (∀ N : ℕ, glmHeisenbergSqlRatio (36 * N) = (1 / 6 : ℝ) * glmHeisenbergSqlRatio N) ∧
    (∀ N : ℕ, glmHeisenbergSqlRatio (49 * N) = (1 / 7 : ℝ) * glmHeisenbergSqlRatio N) ∧
    glmHeisenbergSqlRatio 36 = 1 / 6 ∧
    glmHeisenbergSqlRatio 49 = 1 / 7 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 6 = 1 / 3 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 7 = 5 / 14 ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) := by
  have h36 : Real.sqrt 36 = 6 := by
    have : (36 : ℝ) = 6 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have h49 : Real.sqrt 49 = 7 := by
    have : (49 : ℝ) = 7 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hsixth : ∀ N : ℕ, glmHeisenbergSqlRatio (36 * N) = (1 / 6 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 36), h36, ← one_div_mul_one_div]
  have hseventh : ∀ N : ℕ, glmHeisenbergSqlRatio (49 * N) = (1 / 7 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 49), h49, ← one_div_mul_one_div]
  have h1 : glmHeisenbergSqlRatio 1 = 1 := by
    unfold glmHeisenbergSqlRatio
    simp
  have h36_val : glmHeisenbergSqlRatio 36 = 1 / 6 := by
    have h := hsixth 1
    simpa [h1] using h
  have h49_val : glmHeisenbergSqlRatio 49 = 1 / 7 := by
    have h := hseventh 1
    simpa [h1] using h
  refine ⟨hsixth, hseventh, h36_val, h49_val,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          heisenbergSQLRatioN4Test_consistent,
          heisenbergSQLRatioN3Test_consistent⟩

theorem nagata_s1006_visibility_window_asymmetry_and_sensitivity_corner_ratios_matches_derived :
    nagataSubSQLDischarge.hi - nagata_four_photon_visibility.value =
      3 * nagata_four_photon_visibility.uncertainty ∧
    nagata_four_photon_visibility.value - nagataSubSQLDischarge.lo =
      (11 / 6) * nagata_four_photon_visibility.uncertainty ∧
    (nagataSubSQLDischarge.hi - nagata_four_photon_visibility.value) /
      (nagata_four_photon_visibility.value - nagataSubSQLDischarge.lo) = 18 / 11 ∧
    (nagata_phase_sensitivity_multiple.value + nagata_phase_sensitivity_multiple.uncertainty) /
      (nagata_phase_sensitivity_multiple.value - nagata_phase_sensitivity_multiple.uncertainty) =
      7 / 6 ∧
    (nagata_phase_sensitivity_multiple.value - nagata_phase_sensitivity_multiple.uncertainty) *
      (nagata_phase_sensitivity_multiple.value + nagata_phase_sensitivity_multiple.uncertainty) =
      42 / 25 ∧
    beatsSubSQLThresholdN4 nagata_four_photon_visibility.value ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨by simp [nagataSubSQLDischarge, nagata_four_photon_visibility]; norm_num,
          by simp [nagataSubSQLDischarge, nagata_four_photon_visibility]; norm_num,
          by simp [nagataSubSQLDischarge, nagata_four_photon_visibility]; norm_num,
          by simp [nagata_phase_sensitivity_multiple]; norm_num,
          by simp [nagata_phase_sensitivity_multiple]; norm_num,
          nagata_beats_subSQL_threshold,
          nagataVisibilityTest_consistent,
          nagataSensitivityTest_consistent⟩

theorem glm_s1010_n64_n81_scaling_matches_derived :
    (∀ N : ℕ, glmHeisenbergSqlRatio (64 * N) = (1 / 8 : ℝ) * glmHeisenbergSqlRatio N) ∧
    (∀ N : ℕ, glmHeisenbergSqlRatio (81 * N) = (1 / 9 : ℝ) * glmHeisenbergSqlRatio N) ∧
    glmHeisenbergSqlRatio 64 = 1 / 8 ∧
    glmHeisenbergSqlRatio 81 = 1 / 9 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 8 = 3 / 8 ∧
    heisenberg_to_sql_ratio_n4.value - 1 / 9 = 7 / 18 ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN4Test) ∧
    TestablePrediction.isConsistent (alpha := HeisenbergSQLRatioN3Test) := by
  have h64 : Real.sqrt 64 = 8 := by
    have : (64 : ℝ) = 8 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have h81 : Real.sqrt 81 = 9 := by
    have : (81 : ℝ) = 9 ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have heighth : ∀ N : ℕ, glmHeisenbergSqlRatio (64 * N) = (1 / 8 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 64), h64, ← one_div_mul_one_div]
  have hninth : ∀ N : ℕ, glmHeisenbergSqlRatio (81 * N) = (1 / 9 : ℝ) * glmHeisenbergSqlRatio N := by
    intro N
    unfold glmHeisenbergSqlRatio
    push_cast
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 81), h81, ← one_div_mul_one_div]
  have h1 : glmHeisenbergSqlRatio 1 = 1 := by
    unfold glmHeisenbergSqlRatio
    simp
  have h64_val : glmHeisenbergSqlRatio 64 = 1 / 8 := by
    have h := heighth 1
    simpa [h1] using h
  have h81_val : glmHeisenbergSqlRatio 81 = 1 / 9 := by
    have h := hninth 1
    simpa [h1] using h
  refine ⟨heighth, hninth, h64_val, h81_val,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          by simp [heisenberg_to_sql_ratio_n4]; norm_num,
          heisenbergSQLRatioN4Test_consistent,
          heisenbergSQLRatioN3Test_consistent⟩

theorem nagata_s1010_corner_ratios_matches_derived :
    (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty) /
      (nagata_four_photon_visibility.value - nagata_four_photon_visibility.uncertainty) =
      22 / 19 ∧
    (nagata_four_photon_visibility.value - nagata_four_photon_visibility.uncertainty) *
      (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty) =
      418 / 625 ∧
    (nagata_four_photon_visibility.value - nagata_four_photon_visibility.uncertainty) -
      nagataSubSQLDischarge.lo = 1 / 20 ∧
    nagataSubSQLDischarge.hi -
      (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty) =
      3 / 25 ∧
    (nagataSubSQLDischarge.hi -
      (nagata_four_photon_visibility.value + nagata_four_photon_visibility.uncertainty)) /
      ((nagata_four_photon_visibility.value - nagata_four_photon_visibility.uncertainty) -
        nagataSubSQLDischarge.lo) = 12 / 5 ∧
    beatsSubSQLThresholdN4 nagata_four_photon_visibility.value ∧
    TestablePrediction.isConsistent (alpha := NagataVisibilityTest) ∧
    TestablePrediction.isConsistent (alpha := NagataSensitivityTest) := by
  refine ⟨by simp [nagata_four_photon_visibility]; norm_num,
          by simp [nagata_four_photon_visibility]; norm_num,
          by simp [nagata_four_photon_visibility, nagataSubSQLDischarge]; norm_num,
          by simp [nagata_four_photon_visibility, nagataSubSQLDischarge]; norm_num,
          by simp [nagata_four_photon_visibility, nagataSubSQLDischarge]; norm_num,
          nagata_beats_subSQL_threshold,
          nagataVisibilityTest_consistent,
          nagataSensitivityTest_consistent⟩

assert_pure_kernel heisenberg_to_sql_ratio_n4_matches_derived
assert_pure_kernel heisenberg_to_sql_ratio_n3_matches_derived
assert_pure_kernel nagata_visibility_exact_threshold_matches_derived
assert_pure_kernel nagata_sensitivity_glm_ceiling_matches_derived
assert_pure_kernel glm_scaling_chain_and_disjoint_ratios_matches_derived
assert_pure_kernel glm_variance_ratio_law_matches_derived
assert_pure_kernel nagata_discharge_corners_and_slack_matches_derived
assert_pure_kernel glm_quadruple_photon_halving_and_n4_n3_ratio_matches_derived
assert_pure_kernel nagata_visibility_and_sensitivity_combined_margins_matches_derived
assert_pure_kernel glm_s998_nine_photon_trisection_and_n9_ratio_matches_derived
assert_pure_kernel nagata_s998_visibility_to_threshold_ratio_and_sensitivity_midpoint_matches_derived
assert_pure_kernel glm_s1002_sixteen_photon_quartering_and_n16_n25_ratios_matches_derived
assert_pure_kernel nagata_s1002_visibility_discharge_span_ratio_and_sensitivity_zscore_matches_derived
assert_pure_kernel glm_s1006_thirty_six_photon_sixth_and_n36_n49_ratios_matches_derived
assert_pure_kernel nagata_s1006_visibility_window_asymmetry_and_sensitivity_corner_ratios_matches_derived
assert_pure_kernel glm_s1010_n64_n81_scaling_matches_derived
assert_pure_kernel nagata_s1010_corner_ratios_matches_derived

end PhysProof
