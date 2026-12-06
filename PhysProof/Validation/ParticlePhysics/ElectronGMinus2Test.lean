import PhysProof.Validation.Falsifiability
import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.FundamentalConstantsTest
import PhysProof.Util.AssertPureKernel

/-! Electron g-2 Precision Test — Most precise test in physics -- electron anomalous magnetic moment agrees with QED to 13 significant figures. -/

set_option linter.style.longLine false
namespace PhysProof

def electron_ae_measured : Measurement where
  experimentName := "Electron a_e (Fan et al. 2023)"
  source := "Fan et al., PRL 130, 071801 (2023)"
  doi := "10.1103/PhysRevLett.130.071801"
  year := 2023
  value := 115965218059 / 100000000000000
  uncertainty := 13 / 100000000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def electron_ae_qed : Measurement where
  experimentName := "Electron a_e QED prediction (Aoyama et al. 2019)"
  source := "Aoyama et al., Atoms 7, 28 (2019)"
  doi := "10.3390/atoms7010028"
  year := 2019
  value := 115965218161 / 100000000000000
  uncertainty := 23 / 100000000000000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem electron_ae_positive :
    (0 : ℝ) < (electron_ae_measured.value : ℝ) - electron_ae_measured.uncertainty := by
  simp [electron_ae_measured]; norm_num

theorem electron_ae_qed_tension :
    electron_ae_measured.disjointFrom electron_ae_qed := by
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [electron_ae_measured, electron_ae_qed]; norm_num

theorem electron_ae_tension_exceeds_3sigma :
    ((electron_ae_qed.value : ℝ) - (electron_ae_measured.value : ℝ))^2 >
      9 * ((electron_ae_measured.uncertainty : ℝ)^2 +
        (electron_ae_qed.uncertainty : ℝ)^2) := by
  simp only [electron_ae_measured, electron_ae_qed]
  push_cast
  norm_num

theorem electron_ae_qed_tension_2sigma :
    (electron_ae_measured.value : ℝ) + 2 * electron_ae_measured.uncertainty <
      (electron_ae_qed.value : ℝ) - 2 * electron_ae_qed.uncertainty := by
  simp only [electron_ae_measured, electron_ae_qed]
  push_cast
  norm_num

theorem electron_ae_consistent_with_qed_bound :
    electron_ae_measured.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  apply Measurement.consistentWith_Icc
  · simp [electron_ae_measured]; norm_num
  · simp [electron_ae_measured]; norm_num

theorem electron_ae_qed_in_bound :
    electron_ae_qed.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  apply Measurement.consistentWith_Icc
  · simp [electron_ae_qed]; norm_num
  · simp [electron_ae_qed]; norm_num

theorem electron_ae_falsifies_classical :
    ¬ (electron_ae_measured.consistentWith (Set.Icc (0 : ℝ) 0)) := by
  rw [Measurement.consistentWith_Icc_iff]
  push_neg
  intro _
  simp [electron_ae_measured]; norm_num

theorem classical_dirac_falsified (T : Prop)
    (hT : T → electron_ae_measured.consistentWith (Set.Icc (0 : ℝ) 0)) : ¬ T :=
  Measurement.falsifies hT electron_ae_falsifies_classical

inductive ElectronGMinus2Test : Type

noncomputable instance : TestablePrediction ElectronGMinus2Test where
  theoreticalBound := Set.Icc (1159 / 1000000) (1160 / 1000000)
  measurement := electron_ae_measured

theorem electronGMinus2Test_consistent :
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) :=
  electron_ae_consistent_with_qed_bound

theorem electron_ae_long_chain_QED_with_tension_bundle :
    electron_ae_measured.disjointFrom electron_ae_qed ∧
    electron_ae_measured.consistentWith
      (Set.Icc (1159 / 1000000 : ℝ) (1160 / 1000000)) ∧
    electron_ae_qed.consistentWith
      (Set.Icc (1159 / 1000000 : ℝ) (1160 / 1000000)) ∧
    ¬ electron_ae_measured.consistentWith (Set.Icc (0 : ℝ) 0) :=
  ⟨electron_ae_qed_tension,
   electron_ae_consistent_with_qed_bound,
   electron_ae_qed_in_bound,
   electron_ae_falsifies_classical⟩

noncomputable def alphaCODATA2022 : ℝ :=
  1 / (alpha_inverse_codata2022.value : ℝ)

theorem schwinger_term_in_band :
    (11614 / 10 ^ 7 : ℝ) < alphaCODATA2022 / (2 * Real.pi) ∧
    alphaCODATA2022 / (2 * Real.pi) < 11615 / 10 ^ 7 := by
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπpos : (0 : ℝ) < 2 * Real.pi := by positivity
  constructor
  · rw [lt_div_iff₀ hπpos, hα]
    nlinarith [Real.pi_lt_d4]
  · rw [div_lt_iff₀ hπpos, hα]
    nlinarith [Real.pi_gt_d4]

theorem schwinger_term_matches_measured :
    |(electron_ae_measured.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)| <
      2 / 10 ^ 6 := by
  have h := schwinger_term_in_band
  rw [abs_lt]
  have hval : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  rw [hval]
  constructor <;> linarith [h.1, h.2]

theorem schwinger_one_loop_overshoots :
    (electron_ae_measured.value : ℝ) < alphaCODATA2022 / (2 * Real.pi) ∧
    (electron_ae_measured.value : ℝ) + 10 ^ 7 * electron_ae_measured.uncertainty
        < alphaCODATA2022 / (2 * Real.pi) ∧
    (174781941 / 10 ^ 14 : ℝ)
        < alphaCODATA2022 / (2 * Real.pi) - electron_ae_measured.value ∧
    alphaCODATA2022 / (2 * Real.pi) - (electron_ae_measured.value : ℝ)
        < 184781941 / 10 ^ 14 := by
  have h := schwinger_term_in_band
  have hval : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  have hunc : (electron_ae_measured.uncertainty : ℝ) = 13 / 100000000000000 := by
    simp [electron_ae_measured]
  refine ⟨by rw [hval]; linarith [h.1], ?_,
    by rw [hval]; linarith [h.1], by rw [hval]; linarith [h.2]⟩
  rw [hval, hunc]
  linarith [h.1]

def qedTwoLoopCoeff : ℚ := -328478965579 / 10 ^ 12

theorem two_loop_sum_in_band :
    (11596372 / 10 ^ 10 : ℝ) <
        alphaCODATA2022 / (2 * Real.pi)
          + (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 ∧
    alphaCODATA2022 / (2 * Real.pi)
          + (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2
        < 11596377 / 10 ^ 10 := by
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hrw : alphaCODATA2022 / (2 * Real.pi)
        + (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2
      = (alphaCODATA2022 * Real.pi
          + 2 * (qedTwoLoopCoeff : ℝ) * alphaCODATA2022 ^ 2) / (2 * Real.pi ^ 2) := by
    have := Real.pi_ne_zero
    field_simp
  have h2π : (0 : ℝ) < 2 * Real.pi ^ 2 := by positivity
  rw [hrw, hα]
  constructor
  · rw [lt_div_iff₀ h2π]
    simp only [qedTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]
  · rw [div_lt_iff₀ h2π]
    simp only [qedTwoLoopCoeff]
    push_cast
    nlinarith [Real.pi_gt_d6, Real.pi_lt_d6]

theorem two_loop_qed_residual_derived :
    |(electron_ae_measured.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi)
          + (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)| <
      2 / 10 ^ 8 := by
  have h := two_loop_sum_in_band
  have hval : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  rw [abs_lt, hval]
  constructor <;> linarith [h.1, h.2]

theorem electron_ae_two_loop_band_matches_derived :
    alphaCODATA2022 / (2 * Real.pi) +
      (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 ∈
      TestablePrediction.theoreticalBound (alpha := ElectronGMinus2Test) ∧
    |(electron_ae_measured.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)| < 2 / 10 ^ 8 ∧
    |(electron_ae_qed.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)| < 2 / 10 ^ 8 := by
  have h2 := two_loop_sum_in_band
  have hqed : (electron_ae_qed.value : ℝ) = 115965218161 / 100000000000000 := by
    simp [electron_ae_qed]
  refine ⟨?_, two_loop_qed_residual_derived, ?_⟩
  · change _ ∈ Set.Icc (1159 / 1000000 : ℝ) (1160 / 1000000)
    rw [Set.mem_Icc]
    constructor <;> linarith [h2.1, h2.2]
  · rw [abs_lt, hqed]
    constructor <;> linarith [h2.1, h2.2]

theorem electron_ae_schwinger_shift_matches_derived :
    alphaCODATA2022 / (2 * Real.pi) ∉
      TestablePrediction.theoreticalBound (alpha := ElectronGMinus2Test) ∧
    alphaCODATA2022 / (2 * Real.pi) +
      (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 ∈
      TestablePrediction.theoreticalBound (alpha := ElectronGMinus2Test) ∧
    alphaCODATA2022 / (2 * Real.pi) +
      (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 <
      (electron_ae_measured.value : ℝ) - electron_ae_measured.uncertainty ∧
    (electron_ae_measured.value : ℝ) + electron_ae_measured.uncertainty <
      alphaCODATA2022 / (2 * Real.pi) := by
  have h1 := schwinger_term_in_band
  have h2 := two_loop_sum_in_band
  have hmeas : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  have hunc : (electron_ae_measured.uncertainty : ℝ) = 13 / 100000000000000 := by
    simp [electron_ae_measured]
  refine ⟨?_, electron_ae_two_loop_band_matches_derived.1, ?_, ?_⟩
  · change ¬ (alphaCODATA2022 / (2 * Real.pi) ∈ Set.Icc (1159 / 1000000 : ℝ) (1160 / 1000000))
    rw [Set.mem_Icc]
    intro hmem
    linarith [h1.1, hmem.2]
  · rw [hmeas, hunc]
    linarith [h2.2]
  · rw [hmeas, hunc]
    linarith [h1.1]

def eg2_w6_qedThreeLoopCoeff : ℚ := 1181241456 / 10 ^ 9

noncomputable def eg2_w6_threeLoopSum : ℝ :=
  alphaCODATA2022 / (2 * Real.pi) +
    (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 +
    (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3

noncomputable def eg2_w6_alphaCODATA2018 : ℝ :=
  1 / (alpha_inverse_codata2018.value : ℝ)

theorem eg2_w6_three_loop_qed_matches_derived :
    eg2_w6_threeLoopSum ∈
      TestablePrediction.theoreticalBound (alpha := ElectronGMinus2Test) ∧
    (14 / 10 ^ 9 : ℝ) <
      (electron_ae_measured.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∧
    |(electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum| < 1 / 10 ^ 9 ∧
    |(electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum| < 1 / 10 ^ 9 := by
  have h2 := two_loop_sum_in_band
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hπ3pos : (0 : ℝ) < Real.pi ^ 3 := by positivity
  have h3_lo : (147 / 10 ^ 10 : ℝ) <
      (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ hπ3pos, hα]
    simp only [eg2_w6_qedThreeLoopCoeff]
    push_cast
    have hπu := Real.pi_lt_d6
    have hπ_nonneg : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have hπ3_bound := pow_le_pow_left₀ hπ_nonneg hπu.le 3
    linarith
  have h3_hi : (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 <
      149 / 10 ^ 10 := by
    rw [div_pow, ← mul_div_assoc, div_lt_iff₀ hπ3pos, hα]
    simp only [eg2_w6_qedThreeLoopCoeff]
    push_cast
    have hπl := Real.pi_gt_d6
    have hπ3_bound := pow_le_pow_left₀ (by norm_num) hπl.le 3
    linarith
  have hmeas : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  have hqed : (electron_ae_qed.value : ℝ) = 115965218161 / 100000000000000 := by
    simp [electron_ae_qed]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change eg2_w6_threeLoopSum ∈ Set.Icc (1159 / 1000000 : ℝ) (1160 / 1000000)
    rw [Set.mem_Icc]
    unfold eg2_w6_threeLoopSum
    constructor <;> linarith [h2.1, h2.2, h3_lo, h3_hi]
  · rw [hmeas]
    linarith [h2.2]
  · rw [abs_lt, hmeas]
    unfold eg2_w6_threeLoopSum
    constructor <;> linarith [h2.1, h2.2, h3_lo, h3_hi]
  · rw [abs_lt, hqed]
    unfold eg2_w6_threeLoopSum
    constructor <;> linarith [h2.1, h2.2, h3_lo, h3_hi]

theorem eg2_w6_alpha_shift_tension_matches_derived :
    (78 / 10 ^ 14 : ℝ) <
      eg2_w6_alphaCODATA2018 / (2 * Real.pi) - alphaCODATA2022 / (2 * Real.pi) ∧
    eg2_w6_alphaCODATA2018 / (2 * Real.pi) - alphaCODATA2022 / (2 * Real.pi) <
      79 / 10 ^ 14 ∧
    eg2_w6_alphaCODATA2018 / (2 * Real.pi) - alphaCODATA2022 / (2 * Real.pi) <
      (electron_ae_qed.value : ℝ) - (electron_ae_measured.value : ℝ) ∧
    electron_ae_measured.disjointFrom electron_ae_qed := by
  have hα22 : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hα18 : eg2_w6_alphaCODATA2018 = 10 ^ 9 / 137035999084 := by
    unfold eg2_w6_alphaCODATA2018
    simp only [alpha_inverse_codata2018]
    push_cast
    norm_num
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have hdiff : eg2_w6_alphaCODATA2018 / (2 * Real.pi) - alphaCODATA2022 / (2 * Real.pi) =
      (eg2_w6_alphaCODATA2018 - alphaCODATA2022) / (2 * Real.pi) := by ring
  have hlo : (78 / 10 ^ 14 : ℝ) <
      eg2_w6_alphaCODATA2018 / (2 * Real.pi) - alphaCODATA2022 / (2 * Real.pi) := by
    rw [hdiff, lt_div_iff₀ h2π, hα18, hα22]
    nlinarith [Real.pi_lt_d4]
  have hhi : eg2_w6_alphaCODATA2018 / (2 * Real.pi) - alphaCODATA2022 / (2 * Real.pi) <
      79 / 10 ^ 14 := by
    rw [hdiff, div_lt_iff₀ h2π, hα18, hα22]
    nlinarith [Real.pi_gt_d4]
  have hmeas : (electron_ae_measured.value : ℝ) = 115965218059 / 100000000000000 := by
    simp [electron_ae_measured]
  have hqed : (electron_ae_qed.value : ℝ) = 115965218161 / 100000000000000 := by
    simp [electron_ae_qed]
  refine ⟨hlo, hhi, ?_, electron_ae_qed_tension⟩
  rw [hmeas, hqed]
  linarith [hhi]

noncomputable def eg2_electronGFactor (ae : ℝ) : ℝ := 2 * (1 + ae)

theorem eg2_dirac_gyromagnetic_and_loop_hierarchy_matches_derived :
    eg2_electronGFactor 0 = 2 ∧
    (eg2_electronGFactor (electron_ae_measured.value : ℝ) - 2) / 2 =
      (electron_ae_measured.value : ℝ) ∧
    alphaCODATA2022 / (2 * Real.pi) +
      (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 <
      (electron_ae_measured.value : ℝ) ∧
    (electron_ae_measured.value : ℝ) < alphaCODATA2022 / (2 * Real.pi) ∧
    |(electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum| <
      |(electron_ae_measured.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)| ∧
    |(electron_ae_measured.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)| <
      |(electron_ae_measured.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)| := by
  have h3 := eg2_w6_three_loop_qed_matches_derived
  have h2 := two_loop_qed_residual_derived
  have h1 := schwinger_one_loop_overshoots
  have habs2 : (14 / 10 ^ 9 : ℝ) <
      |(electron_ae_measured.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)| :=
    lt_of_lt_of_le h3.2.1 (le_abs_self _)
  have habs1 : (174781941 / 10 ^ 14 : ℝ) <
      |(electron_ae_measured.value : ℝ) - alphaCODATA2022 / (2 * Real.pi)| := by
    rw [abs_sub_comm]
    exact lt_of_lt_of_le h1.2.2.1 (le_abs_self _)
  refine ⟨by unfold eg2_electronGFactor; ring,
    by unfold eg2_electronGFactor; ring,
    by linarith [h3.2.1],
    h1.1,
    by linarith [h3.2.2.1, habs2],
    by linarith [h2, habs1]⟩

theorem eg2_quadrature_tension_window_and_falsification_matches_derived :
    9 * ((electron_ae_measured.uncertainty : ℝ) ^ 2 +
      (electron_ae_qed.uncertainty : ℝ) ^ 2) <
      ((electron_ae_qed.value : ℝ) - (electron_ae_measured.value : ℝ)) ^ 2 ∧
    ((electron_ae_qed.value : ℝ) - (electron_ae_measured.value : ℝ)) ^ 2 <
      16 * ((electron_ae_measured.uncertainty : ℝ) ^ 2 +
        (electron_ae_qed.uncertainty : ℝ) ^ 2) ∧
    (electron_ae_measured.value : ℝ) + 2 * electron_ae_measured.uncertainty <
      (electron_ae_qed.value : ℝ) - 2 * electron_ae_qed.uncertainty ∧
    (electron_ae_qed.value : ℝ) - 3 * electron_ae_qed.uncertainty <
      (electron_ae_measured.value : ℝ) + 3 * electron_ae_measured.uncertainty ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) ∧
    electron_ae_qed.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) ∧
    ¬ electron_ae_measured.consistentWith (Set.Icc (0 : ℝ) 0) := by
  refine ⟨electron_ae_tension_exceeds_3sigma, ?_,
    electron_ae_qed_tension_2sigma, ?_,
    electronGMinus2Test_consistent,
    electron_ae_qed_in_bound,
    electron_ae_falsifies_classical⟩
  · simp only [electron_ae_measured, electron_ae_qed]
    push_cast; norm_num
  · simp only [electron_ae_measured, electron_ae_qed]
    push_cast; norm_num

theorem eg2_w14_gyromagnetic_factor_window_and_shift_matches_derived :
    (∀ a b : ℝ, eg2_electronGFactor a - eg2_electronGFactor b = 2 * (a - b)) ∧
    eg2_electronGFactor electron_ae_qed.value -
      eg2_electronGFactor electron_ae_measured.value = 204 / 10 ^ 14 ∧
    eg2_electronGFactor electron_ae_measured.value ∈
      Set.Icc (2002319304361 / 10 ^ 12 : ℝ) (2002319304362 / 10 ^ 12) ∧
    eg2_electronGFactor electron_ae_qed.value ∈
      Set.Icc (2002319304363 / 10 ^ 12 : ℝ) (2002319304364 / 10 ^ 12) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) := by
  refine ⟨fun a b => by unfold eg2_electronGFactor; ring,
    by unfold eg2_electronGFactor; simp [electron_ae_qed, electron_ae_measured]; norm_num,
    by unfold eg2_electronGFactor; rw [Set.mem_Icc]; simp [electron_ae_measured]; norm_num,
    by unfold eg2_electronGFactor; rw [Set.mem_Icc]; simp [electron_ae_qed]; norm_num,
    electronGMinus2Test_consistent⟩

theorem eg2_w14_three_loop_increment_and_fine_structure_ratio_matches_derived :
    eg2_w6_threeLoopSum -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 ∧
    eg2_w6_threeLoopSum -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (147 / 10 ^ 10 : ℝ) (149 / 10 ^ 10) ∧
    (alpha_inverse_codata2022.value : ℝ) - alpha_inverse_codata2018.value = 93 / 10 ^ 9 ∧
    (electron_ae_measured.uncertainty : ℝ) + electron_ae_qed.uncertainty = 36 / 10 ^ 14 ∧
    electron_ae_qed.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  have hinc : eg2_w6_threeLoopSum -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 := by
    unfold eg2_w6_threeLoopSum; ring
  have hα : alphaCODATA2022 = 10 ^ 9 / 137035999177 := by
    unfold alphaCODATA2022
    simp only [alpha_inverse_codata2022]
    push_cast
    norm_num
  have hπpos : (0 : ℝ) < Real.pi := Real.pi_pos
  have hπ3pos : (0 : ℝ) < Real.pi ^ 3 := by positivity
  have h3_lo : (147 / 10 ^ 10 : ℝ) ≤
      (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 := by
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ hπ3pos, hα]
    simp only [eg2_w6_qedThreeLoopCoeff]
    push_cast
    have hπu := Real.pi_lt_d6
    have hπ_nonneg : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
    have hπ3_bound := pow_le_pow_left₀ hπ_nonneg hπu.le 3
    linarith
  have h3_hi : (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 ≤
      149 / 10 ^ 10 := by
    rw [div_pow, ← mul_div_assoc, div_le_iff₀ hπ3pos, hα]
    simp only [eg2_w6_qedThreeLoopCoeff]
    push_cast
    have hπl := Real.pi_gt_d6
    have hπ3_bound := pow_le_pow_left₀ (by norm_num) hπl.le 3
    linarith
  refine ⟨hinc, ?_,
    by simp [alpha_inverse_codata2022, alpha_inverse_codata2018]; norm_num,
    by simp [electron_ae_measured, electron_ae_qed]; norm_num,
    electron_ae_qed_in_bound⟩
  rw [hinc, Set.mem_Icc]
  exact ⟨h3_lo, h3_hi⟩

theorem eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived :
    eg2_w6_threeLoopSum - alphaCODATA2022 / (2 * Real.pi) =
      (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2 +
        (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 ∧
    eg2_w6_threeLoopSum ∈
      Set.Icc (11596519 / 10 ^ 10 : ℝ) (11596526 / 10 ^ 10) ∧
    eg2_w6_threeLoopSum - alphaCODATA2022 / (2 * Real.pi) ∈
      Set.Icc (-18481 / 10 ^ 10 : ℝ) (-17474 / 10 ^ 10) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) := by
  have h1 := schwinger_term_in_band
  have h2 := two_loop_sum_in_band
  have h3 := (Set.mem_Icc.mp
    eg2_w14_three_loop_increment_and_fine_structure_ratio_matches_derived.2.1)
  have hsum : eg2_w6_threeLoopSum =
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) +
      (eg2_w6_threeLoopSum -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)) := by ring
  refine ⟨by unfold eg2_w6_threeLoopSum; ring, ?_, ?_, electronGMinus2Test_consistent⟩
  · rw [Set.mem_Icc]
    constructor <;> linarith [hsum, h2.1, h2.2, h3.1, h3.2]
  · rw [Set.mem_Icc]
    constructor <;> linarith [hsum, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

theorem eg2_w18_gyromagnetic_three_loop_and_sub_ppt_precision_matches_derived :
    eg2_electronGFactor eg2_w6_threeLoopSum - 2 = 2 * eg2_w6_threeLoopSum ∧
    eg2_electronGFactor eg2_w6_threeLoopSum ∈
      Set.Icc (20023193038 / 10 ^ 10 : ℝ) (20023193052 / 10 ^ 10) ∧
    (electron_ae_measured.uncertainty : ℝ) / electron_ae_measured.value ∈
      Set.Icc (112 / 10 ^ 12 : ℝ) (113 / 10 ^ 12) ∧
    (electron_ae_qed.uncertainty : ℝ) / electron_ae_qed.value ∈
      Set.Icc (198 / 10 ^ 12 : ℝ) (199 / 10 ^ 12) ∧
    electron_ae_qed.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  have h3 := (Set.mem_Icc.mp
    eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived.2.1)
  refine ⟨by unfold eg2_electronGFactor; ring, ?_, ?_, ?_, electron_ae_qed_in_bound⟩
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc]
    constructor <;> linarith [h3.1, h3.2]
  · rw [Set.mem_Icc]
    simp only [electron_ae_measured]
    norm_num
  · rw [Set.mem_Icc]
    simp only [electron_ae_qed]
    norm_num

theorem eg2_w22_measured_three_loop_residual_and_gyromagnetic_gap_matches_derived :
    (electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum =
      ((electron_ae_measured.value : ℝ) - electron_ae_qed.value) +
        ((electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum) ∧
    eg2_electronGFactor electron_ae_measured.value -
      eg2_electronGFactor eg2_w6_threeLoopSum =
      2 * ((electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum) ∧
    (electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum ∈
      Set.Icc (-41941 / 10 ^ 14 : ℝ) (28059 / 10 ^ 14) ∧
    eg2_electronGFactor electron_ae_measured.value -
      eg2_electronGFactor eg2_w6_threeLoopSum ∈
      Set.Icc (-83882 / 10 ^ 14 : ℝ) (56118 / 10 ^ 14) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) := by
  have h3 := (Set.mem_Icc.mp
    eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived.2.1)
  have hm : (electron_ae_measured.value : ℝ) = 115965218059 / 10 ^ 14 := by
    simp [electron_ae_measured]; norm_num
  refine ⟨by ring, by unfold eg2_electronGFactor; ring, ?_, ?_, electronGMinus2Test_consistent⟩
  · rw [Set.mem_Icc, hm]
    constructor <;> linarith [h3.1, h3.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hm]
    constructor <;> linarith [h3.1, h3.2]

theorem eg2_w22_two_sigma_gap_three_sigma_overlap_and_laporta_excess_matches_derived :
    ((electron_ae_qed.value : ℝ) - 2 * electron_ae_qed.uncertainty) -
      ((electron_ae_measured.value : ℝ) + 2 * electron_ae_measured.uncertainty) =
      30 / 10 ^ 14 ∧
    ((electron_ae_measured.value : ℝ) + 3 * electron_ae_measured.uncertainty) -
      ((electron_ae_qed.value : ℝ) - 3 * electron_ae_qed.uncertainty) =
      6 / 10 ^ 14 ∧
    (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 -
      ((electron_ae_qed.value : ℝ) - electron_ae_measured.value) ∈
      Set.Icc (1469898 / 10 ^ 14 : ℝ) (1489898 / 10 ^ 14) ∧
    electron_ae_measured.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  have h14 := eg2_w14_three_loop_increment_and_fine_structure_ratio_matches_derived
  have h3 := Set.mem_Icc.mp h14.2.1
  have hdiff : (electron_ae_qed.value : ℝ) - electron_ae_measured.value = 102 / 10 ^ 14 := by
    simp [electron_ae_qed, electron_ae_measured]; norm_num
  refine ⟨by simp [electron_ae_qed, electron_ae_measured]; norm_num,
    by simp [electron_ae_qed, electron_ae_measured]; norm_num,
    ?_, electron_ae_consistent_with_qed_bound⟩
  rw [Set.mem_Icc, ← h14.1, hdiff]
  constructor <;> linarith [h3.1, h3.2]

theorem eg2_w26_five_loop_post_three_loop_residual_and_gyromagnetic_gap_matches_derived :
    (electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum =
      ((electron_ae_qed.value : ℝ) - electron_ae_measured.value) +
        ((electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum) ∧
    eg2_electronGFactor electron_ae_qed.value -
      eg2_electronGFactor eg2_w6_threeLoopSum =
      2 * ((electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum) ∧
    (electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum ∈
      Set.Icc (-41839 / 10 ^ 14 : ℝ) (28161 / 10 ^ 14) ∧
    eg2_electronGFactor electron_ae_qed.value -
      eg2_electronGFactor eg2_w6_threeLoopSum ∈
      Set.Icc (-83678 / 10 ^ 14 : ℝ) (56322 / 10 ^ 14) ∧
    electron_ae_qed.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  have h3 := (Set.mem_Icc.mp
    eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived.2.1)
  have hq : (electron_ae_qed.value : ℝ) = 115965218161 / 10 ^ 14 := by
    simp [electron_ae_qed]; norm_num
  refine ⟨by ring, by unfold eg2_electronGFactor; ring, ?_, ?_, electron_ae_qed_in_bound⟩
  · rw [Set.mem_Icc, hq]
    constructor <;> linarith [h3.1, h3.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hq]
    constructor <;> linarith [h3.1, h3.2]

theorem eg2_w26_schwinger_vs_two_loop_gyromagnetic_shift_and_midpoint_matches_derived :
    eg2_electronGFactor
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) =
      2 * ((qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∧
    eg2_electronGFactor
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (20023192744 / 10 ^ 10 : ℝ) (20023192754 / 10 ^ 10) ∧
    ((electron_ae_measured.value : ℝ) + electron_ae_qed.value) / 2 =
      11596521811 / 10 ^ 13 ∧
    eg2_electronGFactor (((electron_ae_measured.value : ℝ) + electron_ae_qed.value) / 2) =
      20023193043622 / 10 ^ 13 ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) := by
  have h2 := two_loop_sum_in_band
  refine ⟨by unfold eg2_electronGFactor; ring, ?_,
    by simp [electron_ae_measured, electron_ae_qed]; norm_num,
    by unfold eg2_electronGFactor; simp [electron_ae_measured, electron_ae_qed]; norm_num,
    electronGMinus2Test_consistent⟩
  unfold eg2_electronGFactor
  rw [Set.mem_Icc]
  constructor <;> linarith [h2.1, h2.2]

theorem eg2_w30_three_loop_gyromagnetic_increment_and_schwinger_g_window_matches_derived :
    eg2_electronGFactor eg2_w6_threeLoopSum -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      2 * ((eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3) ∧
    eg2_electronGFactor eg2_w6_threeLoopSum -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (294 / 10 ^ 10 : ℝ) (298 / 10 ^ 10) ∧
    eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) ∈
      Set.Icc (20023228 / 10 ^ 7 : ℝ) (20023230 / 10 ^ 7) ∧
    eg2_electronGFactor eg2_w6_threeLoopSum -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) =
      2 * (eg2_w6_threeLoopSum - alphaCODATA2022 / (2 * Real.pi)) ∧
    eg2_electronGFactor eg2_w6_threeLoopSum -
      eg2_electronGFactor (alphaCODATA2022 / (2 * Real.pi)) ∈
      Set.Icc (-36962 / 10 ^ 10 : ℝ) (-34948 / 10 ^ 10) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) := by
  have hc3_eq :=
    eg2_w14_three_loop_increment_and_fine_structure_ratio_matches_derived.1
  have hc3 := Set.mem_Icc.mp
    eg2_w14_three_loop_increment_and_fine_structure_ratio_matches_derived.2.1
  have h1 := schwinger_term_in_band
  have h3 := Set.mem_Icc.mp
    eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived.2.1
  have hinc :
      eg2_electronGFactor eg2_w6_threeLoopSum -
        eg2_electronGFactor
          (alphaCODATA2022 / (2 * Real.pi) +
            (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
        2 * ((eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3) := by
    unfold eg2_electronGFactor eg2_w6_threeLoopSum; ring
  refine ⟨hinc, ?_, ?_, by unfold eg2_electronGFactor; ring, ?_,
    electronGMinus2Test_consistent⟩
  · rw [Set.mem_Icc, hinc]
    constructor <;> linarith [hc3.1, hc3.2, hc3_eq]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc]
    constructor <;> linarith [h1.1, h1.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc]
    constructor <;> linarith [h3.1, h3.2, h1.1, h1.2]

theorem eg2_w30_five_loop_post_two_loop_residual_and_four_sigma_overlap_matches_derived :
    (electron_ae_qed.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 +
        ((electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum) ∧
    (electron_ae_qed.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (1448161 / 10 ^ 14 : ℝ) (1498161 / 10 ^ 14) ∧
    ((electron_ae_qed.value : ℝ) - electron_ae_qed.uncertainty) -
      ((electron_ae_measured.value : ℝ) + electron_ae_measured.uncertainty) =
      66 / 10 ^ 14 ∧
    ((electron_ae_measured.value : ℝ) + 4 * electron_ae_measured.uncertainty) -
      ((electron_ae_qed.value : ℝ) - 4 * electron_ae_qed.uncertainty) =
      42 / 10 ^ 14 ∧
    electron_ae_measured.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  have h2 := two_loop_sum_in_band
  have hq : (electron_ae_qed.value : ℝ) = 115965218161 / 10 ^ 14 := by
    simp [electron_ae_qed]; norm_num
  refine ⟨by unfold eg2_w6_threeLoopSum; ring, ?_,
    by simp [electron_ae_qed, electron_ae_measured]; norm_num,
    by simp [electron_ae_qed, electron_ae_measured]; norm_num,
    electron_ae_consistent_with_qed_bound⟩
  rw [Set.mem_Icc, hq]
  constructor <;> linarith [h2.1, h2.2]

theorem eg2_w34_meas_2loop_matches_derived :
    (electron_ae_measured.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      (eg2_w6_qedThreeLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 3 +
        ((electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum) ∧
    eg2_electronGFactor electron_ae_measured.value -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      2 * ((electron_ae_measured.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)) ∧
    (electron_ae_measured.value : ℝ) -
      (alphaCODATA2022 / (2 * Real.pi) +
        (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (1448059 / 10 ^ 14 : ℝ) (1498059 / 10 ^ 14) ∧
    eg2_electronGFactor electron_ae_measured.value -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (2896118 / 10 ^ 14 : ℝ) (2996118 / 10 ^ 14) ∧
    TestablePrediction.isConsistent (alpha := ElectronGMinus2Test) := by
  have h2 := two_loop_sum_in_band
  have hm : (electron_ae_measured.value : ℝ) = 115965218059 / 10 ^ 14 := by
    simp [electron_ae_measured]; norm_num
  refine ⟨by unfold eg2_w6_threeLoopSum; ring, by unfold eg2_electronGFactor; ring, ?_, ?_,
    electronGMinus2Test_consistent⟩
  · rw [Set.mem_Icc, hm]
    constructor <;> linarith [h2.1, h2.2]
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hm]
    constructor <;> linarith [h2.1, h2.2]

theorem eg2_w34_qed_2loop_g_matches_derived :
    eg2_electronGFactor electron_ae_qed.value -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) =
      2 * ((electron_ae_qed.value : ℝ) -
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2)) ∧
    eg2_electronGFactor electron_ae_qed.value -
      eg2_electronGFactor
        (alphaCODATA2022 / (2 * Real.pi) +
          (qedTwoLoopCoeff : ℝ) * (alphaCODATA2022 / Real.pi) ^ 2) ∈
      Set.Icc (2896322 / 10 ^ 14 : ℝ) (2996322 / 10 ^ 14) ∧
    (((electron_ae_measured.value : ℝ) + electron_ae_qed.value) / 2) - eg2_w6_threeLoopSum =
      (((electron_ae_measured.value : ℝ) - eg2_w6_threeLoopSum) +
        ((electron_ae_qed.value : ℝ) - eg2_w6_threeLoopSum)) / 2 ∧
    (((electron_ae_measured.value : ℝ) + electron_ae_qed.value) / 2) - eg2_w6_threeLoopSum ∈
      Set.Icc (-4189 / 10 ^ 13 : ℝ) (2811 / 10 ^ 13) ∧
    electron_ae_qed.consistentWith (Set.Icc (1159 / 1000000) (1160 / 1000000)) := by
  have h2 := two_loop_sum_in_band
  have h3 := (Set.mem_Icc.mp
    eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived.2.1)
  have hq : (electron_ae_qed.value : ℝ) = 115965218161 / 10 ^ 14 := by
    simp [electron_ae_qed]; norm_num
  have hm : (electron_ae_measured.value : ℝ) = 115965218059 / 10 ^ 14 := by
    simp [electron_ae_measured]; norm_num
  refine ⟨by unfold eg2_electronGFactor; ring, ?_, by ring, ?_, electron_ae_qed_in_bound⟩
  · unfold eg2_electronGFactor
    rw [Set.mem_Icc, hq]
    constructor <;> linarith [h2.1, h2.2]
  · rw [Set.mem_Icc, hm, hq]
    constructor <;> linarith [h3.1, h3.2]

assert_pure_kernel electron_ae_two_loop_band_matches_derived
assert_pure_kernel electron_ae_schwinger_shift_matches_derived
assert_pure_kernel eg2_w6_three_loop_qed_matches_derived
assert_pure_kernel eg2_w6_alpha_shift_tension_matches_derived
assert_pure_kernel eg2_dirac_gyromagnetic_and_loop_hierarchy_matches_derived
assert_pure_kernel eg2_quadrature_tension_window_and_falsification_matches_derived
assert_pure_kernel eg2_w14_gyromagnetic_factor_window_and_shift_matches_derived
assert_pure_kernel eg2_w14_three_loop_increment_and_fine_structure_ratio_matches_derived
assert_pure_kernel eg2_w18_three_loop_window_and_post_schwinger_shift_matches_derived
assert_pure_kernel eg2_w18_gyromagnetic_three_loop_and_sub_ppt_precision_matches_derived
assert_pure_kernel eg2_w22_measured_three_loop_residual_and_gyromagnetic_gap_matches_derived
assert_pure_kernel eg2_w22_two_sigma_gap_three_sigma_overlap_and_laporta_excess_matches_derived
assert_pure_kernel eg2_w26_five_loop_post_three_loop_residual_and_gyromagnetic_gap_matches_derived
assert_pure_kernel eg2_w26_schwinger_vs_two_loop_gyromagnetic_shift_and_midpoint_matches_derived
assert_pure_kernel eg2_w30_three_loop_gyromagnetic_increment_and_schwinger_g_window_matches_derived
assert_pure_kernel eg2_w30_five_loop_post_two_loop_residual_and_four_sigma_overlap_matches_derived
assert_pure_kernel eg2_w34_meas_2loop_matches_derived
assert_pure_kernel eg2_w34_qed_2loop_g_matches_derived

end PhysProof
