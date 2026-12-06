import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Myrheim-Meyer Dimension Estimator — Chain Abundance Ratio — Rational values of the Myrheim-Meyer chain-abundance ratio f(d) = C_2 / C_1^2 for a causal set sprinkled. -/

set_option linter.style.longLine false
namespace PhysProof

def mm_ratio_dim2 : Measurement where
  experimentName := "Myrheim-Meyer chain ratio f(2) in 2D"
  source := "Meyer, PhD thesis, MIT (1988); Bombelli-Henson-Sorkin (2009)"
  doi := "10.1142/S0217732309031958"
  year := 1988
  value := 1 / 4
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mm_ratio_dim4 : Measurement where
  experimentName := "Myrheim-Meyer chain ratio f(4) in 4D"
  source := "Myrheim, CERN-TH-2538 (1978); Meyer PhD thesis (1988)"
  doi := "10.1142/S0217732309031958"
  year := 1978
  value := 1 / 60
  uncertainty := 1 / 10000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def mm_dim_inferred_from_ratio : Measurement where
  experimentName := "MM inferred dimension from f in [1/70, 1/50]"
  source := "Reid, Phys. Rev. D 67, 024034 (2003); Bombelli-Henson-Sorkin (2009)"
  doi := "10.1103/PhysRevD.67.024034"
  year := 2003
  value := 4
  uncertainty := 1 / 2
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem mm_ratio_dim2_value : (mm_ratio_dim2.value : ℝ) = 1 / 4 := by
  simp [mm_ratio_dim2]

theorem mm_ratio_dim4_value : (mm_ratio_dim4.value : ℝ) = 1 / 60 := by
  simp [mm_ratio_dim4]

theorem mm_dim_inferred_value :
    (mm_dim_inferred_from_ratio.value : ℝ) = 4 := by
  simp [mm_dim_inferred_from_ratio]

theorem mm_ratio_dim2_positive : (0 : ℝ) < (mm_ratio_dim2.value : ℝ) := by
  simp [mm_ratio_dim2]

theorem mm_ratio_dim4_positive : (0 : ℝ) < (mm_ratio_dim4.value : ℝ) := by
  simp [mm_ratio_dim4]

theorem mm_ratio_monotone_2_4 :
    (mm_ratio_dim4.value : ℝ) < (mm_ratio_dim2.value : ℝ) := by
  simp [mm_ratio_dim2, mm_ratio_dim4]
  norm_num

inductive MMRatioDim2Test : Type
inductive MMRatioDim4Test : Type
inductive MMDimInferredTest : Type

noncomputable instance : TestablePrediction MMRatioDim2Test where
  theoreticalBound := Set.Icc (1/5) (3/10)
  measurement := mm_ratio_dim2

noncomputable instance : TestablePrediction MMRatioDim4Test where
  theoreticalBound := Set.Icc (1/100) (1/40)
  measurement := mm_ratio_dim4

noncomputable instance : TestablePrediction MMDimInferredTest where
  theoreticalBound := Set.Icc (7/2) (9/2)
  measurement := mm_dim_inferred_from_ratio

theorem mmRatioDim2Test_consistent :
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) := by
  change mm_ratio_dim2.consistentWith (Set.Icc (1/5) (3/10))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_ratio_dim2] <;> norm_num

theorem mmRatioDim4Test_consistent :
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  change mm_ratio_dim4.consistentWith (Set.Icc (1/100) (1/40))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_ratio_dim4] <;> norm_num

theorem mmDimInferredTest_consistent :
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  change mm_dim_inferred_from_ratio.consistentWith (Set.Icc (7/2) (9/2))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [mm_dim_inferred_from_ratio] <;> norm_num

theorem mm_ratio_below_ceiling_dim2 :
    (mm_ratio_dim2.value : ℝ) ≤ 1 / 2 := by
  simp [mm_ratio_dim2]
  norm_num

theorem mm_ratio_below_ceiling_dim4 :
    (mm_ratio_dim4.value : ℝ) ≤ 1 / 2 := by
  simp [mm_ratio_dim4]
  norm_num

theorem mm_ratio_falsifier
    (f_obs : ℝ) (h_above : f_obs > 1 / 2)
    (f_d : ℝ) (h_eq : f_obs = f_d)
    (h_below_ceiling : f_d ≤ 1 / 2) :
    False := by
  rw [h_eq] at h_above
  linarith

theorem mm_ratio_brackets_dim4
    (f_obs : ℝ) (hlow : (1 : ℝ) / 60 ≤ f_obs) (hhigh : f_obs ≤ 1 / 50) :
    (mm_ratio_dim4.value : ℝ) ≤ f_obs ∧ f_obs < (mm_ratio_dim2.value : ℝ) := by
  refine ⟨?_, ?_⟩
  · show (mm_ratio_dim4.value : ℝ) ≤ f_obs
    have h60 : (mm_ratio_dim4.value : ℝ) = 1 / 60 := by simp [mm_ratio_dim4]
    linarith
  · show f_obs < (mm_ratio_dim2.value : ℝ)
    have h4 : (mm_ratio_dim2.value : ℝ) = 1 / 4 := by simp [mm_ratio_dim2]
    have h50_lt_4 : (1 : ℝ) / 50 < 1 / 4 := by norm_num
    linarith

theorem mm_long_chain_dimension_inference_bundle :
    (mm_ratio_dim4.value : ℝ) < (mm_ratio_dim2.value : ℝ) ∧
    (mm_ratio_dim2.value : ℝ) ≤ (1 / 2 : ℝ) ∧
    (mm_dim_inferred_from_ratio.value : ℝ) -
      (mm_dim_inferred_from_ratio.uncertainty : ℝ) > 1 :=
  ⟨mm_ratio_monotone_2_4,
   mm_ratio_below_ceiling_dim2,
   by simp [mm_dim_inferred_from_ratio]; norm_num⟩

def mmRatio (d : ℕ) : ℚ :=
  ((d.factorial : ℚ) * ((d - 2).factorial : ℚ)) / (4 * ((2 * d - 2).factorial : ℚ))

theorem mmRatio_two : mmRatio 2 = 1 / 4 := by
  norm_num [mmRatio, Nat.factorial]

theorem mmRatio_three : mmRatio 3 = 1 / 16 := by
  norm_num [mmRatio, Nat.factorial]

theorem mmRatio_four : mmRatio 4 = 1 / 60 := by
  norm_num [mmRatio, Nat.factorial]

theorem mm_ratio_dim2_eq_closed_form : mm_ratio_dim2.value = mmRatio 2 := by
  simp [mm_ratio_dim2, mmRatio_two]

theorem mm_ratio_dim4_eq_closed_form : mm_ratio_dim4.value = mmRatio 4 := by
  simp [mm_ratio_dim4, mmRatio_four]

theorem mmRatio_succ_lt (d : ℕ) (hd : 2 ≤ d) : mmRatio (d + 1) < mmRatio d := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [show 2 + m + 1 = m + 3 from by omega, show 2 + m = m + 2 from by omega]
  simp only [mmRatio]
  rw [show m + 3 - 2 = m + 1 from by omega,
      show 2 * (m + 3) - 2 = 2 * m + 4 from by omega,
      show m + 2 - 2 = m from by omega,
      show 2 * (m + 2) - 2 = 2 * m + 2 from by omega]
  have hd1 : (0 : ℚ) < 4 * ((2 * m + 4).factorial : ℚ) :=
    mul_pos (by norm_num) (by exact_mod_cast (2 * m + 4).factorial_pos)
  have hd2 : (0 : ℚ) < 4 * ((2 * m + 2).factorial : ℚ) :=
    mul_pos (by norm_num) (by exact_mod_cast (2 * m + 2).factorial_pos)
  rw [div_lt_div_iff₀ hd1 hd2]
  have e1 : (m + 3).factorial = (m + 3) * (m + 2).factorial := Nat.factorial_succ (m + 2)
  have e2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
  have e3 : (2 * m + 4).factorial = (2 * m + 4) * (2 * m + 3).factorial :=
    Nat.factorial_succ (2 * m + 3)
  have e4 : (2 * m + 3).factorial = (2 * m + 3) * (2 * m + 2).factorial :=
    Nat.factorial_succ (2 * m + 2)
  rw [e1, e2, e3, e4]
  push_cast
  have hf1 : (0 : ℚ) < ((m + 2).factorial : ℚ) := by exact_mod_cast (m + 2).factorial_pos
  have hf2 : (0 : ℚ) < (m.factorial : ℚ) := by exact_mod_cast m.factorial_pos
  have hf3 : (0 : ℚ) < ((2 * m + 2).factorial : ℚ) := by
    exact_mod_cast (2 * m + 2).factorial_pos
  have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
  nlinarith [mul_pos (mul_pos hf1 hf2) hf3,
    mul_nonneg (mul_nonneg (mul_nonneg hf1.le hf2.le) hf3.le) hm,
    mul_nonneg (mul_nonneg (mul_nonneg hf1.le hf2.le) hf3.le) (mul_nonneg hm hm)]

theorem mmRatio_le_quarter (d : ℕ) (hd : 2 ≤ d) : mmRatio d ≤ 1 / 4 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [mmRatio_two]
  | succ n hn ih => exact le_of_lt (lt_of_lt_of_le (mmRatio_succ_lt n hn) ih)

theorem mm_ratio_falsifier_closed_form (f_obs : ℝ) (h_above : f_obs > 1 / 2)
    (d : ℕ) (hd : 2 ≤ d) (h_eq : f_obs = ((mmRatio d : ℚ) : ℝ)) : False := by
  have h : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = ((1 / 4 : ℚ) : ℝ) by norm_num]
    exact Rat.cast_le.mpr (mmRatio_le_quarter d hd)
  rw [h_eq] at h_above
  linarith

theorem mmRatio_five_eq : mmRatio 5 = 1 / 224 := by
  norm_num [mmRatio, Nat.factorial]

theorem mmRatio_le_of_ge_five (d : ℕ) (hd : 5 ≤ d) : mmRatio d ≤ 1 / 224 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [mmRatio_five_eq]
  | succ n hn ih =>
    exact le_of_lt (lt_of_lt_of_le (mmRatio_succ_lt n (by omega)) ih)

theorem mm_closed_form_ratios_matches_derived :
    ((mmRatio 2 : ℚ) : ℝ) ∈ mm_ratio_dim2.interval ∧
    ((mmRatio 4 : ℚ) : ℝ) ∈ mm_ratio_dim4.interval ∧
    mm_ratio_dim2.value = mmRatio 2 ∧
    mm_ratio_dim4.value = mmRatio 4 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨?_, ?_, mm_ratio_dim2_eq_closed_form, mm_ratio_dim4_eq_closed_form,
    mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩
  · rw [mmRatio_two, Measurement.interval, Set.mem_Icc]
    simp [mm_ratio_dim2]
  · rw [mmRatio_four, Measurement.interval, Set.mem_Icc]
    simp [mm_ratio_dim4]

theorem mm_dimension_isolation_matches_derived :
    ((mmRatio 4 : ℚ) : ℝ) ∈ Set.Icc (1 / 70 : ℝ) (1 / 50) ∧
    ((mmRatio 3 : ℚ) : ℝ) > 1 / 50 ∧
    (∀ d : ℕ, 5 ≤ d → ((mmRatio d : ℚ) : ℝ) < 1 / 70) ∧
    (4 : ℝ) ∈ mm_dim_inferred_from_ratio.interval ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨?_, ?_, ?_, ?_, mmDimInferredTest_consistent⟩
  · rw [mmRatio_four, Set.mem_Icc]
    push_cast; constructor <;> norm_num
  · rw [mmRatio_three]
    push_cast; norm_num
  · intro d hd
    have hle : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 224 := by
      rw [show (1 / 224 : ℝ) = ((1 / 224 : ℚ) : ℝ) by norm_num]
      exact Rat.cast_le.mpr (mmRatio_le_of_ge_five d hd)
    linarith
  · rw [Measurement.interval, Set.mem_Icc]
    simp [mm_dim_inferred_from_ratio]

def mm_w5_stepFactor (d : ℕ) : ℚ :=
  (d + 1 : ℚ) * (d - 1) / ((2 * d) * (2 * d - 1))

def mm_w5_expectedTwoChains (d : ℕ) (n : ℚ) : ℚ :=
  mmRatio d * n ^ 2

theorem mm_w5_recurrence_step_ratio_matches_derived :
    mm_w5_stepFactor 2 = 1 / 4 ∧
    mm_w5_stepFactor 3 = 4 / 15 ∧
    mm_w5_stepFactor 4 = 15 / 56 ∧
    mmRatio 3 = mmRatio 2 * mm_w5_stepFactor 2 ∧
    mmRatio 4 = mmRatio 3 * mm_w5_stepFactor 3 ∧
    mmRatio 5 = mmRatio 4 * mm_w5_stepFactor 4 ∧
    mmRatio 2 * mm_w5_stepFactor 2 * mm_w5_stepFactor 3 = mm_ratio_dim4.value ∧
    ((mmRatio 2 * mm_w5_stepFactor 2 * mm_w5_stepFactor 3 : ℚ) : ℝ) ∈
      mm_ratio_dim4.interval ∧
    ((mmRatio 2 : ℚ) : ℝ) ∈ mm_ratio_dim2.interval ∧
    ((mmRatio 3 : ℚ) : ℝ) ∉
      TestablePrediction.theoreticalBound (alpha := MMRatioDim4Test) ∧
    ((mmRatio 5 : ℚ) : ℝ) ∉
      TestablePrediction.theoreticalBound (alpha := MMRatioDim4Test) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio_three, mmRatio_two, mm_w5_stepFactor],
          by norm_num [mmRatio_four, mmRatio_three, mm_w5_stepFactor],
          by norm_num [mmRatio_five_eq, mmRatio_four, mm_w5_stepFactor],
          by norm_num [mmRatio_two, mm_w5_stepFactor, mm_ratio_dim4],
          ?_, ?_, ?_, ?_⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [mmRatio_two, mm_w5_stepFactor, mm_ratio_dim4]
    push_cast; constructor <;> norm_num
  · rw [mmRatio_two, Measurement.interval, Set.mem_Icc]
    simp [mm_ratio_dim2]
  · change ((mmRatio 3 : ℚ) : ℝ) ∉ Set.Icc (1 / 100 : ℝ) (1 / 40)
    rw [mmRatio_three, Set.mem_Icc]
    intro h
    push_cast at h
    linarith [h.2]
  · change ((mmRatio 5 : ℚ) : ℝ) ∉ Set.Icc (1 / 100 : ℝ) (1 / 40)
    rw [mmRatio_five_eq, Set.mem_Icc]
    intro h
    push_cast at h
    linarith [h.1]

theorem mm_w5_chain_abundance_scaling_matches_derived :
    (∀ n : ℚ, n ≠ 0 →
      mm_w5_expectedTwoChains 2 n / n ^ 2 = mm_ratio_dim2.value ∧
      mm_w5_expectedTwoChains 4 n / n ^ 2 = mm_ratio_dim4.value ∧
      15 * mm_w5_expectedTwoChains 4 n = mm_w5_expectedTwoChains 2 n) ∧
    mm_w5_expectedTwoChains 2 60 = 900 ∧
    mm_w5_expectedTwoChains 4 60 = 60 ∧
    ((mm_w5_expectedTwoChains 2 60 / 60 ^ 2 : ℚ) : ℝ) ∈ mm_ratio_dim2.interval ∧
    ((mm_w5_expectedTwoChains 4 60 / 60 ^ 2 : ℚ) : ℝ) ∈ mm_ratio_dim4.interval ∧
    (4 : ℝ) ∈ mm_dim_inferred_from_ratio.interval := by
  refine ⟨?_,
          by norm_num [mm_w5_expectedTwoChains, mmRatio_two],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_four],
          ?_, ?_, ?_⟩
  · intro n hn
    have hn2 : n ^ 2 ≠ 0 := pow_ne_zero 2 hn
    refine ⟨?_, ?_, ?_⟩
    · unfold mm_w5_expectedTwoChains
      rw [mul_div_cancel_right₀ _ hn2, mm_ratio_dim2_eq_closed_form]
    · unfold mm_w5_expectedTwoChains
      rw [mul_div_cancel_right₀ _ hn2, mm_ratio_dim4_eq_closed_form]
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_four, mmRatio_two]
      ring
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [mm_w5_expectedTwoChains, mmRatio_two, mm_ratio_dim2]
    push_cast; constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp only [mm_w5_expectedTwoChains, mmRatio_four, mm_ratio_dim4]
    push_cast; constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [mm_dim_inferred_from_ratio]

example : mm_w5_expectedTwoChains 4 60 = 60 :=
  mm_w5_chain_abundance_scaling_matches_derived.2.2.1

assert_pure_kernel mm_closed_form_ratios_matches_derived
assert_pure_kernel mm_dimension_isolation_matches_derived
assert_pure_kernel mm_w5_recurrence_step_ratio_matches_derived
assert_pure_kernel mm_w5_chain_abundance_scaling_matches_derived

theorem mm_s988_le_of_ge_three (d : ℕ) (hd : 3 ≤ d) : mmRatio d ≤ 1 / 16 := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [mmRatio_three]
  | succ n hn ih =>
    exact le_of_lt (lt_of_lt_of_le (mmRatio_succ_lt n (by omega)) ih)

theorem mm_s988_step_factor_universal_bounds_matches_derived :
    (∀ d : ℕ, 2 ≤ d →
      mmRatio (d + 1) = mmRatio d * mm_w5_stepFactor d ∧
      1 / 4 ≤ mm_w5_stepFactor d ∧
      mm_w5_stepFactor d < 1 / 3) ∧
    mm_w5_stepFactor 2 = mm_ratio_dim2.value ∧
    mm_w5_stepFactor 2 * (4 / 15) = 4 * mm_ratio_dim4.value ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨?_, by norm_num [mm_w5_stepFactor, mm_ratio_dim2],
          by norm_num [mm_w5_stepFactor, mm_ratio_dim4],
          mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩
  intro d hd
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hd
    rw [show 2 + m + 1 = m + 3 from by omega, show 2 + m = m + 2 from by omega]
    simp only [mmRatio, mm_w5_stepFactor]
    rw [show m + 3 - 2 = m + 1 from by omega,
        show 2 * (m + 3) - 2 = 2 * m + 4 from by omega,
        show m + 2 - 2 = m from by omega,
        show 2 * (m + 2) - 2 = 2 * m + 2 from by omega]
    have e1 : (m + 3).factorial = (m + 3) * (m + 2).factorial := Nat.factorial_succ (m + 2)
    have e2 : (m + 1).factorial = (m + 1) * m.factorial := Nat.factorial_succ m
    have e3 : (2 * m + 4).factorial = (2 * m + 4) * (2 * m + 3).factorial :=
      Nat.factorial_succ (2 * m + 3)
    have e4 : (2 * m + 3).factorial = (2 * m + 3) * (2 * m + 2).factorial :=
      Nat.factorial_succ (2 * m + 2)
    rw [e1, e2, e3, e4]
    push_cast
    have hfac : ((2 * m + 2).factorial : ℚ) ≠ 0 := by
      exact_mod_cast (2 * m + 2).factorial_ne_zero
    have hm : (0 : ℚ) ≤ (m : ℚ) := Nat.cast_nonneg m
    have hm4 : (2 * (m : ℚ) + 4) ≠ 0 := by linarith
    have hm3 : (2 * (m : ℚ) + 3) ≠ 0 := by linarith
    have hm2 : (2 * ((m : ℚ) + 2)) ≠ 0 := by linarith
    have hm1 : (2 * ((m : ℚ) + 2) - 1) ≠ 0 := by linarith
    field_simp
    ring
  · unfold mm_w5_stepFactor
    have hd_q : (2 : ℚ) ≤ d := by exact_mod_cast hd
    have hden : (0 : ℚ) < (2 * d) * (2 * d - 1) := by nlinarith
    rw [le_div_iff₀ hden]
    nlinarith
  · unfold mm_w5_stepFactor
    have hd_q : (2 : ℚ) ≤ d := by exact_mod_cast hd
    have hden : (0 : ℚ) < (2 * d) * (2 * d - 1) := by nlinarith
    rw [div_lt_iff₀ hden]
    nlinarith [sq_nonneg ((d : ℚ) - 1)]

theorem mm_s988_complete_all_dim_isolation_of_dim2_and_dim4_matches_derived :
    (∀ d : ℕ, 2 ≤ d →
      (((mmRatio d : ℚ) : ℝ) ∈
        TestablePrediction.theoreticalBound (alpha := MMRatioDim2Test) ↔ d = 2)) ∧
    (∀ d : ℕ, 2 ≤ d →
      (((mmRatio d : ℚ) : ℝ) ∈
        TestablePrediction.theoreticalBound (alpha := MMRatioDim4Test) ↔ d = 4)) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨?_, ?_, mmRatioDim2Test_consistent, mmRatioDim4Test_consistent,
    mmDimInferredTest_consistent⟩
  · intro d hd
    change ((mmRatio d : ℚ) : ℝ) ∈ Set.Icc (1 / 5 : ℝ) (3 / 10) ↔ d = 2
    rw [Set.mem_Icc]
    constructor
    · rintro ⟨hlo, _⟩
      by_contra hne
      have hd3 : 3 ≤ d := by omega
      have hle3 : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 16 := by
        rw [show (1 / 16 : ℝ) = ((1 / 16 : ℚ) : ℝ) by norm_num]
        exact Rat.cast_le.mpr (mm_s988_le_of_ge_three d hd3)
      linarith
    · rintro rfl
      rw [mmRatio_two]
      push_cast; constructor <;> norm_num
  · intro d hd
    change ((mmRatio d : ℚ) : ℝ) ∈ Set.Icc (1 / 100 : ℝ) (1 / 40) ↔ d = 4
    rw [Set.mem_Icc]
    constructor
    · rintro ⟨hlo, hhi⟩
      by_contra hne
      rcases (show d = 2 ∨ d = 3 ∨ 5 ≤ d by omega) with rfl | rfl | hd5
      · rw [mmRatio_two] at hhi; push_cast at hhi; linarith
      · rw [mmRatio_three] at hhi; push_cast at hhi; linarith
      · have hle5 : ((mmRatio d : ℚ) : ℝ) ≤ 1 / 224 := by
          rw [show (1 / 224 : ℝ) = ((1 / 224 : ℚ) : ℝ) by norm_num]
          exact Rat.cast_le.mpr (mmRatio_le_of_ge_five d hd5)
        linarith
    · rintro rfl
      rw [mmRatio_four]
      push_cast; constructor <;> norm_num

assert_pure_kernel mm_s988_step_factor_universal_bounds_matches_derived
assert_pure_kernel mm_s988_complete_all_dim_isolation_of_dim2_and_dim4_matches_derived

theorem mm_s992_dim6_ratio_and_four_step_recurrence_matches_derived :
    mmRatio 6 = 1 / 840 ∧
    mm_w5_stepFactor 5 = 4 / 15 ∧
    mmRatio 6 = mmRatio 5 * mm_w5_stepFactor 5 ∧
    mmRatio 2 * mm_w5_stepFactor 2 * mm_w5_stepFactor 3 *
      mm_w5_stepFactor 4 * mm_w5_stepFactor 5 = 1 / 840 ∧
    15 * mm_ratio_dim4.value = mm_ratio_dim2.value ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨by norm_num [mmRatio, Nat.factorial],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio, Nat.factorial, mm_w5_stepFactor],
          by norm_num [mmRatio_two, mm_w5_stepFactor],
          by norm_num [mm_ratio_dim4, mm_ratio_dim2],
          mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩

theorem mm_s992_expected_two_chains_ratios_and_window_margins_matches_derived :
    (∀ n : ℚ,
      4 * mm_w5_expectedTwoChains 3 n = mm_w5_expectedTwoChains 2 n ∧
      15 * mm_w5_expectedTwoChains 4 n = 4 * mm_w5_expectedTwoChains 3 n) ∧
    mm_w5_expectedTwoChains 3 40 = 100 ∧
    mm_w5_expectedTwoChains 5 224 = 224 ∧
    (∀ v ∈ mm_ratio_dim4.interval, v ∈ Set.Icc (1 / 70 : ℝ) (1 / 50)) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨?_,
          by norm_num [mm_w5_expectedTwoChains, mmRatio_three],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_five_eq],
          ?_, mmDimInferredTest_consistent⟩
  · intro n
    refine ⟨?_, ?_⟩
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_three, mmRatio_two]
      ring
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_four, mmRatio_three]
      ring
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim4] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_s992_dim6_ratio_and_four_step_recurrence_matches_derived
assert_pure_kernel mm_s992_expected_two_chains_ratios_and_window_margins_matches_derived

theorem mm_s996_step_factor_deficit_from_one_third_and_reciprocal_ratios_matches_derived :
    (∀ d : ℕ, 1 ≤ d →
      3 * (2 * (d : ℚ)) * (2 * (d : ℚ) - 1) * (1 / 3 - mm_w5_stepFactor d) =
        ((d : ℚ) - 1) ^ 2 + 2) ∧
    1 / 3 - mm_w5_stepFactor 2 = 1 / 12 ∧
    1 / 3 - mm_w5_stepFactor 3 = 1 / 15 ∧
    1 / 3 - mm_w5_stepFactor 4 = 11 / 168 ∧
    1 / mm_ratio_dim4.value = 15 * (1 / mm_ratio_dim2.value) ∧
    ((mm_w5_stepFactor 4 : ℚ) : ℝ) ∈ Set.Icc (267 / 1000 : ℝ) (268 / 1000) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_ratio_dim4, mm_ratio_dim2],
          ?_, mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩
  · intro d hd
    unfold mm_w5_stepFactor
    have hd_ge : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
    have hd_ne : (d : ℚ) ≠ 0 := by linarith
    have h2d_ne : 2 * (d : ℚ) - 1 ≠ 0 := by linarith
    have hden : 2 * (d : ℚ) * (2 * (d : ℚ) - 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hd_ne) h2d_ne
    calc 3 * (2 * (d : ℚ)) * (2 * (d : ℚ) - 1) *
          (1 / 3 - ((d : ℚ) + 1) * ((d : ℚ) - 1) / (2 * (d : ℚ) * (2 * (d : ℚ) - 1)))
      _ = 2 * (d : ℚ) * (2 * (d : ℚ) - 1) -
          3 * ((2 * (d : ℚ) * (2 * (d : ℚ) - 1)) *
            (((d : ℚ) + 1) * ((d : ℚ) - 1) / (2 * (d : ℚ) * (2 * (d : ℚ) - 1)))) := by ring
      _ = 2 * (d : ℚ) * (2 * (d : ℚ) - 1) - 3 * (((d : ℚ) + 1) * ((d : ℚ) - 1)) := by
          rw [mul_div_cancel₀ _ hden]
      _ = ((d : ℚ) - 1) ^ 2 + 2 := by ring
  · rw [Set.mem_Icc]
    simp only [mm_w5_stepFactor]
    push_cast
    constructor <;> norm_num

theorem mm_s996_expected_two_chains_difference_and_dim4_relative_uncertainty_matches_derived :
    (∀ n : ℚ,
      mm_w5_expectedTwoChains 2 n - mm_w5_expectedTwoChains 3 n =
        3 * mm_w5_expectedTwoChains 3 n ∧
      4 * (mm_w5_expectedTwoChains 3 n - mm_w5_expectedTwoChains 4 n) =
        11 * mm_w5_expectedTwoChains 4 n ∧
      mm_w5_expectedTwoChains 2 n - mm_w5_expectedTwoChains 4 n =
        14 * mm_w5_expectedTwoChains 4 n) ∧
    mm_ratio_dim4.uncertainty / mm_ratio_dim4.value = 3 / 500 ∧
    mm_dim_inferred_from_ratio.uncertainty / mm_dim_inferred_from_ratio.value = 1 / 8 ∧
    (∀ v ∈ mm_ratio_dim4.interval, v ∈ Set.Icc (165 / 10000 : ℝ) (168 / 10000)) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨?_,
          by norm_num [mm_ratio_dim4],
          by norm_num [mm_dim_inferred_from_ratio],
          ?_, mmDimInferredTest_consistent⟩
  · intro n
    refine ⟨?_, ?_, ?_⟩
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_two, mmRatio_three]
      ring
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_three, mmRatio_four]
      ring
    · unfold mm_w5_expectedTwoChains
      rw [mmRatio_two, mmRatio_four]
      ring
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim4] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_s996_step_factor_deficit_from_one_third_and_reciprocal_ratios_matches_derived
assert_pure_kernel mm_s996_expected_two_chains_difference_and_dim4_relative_uncertainty_matches_derived

theorem mm_s1000_expected_two_chains_scale_doubling_and_step_factor_telescoping_matches_derived :
    (∀ (d : ℕ) (n : ℚ),
      mm_w5_expectedTwoChains d (2 * n) = 4 * mm_w5_expectedTwoChains d n ∧
      mm_w5_expectedTwoChains d (3 * n) = 9 * mm_w5_expectedTwoChains d n) ∧
    mm_w5_stepFactor 2 * mm_w5_stepFactor 3 = mmRatio 4 / mmRatio 2 ∧
    mm_w5_stepFactor 2 * mm_w5_stepFactor 3 * mm_w5_stepFactor 4 = mmRatio 5 / mmRatio 2 ∧
    4 * mm_ratio_dim2.value = 1 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_stepFactor, mmRatio_two, mmRatio_four],
          by norm_num [mm_w5_stepFactor, mmRatio_two, mmRatio_five_eq],
          by norm_num [mm_ratio_dim2],
          mmRatioDim2Test_consistent⟩
  intro d n
  refine ⟨?_, ?_⟩
  · unfold mm_w5_expectedTwoChains
    ring
  · unfold mm_w5_expectedTwoChains
    ring

theorem mm_s1000_harmonic_reciprocal_sum_and_dim4_inferred_margin_matches_derived :
    1 / mmRatio 2 + 1 / mmRatio 3 + 1 / mmRatio 4 = 80 ∧
    1 / mmRatio 2 + 1 / mmRatio 3 + 1 / mmRatio 4 + 1 / mmRatio 5 = 304 ∧
    (1 / mmRatio 4) * mm_ratio_dim4.value = 1 ∧
    (∀ d_val ∈ mm_dim_inferred_from_ratio.interval,
      d_val ^ 2 ∈ Set.Icc (49 / 4 : ℝ) (81 / 4)) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨by norm_num [mmRatio_two, mmRatio_three, mmRatio_four],
          by norm_num [mmRatio_two, mmRatio_three, mmRatio_four, mmRatio_five_eq],
          by norm_num [mmRatio_four, mm_ratio_dim4],
          ?_, mmRatioDim4Test_consistent, mmDimInferredTest_consistent⟩
  intro d_val hd
  rw [Measurement.interval, Set.mem_Icc] at hd
  rw [Set.mem_Icc]
  simp only [mm_dim_inferred_from_ratio] at hd
  push_cast at hd
  exact ⟨by nlinarith [hd.1, hd.2], by nlinarith [hd.1, hd.2]⟩

assert_pure_kernel mm_s1000_expected_two_chains_scale_doubling_and_step_factor_telescoping_matches_derived
assert_pure_kernel mm_s1000_harmonic_reciprocal_sum_and_dim4_inferred_margin_matches_derived

theorem mm_s1004_expected_two_chains_binomial_expansion_and_dim4_scaling_matches_derived :
    (∀ (d : ℕ) (n m : ℚ),
      mm_w5_expectedTwoChains d (n + m) =
        mm_w5_expectedTwoChains d n + mm_w5_expectedTwoChains d m + 2 * mmRatio d * n * m ∧
      mm_w5_expectedTwoChains d (n + m) + mm_w5_expectedTwoChains d (n - m) =
        2 * (mm_w5_expectedTwoChains d n + mm_w5_expectedTwoChains d m)) ∧
    mmRatio 2 / mmRatio 4 = 15 ∧
    mmRatio 3 / mmRatio 4 = 15 / 4 ∧
    mm_w5_expectedTwoChains 4 60 = 60 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨?_,
          by norm_num [mmRatio_two, mmRatio_four],
          by norm_num [mmRatio_three, mmRatio_four],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_four],
          mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩
  intro d n m
  refine ⟨?_, ?_⟩
  · unfold mm_w5_expectedTwoChains
    ring
  · unfold mm_w5_expectedTwoChains
    ring

theorem mm_s1004_step_factor_reciprocal_excess_and_dim4_reciprocal_enclosure_matches_derived :
    mm_w5_stepFactor 3 = mm_w5_stepFactor 5 ∧
    1 / mm_w5_stepFactor 2 - 3 = 1 ∧
    1 / mm_w5_stepFactor 3 - 3 = 3 / 4 ∧
    1 / mm_w5_stepFactor 4 - 3 = 11 / 15 ∧
    (∀ v ∈ mm_ratio_dim4.interval,
      60 * v ∈ Set.Icc (994 / 1000 : ℝ) (1006 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          ?_, mmDimInferredTest_consistent⟩
  intro v hv
  rw [Measurement.interval, Set.mem_Icc] at hv
  rw [Set.mem_Icc]
  simp only [mm_ratio_dim4] at hv
  push_cast at hv
  exact ⟨by linarith [hv.1], by linarith [hv.2]⟩

assert_pure_kernel mm_s1004_expected_two_chains_binomial_expansion_and_dim4_scaling_matches_derived
assert_pure_kernel mm_s1004_step_factor_reciprocal_excess_and_dim4_reciprocal_enclosure_matches_derived

theorem mm_s1008_expected_two_chains_polarization_and_five_dim_scaling_matches_derived :
    (∀ (d : ℕ) (n m : ℚ),
      mm_w5_expectedTwoChains d (n + m) + mm_w5_expectedTwoChains d (n - m) =
        2 * mm_w5_expectedTwoChains d n + 2 * mm_w5_expectedTwoChains d m ∧
      mm_w5_expectedTwoChains d (n + m) - mm_w5_expectedTwoChains d (n - m) =
        4 * mmRatio d * n * m) ∧
    mm_w5_expectedTwoChains 5 224 = 224 ∧
    mm_w5_expectedTwoChains 4 120 = 240 ∧
    mm_w5_expectedTwoChains 2 60 = 15 * mm_w5_expectedTwoChains 4 60 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_expectedTwoChains, mmRatio_five_eq],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_four],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_two, mmRatio_four],
          mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩
  intro d n m
  refine ⟨?_, ?_⟩
  · unfold mm_w5_expectedTwoChains
    ring
  · unfold mm_w5_expectedTwoChains
    ring

theorem mm_s1008_step_factor_differences_and_dim4_deviation_bounds_matches_derived :
    mm_w5_stepFactor 3 - mm_w5_stepFactor 2 = mmRatio 4 ∧
    mm_w5_stepFactor 4 - mm_w5_stepFactor 3 = 1 / 840 ∧
    mm_w5_stepFactor 4 - mm_w5_stepFactor 5 = 1 / 840 ∧
    mm_w5_stepFactor 4 - mm_w5_stepFactor 2 = 1 / 56 ∧
    (∀ v ∈ mm_ratio_dim4.interval, |v - 1 / 60| ≤ 1 / 10000) ∧
    (∀ d ∈ mm_dim_inferred_from_ratio.interval, |d - 4| ≤ 1 / 2) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨by norm_num [mm_w5_stepFactor, mmRatio_four],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          ?_, ?_, mmDimInferredTest_consistent⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    simp only [mm_ratio_dim4] at hv
    push_cast at hv
    rw [abs_le]
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro d hd
    rw [Measurement.interval, Set.mem_Icc] at hd
    simp only [mm_dim_inferred_from_ratio] at hd
    push_cast at hd
    rw [abs_le]
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

assert_pure_kernel mm_s1008_expected_two_chains_polarization_and_five_dim_scaling_matches_derived
assert_pure_kernel mm_s1008_step_factor_differences_and_dim4_deviation_bounds_matches_derived

theorem mm_s1012_chain_diff_matches_derived :
    (∀ (d : ℕ) (n : ℚ),
      mm_w5_expectedTwoChains d (n + 1) - 2 * mm_w5_expectedTwoChains d n +
        mm_w5_expectedTwoChains d (n - 1) = 2 * mmRatio d ∧
      mm_w5_expectedTwoChains d (n + 1) - mm_w5_expectedTwoChains d (n - 1) =
        4 * mmRatio d * n) ∧
    mm_w5_expectedTwoChains 6 840 = 840 ∧
    mm_w5_expectedTwoChains 4 180 = 540 ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim2Test) ∧
    TestablePrediction.isConsistent (alpha := MMRatioDim4Test) := by
  refine ⟨?_,
          by norm_num [mm_w5_expectedTwoChains, mmRatio, Nat.factorial],
          by norm_num [mm_w5_expectedTwoChains, mmRatio_four],
          mmRatioDim2Test_consistent, mmRatioDim4Test_consistent⟩
  intro d n
  refine ⟨?_, ?_⟩
  · unfold mm_w5_expectedTwoChains
    ring
  · unfold mm_w5_expectedTwoChains
    ring

theorem mm_s1012_step_sum_matches_derived :
    mm_w5_stepFactor 2 + mm_w5_stepFactor 3 + mm_w5_stepFactor 4 + mm_w5_stepFactor 5 =
      883 / 840 ∧
    1 / mm_w5_stepFactor 2 + 1 / mm_w5_stepFactor 3 + 1 / mm_w5_stepFactor 4 +
      1 / mm_w5_stepFactor 5 = 457 / 30 ∧
    1 / mmRatio 6 = 840 ∧
    (∀ v ∈ mm_ratio_dim4.interval,
      15 * v ∈ Set.Icc (2485 / 10000 : ℝ) (2515 / 10000)) ∧
    (∀ d_val ∈ mm_dim_inferred_from_ratio.interval,
      2 * d_val ∈ Set.Icc (7 : ℝ) 9) ∧
    TestablePrediction.isConsistent (alpha := MMDimInferredTest) := by
  refine ⟨by norm_num [mm_w5_stepFactor],
          by norm_num [mm_w5_stepFactor],
          by norm_num [mmRatio, Nat.factorial],
          ?_, ?_, mmDimInferredTest_consistent⟩
  · intro v hv
    rw [Measurement.interval, Set.mem_Icc] at hv
    rw [Set.mem_Icc]
    simp only [mm_ratio_dim4] at hv
    push_cast at hv
    exact ⟨by linarith [hv.1], by linarith [hv.2]⟩
  · intro d_val hd
    rw [Measurement.interval, Set.mem_Icc] at hd
    rw [Set.mem_Icc]
    simp only [mm_dim_inferred_from_ratio] at hd
    push_cast at hd
    exact ⟨by linarith [hd.1], by linarith [hd.2]⟩

assert_pure_kernel mm_s1012_chain_diff_matches_derived
assert_pure_kernel mm_s1012_step_sum_matches_derived

end PhysProof
