import PhysProof.Validation.Consistency
import PhysProof.Util.AssertPureKernel

/-! Falsifiability Pattern — Named contrapositive pattern -- if measurement violates bound, theory is falsified. -/

set_option linter.style.longLine false
namespace PhysProof

theorem Measurement.falsifies {m : Measurement} {T : Prop} {bound : Set ℝ}
    (hTheory : T → m.consistentWith bound)
    (hViolation : ¬ (m.consistentWith bound)) : ¬ T :=
  mt hTheory hViolation

theorem Measurement.falsifies' {m : Measurement} {T : Prop} {bound : Set ℝ}
    (hTheory : T → m.interval ⊆ bound)
    (hViolation : ¬ (m.interval ⊆ bound)) : ¬ T :=
  mt hTheory hViolation

private def toyMeasurement : Measurement where
  experimentName := "toy"
  source := "toy example"
  doi := ""
  year := 2024
  value := 3
  uncertainty := 1 / 10
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

private theorem toy_violates :
    ¬ (toyMeasurement.consistentWith (Set.Icc (0 : ℝ) 2)) := by
  rw [Measurement.consistentWith_Icc_iff]
  push_neg
  intro _
  simp [toyMeasurement]
  norm_num

example (T : Prop)
    (hTheory : T → toyMeasurement.consistentWith (Set.Icc (0 : ℝ) 2)) :
    ¬ T :=
  Measurement.falsifies hTheory toy_violates

example : ¬ (∀ x : ℝ, x ∈ toyMeasurement.interval → x ≤ 2) := by
  push_neg
  exact ⟨3, toyMeasurement.value_mem_interval, by norm_num⟩

theorem falsifiability_upper_overflow_matches_derived
    (m : Measurement) (lo hi : ℝ)
    (hover : hi < (m.value : ℝ) - m.uncertainty) :
    ¬ m.consistentWith (Set.Icc lo hi) ∧
    ∀ (T : Prop), (T → m.consistentWith (Set.Icc lo hi)) → ¬ T := by
  have hviol : ¬ m.consistentWith (Set.Icc lo hi) := by
    rw [Measurement.consistentWith_Icc_iff]
    push_neg
    intro _
    have hunc : (0 : ℝ) ≤ m.uncertainty := by exact_mod_cast m.uncertainty_nonneg
    linarith
  exact ⟨hviol, fun _ hT => Measurement.falsifies hT hviol⟩

theorem falsifiability_lower_underflow_matches_derived
    (m : Measurement) (lo hi : ℝ)
    (hunder : (m.value : ℝ) + m.uncertainty < lo) :
    ¬ m.consistentWith (Set.Icc lo hi) ∧
    ∀ (T : Prop), (T → m.consistentWith (Set.Icc lo hi)) → ¬ T := by
  have hviol : ¬ m.consistentWith (Set.Icc lo hi) := by
    rw [Measurement.consistentWith_Icc_iff]
    push_neg
    intro hlo
    have hunc : (0 : ℝ) ≤ m.uncertainty := by exact_mod_cast m.uncertainty_nonneg
    linarith
  exact ⟨hviol, fun _ hT => Measurement.falsifies hT hviol⟩

theorem falsifiability_toy_margin_matches_derived :
    toyMeasurement.value - toyMeasurement.uncertainty = 29 / 10 ∧
    toyMeasurement.value + toyMeasurement.uncertainty = 31 / 10 ∧
    (2 : ℝ) < (toyMeasurement.value : ℝ) - toyMeasurement.uncertainty ∧
    ¬ toyMeasurement.consistentWith (Set.Icc (0 : ℝ) 2) :=
  ⟨by simp [toyMeasurement]; norm_num,
   by simp [toyMeasurement]; norm_num,
   by simp [toyMeasurement]; norm_num,
   toy_violates⟩

theorem falsifiability_disjoint_interval_refutation_matches_derived
    (m₁ m₂ : Measurement)
    (hgap : (m₁.value : ℝ) + m₁.uncertainty < (m₂.value : ℝ) - m₂.uncertainty) :
    ¬ m₂.consistentWith m₁.interval ∧
    ¬ m₁.consistentWith m₂.interval ∧
    (∀ (T : Prop), (T → m₂.consistentWith m₁.interval) → ¬ T) ∧
    (∀ (T : Prop), (T → m₁.consistentWith m₂.interval) → ¬ T) := by
  have h₂ := falsifiability_upper_overflow_matches_derived
    m₂ ((m₁.value : ℝ) - m₁.uncertainty) ((m₁.value : ℝ) + m₁.uncertainty) hgap
  have h₁ := falsifiability_lower_underflow_matches_derived
    m₁ ((m₂.value : ℝ) - m₂.uncertainty) ((m₂.value : ℝ) + m₂.uncertainty) hgap
  exact ⟨h₂.1, h₁.1, h₂.2, h₁.2⟩

theorem falsifiability_toy_dual_bounds_matches_derived :
    (toyMeasurement.value - toyMeasurement.uncertainty) - 2 = 9 / 10 ∧
    4 - (toyMeasurement.value + toyMeasurement.uncertainty) = 9 / 10 ∧
    ¬ toyMeasurement.consistentWith (Set.Icc (4 : ℝ) 5) ∧
    (∀ (T : Prop), (T → toyMeasurement.interval ⊆ Set.Icc (0 : ℝ) 2) → ¬ T) := by
  refine ⟨by simp [toyMeasurement]; norm_num,
          by simp [toyMeasurement]; norm_num,
          ?_,
          fun _ hT => Measurement.falsifies' hT toy_violates⟩
  exact (falsifiability_lower_underflow_matches_derived toyMeasurement 4 5
    (by simp [toyMeasurement]; norm_num)).1

theorem falsifiability_narrow_window_refutation_matches_derived :
    (∀ (m : Measurement) (lo hi : ℝ),
      hi - lo < 2 * (m.uncertainty : ℝ) →
      ¬ m.consistentWith (Set.Icc lo hi) ∧
      ∀ (T : Prop), (T → m.consistentWith (Set.Icc lo hi)) → ¬ T) ∧
    2 * toyMeasurement.uncertainty - (61 / 20 - 59 / 20) = 1 / 10 ∧
    ¬ toyMeasurement.consistentWith (Set.Icc (59 / 20 : ℝ) (61 / 20)) := by
  refine ⟨?_, by simp [toyMeasurement]; norm_num, ?_⟩
  · intro m lo hi hnarrow
    have hviol : ¬ m.consistentWith (Set.Icc lo hi) := by
      rw [Measurement.consistentWith_Icc_iff]
      rintro ⟨hlo, hhi⟩
      linarith
    exact ⟨hviol, fun _ hT => Measurement.falsifies hT hviol⟩
  · rw [Measurement.consistentWith_Icc_iff]
    push_neg
    intro _
    simp [toyMeasurement]
    norm_num

theorem falsifiability_monotonic_subset_and_scaled_toy_matches_derived :
    (∀ (m : Measurement) (B₁ B₂ : Set ℝ),
      B₁ ⊆ B₂ → ¬ m.consistentWith B₂ →
      ¬ m.consistentWith B₁ ∧ ∀ (T : Prop), (T → m.consistentWith B₁) → ¬ T) ∧
    ((Measurement.scaleValue 2 toyMeasurement).value -
      (Measurement.scaleValue 2 toyMeasurement).uncertainty) - 5 = 4 / 5 ∧
    ¬ (Measurement.scaleValue 2 toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 5) ∧
    ¬ (Measurement.scaleValue 2 toyMeasurement).consistentWith (Set.Icc (1 : ℝ) 4) := by
  refine ⟨?_, by simp [Measurement.scaleValue, toyMeasurement]; norm_num, ?_, ?_⟩
  · intro m B₁ B₂ hsub hnotB₂
    have hnotB₁ : ¬ m.consistentWith B₁ :=
      fun hB₁ => hnotB₂ (Measurement.consistentWith_mono hB₁ hsub)
    exact ⟨hnotB₁, fun _ hT => Measurement.falsifies hT hnotB₁⟩
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue 2 toyMeasurement) 0 5
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue 2 toyMeasurement) 1 4
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1

theorem falsifiability_w16_reflected_toy_underflow_matches_derived :
    0 - ((Measurement.scaleValue (-1) toyMeasurement).value +
      (Measurement.scaleValue (-1) toyMeasurement).uncertainty) = 29 / 10 ∧
    (Measurement.scaleValue (-1) toyMeasurement).value -
      (Measurement.scaleValue (-1) toyMeasurement).uncertainty = -31 / 10 ∧
    ¬ (Measurement.scaleValue (-1) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    (∀ (T : Prop),
      (T → (Measurement.scaleValue (-1) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2)) →
      ¬ T) := by
  have href := falsifiability_lower_underflow_matches_derived
    (Measurement.scaleValue (-1) toyMeasurement) 0 2
    (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  exact ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         href.1, href.2⟩

theorem falsifiability_w16_half_scaled_toy_margins_matches_derived :
    (Measurement.scaleValue (1 / 2) toyMeasurement).value -
      (Measurement.scaleValue (1 / 2) toyMeasurement).uncertainty = 29 / 20 ∧
    2 - ((Measurement.scaleValue (1 / 2) toyMeasurement).value +
      (Measurement.scaleValue (1 / 2) toyMeasurement).uncertainty) = 9 / 20 ∧
    ((Measurement.scaleValue (1 / 2) toyMeasurement).value -
      (Measurement.scaleValue (1 / 2) toyMeasurement).uncertainty) - 1 = 9 / 20 ∧
    (Measurement.scaleValue (1 / 2) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    ¬ (Measurement.scaleValue (1 / 2) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 1) := by
  refine ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue (1 / 2) toyMeasurement) 0 1
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1

theorem falsifiability_w20_third_scaled_toy_margins_matches_derived :
    (Measurement.scaleValue (1 / 3) toyMeasurement).value -
      (Measurement.scaleValue (1 / 3) toyMeasurement).uncertainty = 29 / 30 ∧
    2 - ((Measurement.scaleValue (1 / 3) toyMeasurement).value +
      (Measurement.scaleValue (1 / 3) toyMeasurement).uncertainty) = 29 / 30 ∧
    ((Measurement.scaleValue (1 / 3) toyMeasurement).value -
      (Measurement.scaleValue (1 / 3) toyMeasurement).uncertainty) - 9 / 10 = 1 / 15 ∧
    (Measurement.scaleValue (1 / 3) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    ¬ (Measurement.scaleValue (1 / 3) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) (9 / 10)) := by
  refine ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue (1 / 3) toyMeasurement) 0 (9 / 10)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1

theorem falsifiability_w20_negative_half_scaled_toy_underflow_matches_derived :
    0 - ((Measurement.scaleValue (-1 / 2) toyMeasurement).value +
      (Measurement.scaleValue (-1 / 2) toyMeasurement).uncertainty) = 29 / 20 ∧
    (Measurement.scaleValue (-1 / 2) toyMeasurement).value -
      (Measurement.scaleValue (-1 / 2) toyMeasurement).uncertainty = -31 / 20 ∧
    ¬ (Measurement.scaleValue (-1 / 2) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    (∀ (T : Prop),
      (T → (Measurement.scaleValue (-1 / 2) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2)) →
      ¬ T) := by
  have href := falsifiability_lower_underflow_matches_derived
    (Measurement.scaleValue (-1 / 2) toyMeasurement) 0 2
    (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  exact ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         href.1, href.2⟩

theorem falsifiability_w24_quarter_scaled_toy_margins_matches_derived :
    (Measurement.scaleValue (1 / 4) toyMeasurement).value -
      (Measurement.scaleValue (1 / 4) toyMeasurement).uncertainty = 29 / 40 ∧
    1 - ((Measurement.scaleValue (1 / 4) toyMeasurement).value +
      (Measurement.scaleValue (1 / 4) toyMeasurement).uncertainty) = 9 / 40 ∧
    ((Measurement.scaleValue (1 / 4) toyMeasurement).value -
      (Measurement.scaleValue (1 / 4) toyMeasurement).uncertainty) - 7 / 10 = 1 / 40 ∧
    (Measurement.scaleValue (1 / 4) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 1) ∧
    ¬ (Measurement.scaleValue (1 / 4) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) (7 / 10)) := by
  refine ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue (1 / 4) toyMeasurement) 0 (7 / 10)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1

theorem falsifiability_w24_negative_third_scaled_toy_underflow_matches_derived :
    0 - ((Measurement.scaleValue (-1 / 3) toyMeasurement).value +
      (Measurement.scaleValue (-1 / 3) toyMeasurement).uncertainty) = 29 / 30 ∧
    (Measurement.scaleValue (-1 / 3) toyMeasurement).value -
      (Measurement.scaleValue (-1 / 3) toyMeasurement).uncertainty = -31 / 30 ∧
    ¬ (Measurement.scaleValue (-1 / 3) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    (∀ (T : Prop),
      (T → (Measurement.scaleValue (-1 / 3) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2)) →
      ¬ T) := by
  have href := falsifiability_lower_underflow_matches_derived
    (Measurement.scaleValue (-1 / 3) toyMeasurement) 0 2
    (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  exact ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         href.1, href.2⟩

theorem falsifiability_w28_fifth_scaled_toy_margins_matches_derived :
    (Measurement.scaleValue (1 / 5) toyMeasurement).value -
      (Measurement.scaleValue (1 / 5) toyMeasurement).uncertainty = 29 / 50 ∧
    1 - ((Measurement.scaleValue (1 / 5) toyMeasurement).value +
      (Measurement.scaleValue (1 / 5) toyMeasurement).uncertainty) = 19 / 50 ∧
    ((Measurement.scaleValue (1 / 5) toyMeasurement).value -
      (Measurement.scaleValue (1 / 5) toyMeasurement).uncertainty) - 11 / 20 = 3 / 100 ∧
    (Measurement.scaleValue (1 / 5) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 1) ∧
    ¬ (Measurement.scaleValue (1 / 5) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) (11 / 20)) := by
  refine ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue (1 / 5) toyMeasurement) 0 (11 / 20)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1

theorem falsifiability_w28_negative_quarter_scaled_toy_underflow_matches_derived :
    0 - ((Measurement.scaleValue (-1 / 4) toyMeasurement).value +
      (Measurement.scaleValue (-1 / 4) toyMeasurement).uncertainty) = 29 / 40 ∧
    (Measurement.scaleValue (-1 / 4) toyMeasurement).value -
      (Measurement.scaleValue (-1 / 4) toyMeasurement).uncertainty = -31 / 40 ∧
    ¬ (Measurement.scaleValue (-1 / 4) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    (∀ (T : Prop),
      (T → (Measurement.scaleValue (-1 / 4) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2)) →
      ¬ T) := by
  have href := falsifiability_lower_underflow_matches_derived
    (Measurement.scaleValue (-1 / 4) toyMeasurement) 0 2
    (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  exact ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         href.1, href.2⟩

theorem falsifiability_w32_sixth_scaled_toy_matches_derived :
    (Measurement.scaleValue (1 / 6) toyMeasurement).value -
      (Measurement.scaleValue (1 / 6) toyMeasurement).uncertainty = 29 / 60 ∧
    1 - ((Measurement.scaleValue (1 / 6) toyMeasurement).value +
      (Measurement.scaleValue (1 / 6) toyMeasurement).uncertainty) = 29 / 60 ∧
    ((Measurement.scaleValue (1 / 6) toyMeasurement).value -
      (Measurement.scaleValue (1 / 6) toyMeasurement).uncertainty) - 9 / 20 = 1 / 30 ∧
    (Measurement.scaleValue (1 / 6) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 1) ∧
    ¬ (Measurement.scaleValue (1 / 6) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) (9 / 20)) := by
  refine ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
          ?_, ?_⟩
  · exact Measurement.consistentWith_Icc _ _ _
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  · exact (falsifiability_upper_overflow_matches_derived
      (Measurement.scaleValue (1 / 6) toyMeasurement) 0 (9 / 20)
      (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)).1

theorem falsifiability_w32_neg_fifth_toy_matches_derived :
    0 - ((Measurement.scaleValue (-1 / 5) toyMeasurement).value +
      (Measurement.scaleValue (-1 / 5) toyMeasurement).uncertainty) = 29 / 50 ∧
    (Measurement.scaleValue (-1 / 5) toyMeasurement).value -
      (Measurement.scaleValue (-1 / 5) toyMeasurement).uncertainty = -31 / 50 ∧
    ¬ (Measurement.scaleValue (-1 / 5) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2) ∧
    (∀ (T : Prop),
      (T → (Measurement.scaleValue (-1 / 5) toyMeasurement).consistentWith (Set.Icc (0 : ℝ) 2)) →
      ¬ T) := by
  have href := falsifiability_lower_underflow_matches_derived
    (Measurement.scaleValue (-1 / 5) toyMeasurement) 0 2
    (by simp [Measurement.scaleValue, toyMeasurement]; norm_num)
  exact ⟨by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         by simp [Measurement.scaleValue, toyMeasurement]; norm_num,
         href.1, href.2⟩

assert_pure_kernel falsifiability_upper_overflow_matches_derived
assert_pure_kernel falsifiability_lower_underflow_matches_derived
assert_pure_kernel falsifiability_toy_margin_matches_derived
assert_pure_kernel falsifiability_disjoint_interval_refutation_matches_derived
assert_pure_kernel falsifiability_toy_dual_bounds_matches_derived
assert_pure_kernel falsifiability_narrow_window_refutation_matches_derived
assert_pure_kernel falsifiability_monotonic_subset_and_scaled_toy_matches_derived
assert_pure_kernel falsifiability_w16_reflected_toy_underflow_matches_derived
assert_pure_kernel falsifiability_w16_half_scaled_toy_margins_matches_derived
assert_pure_kernel falsifiability_w20_third_scaled_toy_margins_matches_derived
assert_pure_kernel falsifiability_w20_negative_half_scaled_toy_underflow_matches_derived
assert_pure_kernel falsifiability_w24_quarter_scaled_toy_margins_matches_derived
assert_pure_kernel falsifiability_w24_negative_third_scaled_toy_underflow_matches_derived
assert_pure_kernel falsifiability_w28_fifth_scaled_toy_margins_matches_derived
assert_pure_kernel falsifiability_w28_negative_quarter_scaled_toy_underflow_matches_derived
assert_pure_kernel falsifiability_w32_sixth_scaled_toy_matches_derived
assert_pure_kernel falsifiability_w32_neg_fifth_toy_matches_derived

end PhysProof
