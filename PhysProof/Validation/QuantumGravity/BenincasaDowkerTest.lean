import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Util.AssertPureKernel

/-! Benincasa-Dowker Action in Two Dimensions — The 2010 weights, the action of one element and of a two-element chain, and the values that hand-counted intervals give for longer chains and small posets. -/

set_option linter.style.longLine false
namespace PhysProof

open PhysProof.Pregeometry

def bd_2d_coeff_c0 : Measurement where
  experimentName := "BD 2D coefficient C_0"
  source := "Benincasa & Dowker, Phys. Rev. Lett. 104, 181301 (2010), 2D action S = N - 2 N_1 + 4 N_2 - 2 N_3"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2010
  value := -2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_coeff_c1 : Measurement where
  experimentName := "BD 2D coefficient C_1"
  source := "Benincasa & Dowker, Phys. Rev. Lett. 104, 181301 (2010), 2D action S = N - 2 N_1 + 4 N_2 - 2 N_3"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2010
  value := 4
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_coeff_c2 : Measurement where
  experimentName := "BD 2D coefficient C_2"
  source := "Benincasa & Dowker, Phys. Rev. Lett. 104, 181301 (2010), 2D action S = N - 2 N_1 + 4 N_2 - 2 N_3"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2010
  value := -2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_chain_action : Measurement where
  experimentName := "BD 2D action on 2-element chain"
  source := "Computed by PhysProof from the action of Benincasa & Dowker (2010)"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2026
  value := 0
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_single_element_action : Measurement where
  experimentName := "BD 2D action on a single element"
  source := "Computed by PhysProof from the action of Benincasa & Dowker (2010)"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2026
  value := 1
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem bd_2d_coeff_c0_matches :
    ((bdCoefficient2d 0 : ℤ) : ℚ) = bd_2d_coeff_c0.value := by
  simp [bdCoefficient2d, bd_2d_coeff_c0]

theorem bd_2d_coeff_c1_matches :
    ((bdCoefficient2d 1 : ℤ) : ℚ) = bd_2d_coeff_c1.value := by
  simp [bdCoefficient2d, bd_2d_coeff_c1]

theorem bd_2d_coeff_c2_matches :
    ((bdCoefficient2d 2 : ℤ) : ℚ) = bd_2d_coeff_c2.value := by
  simp [bdCoefficient2d, bd_2d_coeff_c2]

theorem bd_2d_coeff_c0_value : (bd_2d_coeff_c0.value : ℝ) = -2 := by
  simp [bd_2d_coeff_c0]

theorem bd_2d_coeff_c1_value : (bd_2d_coeff_c1.value : ℝ) = 4 := by
  simp [bd_2d_coeff_c1]

theorem bd_2d_coeff_c2_value : (bd_2d_coeff_c2.value : ℝ) = -2 := by
  simp [bd_2d_coeff_c2]

theorem bd_2d_chain_action_value : (bd_2d_chain_action.value : ℝ) = 0 := by
  simp [bd_2d_chain_action]

theorem bd_2d_single_element_action_value : (bd_2d_single_element_action.value : ℝ) = 1 := by
  simp [bd_2d_single_element_action]

theorem bd_2d_chain_action_matches_derived :
    ∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2
        = (bd_2d_chain_action.value : ℝ) := by
  rw [bd_2d_chain_action_value]
  exact bdAction_2d_chain_example

theorem bd_2d_single_element_action_matches_derived :
    ∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2
        = (bd_2d_single_element_action.value : ℝ) := by
  rw [bd_2d_single_element_action_value]
  exact bdAction_2d_single_element_example

inductive BD2DCoeffC0Test : Type
inductive BD2DCoeffC1Test : Type
inductive BD2DCoeffC2Test : Type
inductive BD2DChainActionTest : Type

noncomputable instance : TestablePrediction BD2DCoeffC0Test where
  theoreticalBound := Set.Icc (-3) (-1)
  measurement := bd_2d_coeff_c0

noncomputable instance : TestablePrediction BD2DCoeffC1Test where
  theoreticalBound := Set.Icc 3 5
  measurement := bd_2d_coeff_c1

noncomputable instance : TestablePrediction BD2DCoeffC2Test where
  theoreticalBound := Set.Icc (-3) (-1)
  measurement := bd_2d_coeff_c2

noncomputable instance : TestablePrediction BD2DChainActionTest where
  theoreticalBound := Set.Icc (-1) 1
  measurement := bd_2d_chain_action

theorem bd2DCoeffC0Test_consistent :
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) := by
  change bd_2d_coeff_c0.consistentWith (Set.Icc (-3) (-1))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [bd_2d_coeff_c0]

theorem bd2DCoeffC1Test_consistent :
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) := by
  change bd_2d_coeff_c1.consistentWith (Set.Icc 3 5)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [bd_2d_coeff_c1]

theorem bd2DCoeffC2Test_consistent :
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  change bd_2d_coeff_c2.consistentWith (Set.Icc (-3) (-1))
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [bd_2d_coeff_c2]

theorem bd2DChainActionTest_consistent :
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  change bd_2d_chain_action.consistentWith (Set.Icc (-1) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> norm_num [bd_2d_chain_action]

theorem bd_chain_example_value_matches_measurement :
    bd_2d_chain_action.value = (0 : ℚ) := by
  simp [bd_2d_chain_action]

theorem bd_2d_chain_action_eq_two_plus_c0 :
    bd_2d_chain_action.value = 2 + bd_2d_coeff_c0.value := by
  norm_num [bd_2d_chain_action, bd_2d_coeff_c0]

theorem bd_action_coefficients_table_matches_derived :
    bdCoefficient 2 0 ∈ bd_2d_coeff_c0.interval ∧
    bdCoefficient 2 1 ∈ bd_2d_coeff_c1.interval ∧
    bdCoefficient 2 2 ∈ bd_2d_coeff_c2.interval ∧
    bdCoefficient2d 0 + bdCoefficient2d 1 + bdCoefficient2d 2 = 0 ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, by decide, bd2DCoeffC0Test_consistent,
    bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · norm_num [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_coeff_c0]
  · norm_num [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_coeff_c1]
  · norm_num [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_coeff_c2]

noncomputable def bd2dCountedAction (n n₁ n₂ n₃ : ℝ) : ℝ :=
  n * bdElementCoefficient 2 + n₁ * bdCoefficient 2 0 + n₂ * bdCoefficient 2 1 +
    n₃ * bdCoefficient 2 2

theorem bd2dCountedAction_eq (n n₁ n₂ n₃ : ℝ) :
    bd2dCountedAction n n₁ n₂ n₃ = n - 2 * n₁ + 4 * n₂ - 2 * n₃ := by
  simp only [bd2dCountedAction, bdElementCoefficient, bdCoefficient, bdCoefficient2d, ↓reduceIte]
  push_cast
  ring

theorem bd_action_two_chain_pair_sum_matches_derived :
    bd2dCountedAction 2 1 0 0 = (bd_2d_chain_action.value : ℝ) ∧
    bd2dCountedAction 2 1 0 0 ∈ bd_2d_chain_action.interval ∧
    bd2dCountedAction 2 1 0 0 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    (∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2
        = (bd_2d_chain_action.value : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  rw [bd2dCountedAction_eq]
  refine ⟨?_, ?_, ?_, bd_2d_chain_action_matches_derived, bd2DChainActionTest_consistent⟩
  · norm_num [bd_2d_chain_action]
  · norm_num [Measurement.interval, bd_2d_chain_action]
  · change (2 - 2 * 1 + 4 * 0 - 2 * 0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1
    norm_num

example : bdCoefficient 2 0 ∈ bd_2d_coeff_c0.interval :=
  bd_action_coefficients_table_matches_derived.1

example : bd2dCountedAction 2 1 0 0 ∈ bd_2d_chain_action.interval :=
  bd_action_two_chain_pair_sum_matches_derived.2.1

theorem bd_2d_layer_moment_and_truncation_matches_derived :
    bdCoefficient 2 0 + bdCoefficient 2 1 + bdCoefficient 2 2 = 0 ∧
    0 * bdCoefficient 2 0 + 1 * bdCoefficient 2 1 + 2 * bdCoefficient 2 2 = 0 ∧
    bdCoefficient 2 2 = bdCoefficient 2 0 ∧
    (∀ k : ℕ, 3 ≤ k → bdCoefficient 2 k = 0) ∧
    ((bd_2d_coeff_c1.addValues bd_2d_coeff_c2).value : ℝ) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bdCoefficient, bdCoefficient2d]
  · norm_num [bdCoefficient, bdCoefficient2d]
  · norm_num [bdCoefficient, bdCoefficient2d]
  · intro k hk
    rcases k with _ | _ | _ | k
    · omega
    · omega
    · omega
    · simp [bdCoefficient, bdCoefficient2d]
  · norm_num [Measurement.addValues, bd_2d_coeff_c1, bd_2d_coeff_c2]

theorem bd_2d_chain_per_pair_scaling_matches_derived :
    (bd_2d_chain_action.value : ℝ) - 2 * bdElementCoefficient 2 = bdCoefficient 2 0 ∧
    ((bd_2d_coeff_c0.scaleValue 3).value : ℝ) = -6 ∧
    (bd_2d_chain_action.value : ℝ) - 2 ∈ bd_2d_coeff_c0.interval ∧
    (bd_2d_chain_action.value : ℝ) - 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DCoeffC0Test) ∧
    bdCoefficient 2 0 - bdCoefficient 2 1 + bdCoefficient 2 2 = -8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [bdElementCoefficient, bdCoefficient, bdCoefficient2d, bd_2d_chain_action]
  · norm_num [Measurement.scaleValue, bd_2d_coeff_c0]
  · norm_num [Measurement.interval, bd_2d_coeff_c0, bd_2d_chain_action]
  · change (bd_2d_chain_action.value : ℝ) - 2 ∈ Set.Icc (-3 : ℝ) (-1)
    norm_num [bd_2d_chain_action]
  · norm_num [bdCoefficient, bdCoefficient2d]

theorem bd_2d_second_layer_moment_and_ratio_matches_derived :
    (0 : ℝ) ^ 2 * bdCoefficient 2 0 + (1 : ℝ) ^ 2 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 2 * bdCoefficient 2 2 = -4 ∧
    bdCoefficient 2 1 / bdCoefficient 2 0 = -2 ∧
    bdCoefficient 2 2 / bdCoefficient 2 0 = 1 ∧
    (bdCoefficient 2 0 + bdCoefficient 2 2) / 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · norm_num [bdCoefficient, bdCoefficient2d]
  · norm_num [bdCoefficient, bdCoefficient2d]
  · norm_num [bdCoefficient, bdCoefficient2d]
  · change (bdCoefficient 2 0 + bdCoefficient 2 2) / 2 ∈ Set.Icc (-3 : ℝ) (-1)
    norm_num [bdCoefficient, bdCoefficient2d]

noncomputable def bd2dEmptyIntervalAction (nPairs : ℝ) : ℝ :=
  nPairs * bdCoefficient 2 0

theorem bd2dEmptyIntervalAction_eq (nPairs : ℝ) :
    bd2dEmptyIntervalAction nPairs = -2 * nPairs := by
  simp only [bd2dEmptyIntervalAction, bdCoefficient, bdCoefficient2d, ↓reduceIte]
  push_cast
  ring

theorem bd_2d_n_pair_empty_interval_scaling_matches_derived :
    (∀ nPairs : ℝ, bd2dEmptyIntervalAction nPairs = -2 * nPairs) ∧
    bd2dEmptyIntervalAction 1 = (bd_2d_coeff_c0.value : ℝ) ∧
    2 + bd2dEmptyIntervalAction 1 = (bd_2d_chain_action.value : ℝ) ∧
    bd2dEmptyIntervalAction 1 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  refine ⟨bd2dEmptyIntervalAction_eq, ?_, ?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DChainActionTest_consistent⟩
  · norm_num [bd2dEmptyIntervalAction_eq, bd_2d_coeff_c0]
  · norm_num [bd2dEmptyIntervalAction_eq, bd_2d_chain_action]
  · change bd2dEmptyIntervalAction 1 ∈ Set.Icc (-3 : ℝ) (-1)
    norm_num [bd2dEmptyIntervalAction_eq]

theorem bd_2d_three_element_chain_action_matches_derived :
    bd2dCountedAction 3 2 1 0 = 3 ∧
    bd2dCountedAction 3 2 1 0 - (bd_2d_chain_action.value : ℝ) =
      bdElementCoefficient 2 + bdCoefficient 2 0 + bdCoefficient 2 1 ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) := by
  rw [bd2dCountedAction_eq]
  refine ⟨by norm_num, ?_, bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent⟩
  norm_num [bdElementCoefficient, bdCoefficient, bdCoefficient2d, bd_2d_chain_action]

theorem bd_2d_polynomial_generating_identity_matches_derived :
    (∀ x : ℝ,
      bdCoefficient 2 0 + bdCoefficient 2 1 * x + bdCoefficient 2 2 * x ^ 2 =
        -2 * (1 - x) ^ 2) ∧
    bdCoefficient 2 0 + bdCoefficient 2 1 * 1 + bdCoefficient 2 2 * 1 ^ 2 = 0 ∧
    bdCoefficient 2 0 + bdCoefficient 2 1 * 2 + bdCoefficient 2 2 * 2 ^ 2 ∈
      bd_2d_coeff_c2.interval ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  have hpoly : ∀ x : ℝ,
      bdCoefficient 2 0 + bdCoefficient 2 1 * x + bdCoefficient 2 2 * x ^ 2 =
        -2 * (1 - x) ^ 2 := by
    intro x
    simp only [bdCoefficient, bdCoefficient2d, ↓reduceIte]
    push_cast
    ring
  refine ⟨hpoly, ?_, ?_, bd2DCoeffC2Test_consistent⟩
  · rw [hpoly 1]
    norm_num
  · rw [hpoly 2]
    norm_num [Measurement.interval, bd_2d_coeff_c2]

theorem bd_2d_w20_four_element_chain_and_diamond_action_matches_derived :
    bd2dCountedAction 4 3 2 1 = 4 ∧
    bd2dCountedAction 4 4 0 1 = -6 ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, bd2DChainActionTest_consistent, bd2DCoeffC2Test_consistent⟩
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq]

theorem bd_2d_w20_general_chain_scaling_and_alternating_envelope_matches_derived :
    (∀ m : ℝ, bd2dCountedAction (m + 3) (m + 2) (m + 1) m = m + 3) ∧
    (∀ y : ℝ,
      bdCoefficient 2 0 + bdCoefficient 2 1 * (1 - y) + bdCoefficient 2 2 * (1 - y) ^ 2 =
        bdCoefficient 2 0 * y ^ 2) ∧
    (∀ c₀ ∈ bd_2d_coeff_c0.interval,
      ∀ c₁ ∈ bd_2d_coeff_c1.interval,
      ∀ c₂ ∈ bd_2d_coeff_c2.interval,
        c₀ - c₁ + c₂ ∈ Set.Icc (-8 : ℝ) (-8)) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · intro m
    rw [bd2dCountedAction_eq]
    ring
  · intro y
    simp only [bdCoefficient, bdCoefficient2d, ↓reduceIte]
    push_cast
    ring
  · intro c₀ hc₀ c₁ hc₁ c₂ hc₂
    simp only [Measurement.interval, bd_2d_coeff_c0, bd_2d_coeff_c1, bd_2d_coeff_c2,
      Set.mem_Icc] at hc₀ hc₁ hc₂ ⊢
    push_cast at hc₀ hc₁ hc₂
    constructor <;> linarith [hc₀.1, hc₀.2, hc₁.1, hc₁.2, hc₂.1, hc₂.2]

theorem bd_2d_w24_five_element_chain_and_antichain_equivalence_matches_derived :
    (∀ N : ℝ,
      bd2dCountedAction N 0 0 0 = N ∧
      bd2dEmptyIntervalAction (N + 1) - bd2dEmptyIntervalAction N = (bd_2d_coeff_c0.value : ℝ)) ∧
    bd2dCountedAction 5 4 3 2 = 5 ∧
    bd2dCountedAction 5 4 3 2 = bd2dCountedAction 5 0 0 0 ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) := by
  refine ⟨?_, ?_, ?_, bd2DChainActionTest_consistent, bd2DCoeffC0Test_consistent⟩
  · intro N
    rw [bd2dCountedAction_eq, bd2dEmptyIntervalAction_eq, bd2dEmptyIntervalAction_eq,
      bd_2d_coeff_c0_value]
    constructor <;> ring
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq]

theorem bd_2d_w24_cubic_layer_moment_and_linear_combination_law_matches_derived :
    (∀ a b : ℝ,
      (a + 2 * b) * bdCoefficient 2 0 + (a + b) * bdCoefficient 2 1 +
        a * bdCoefficient 2 2 = 0) ∧
    (0 : ℝ) ^ 3 * bdCoefficient 2 0 + (1 : ℝ) ^ 3 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 3 * bdCoefficient 2 2 = 6 * (bd_2d_coeff_c2.value : ℝ) ∧
    ((0 : ℝ) ^ 3 * bdCoefficient 2 0 + (1 : ℝ) ^ 3 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 3 * bdCoefficient 2 2) / 6 ∈ bd_2d_coeff_c2.interval ∧
    bdCoefficient 2 0 + 2 * bdCoefficient 2 1 + bdCoefficient 2 2 =
      (bd_2d_coeff_c1.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent, bd2DChainActionTest_consistent⟩
  · intro a b
    simp only [bdCoefficient, bdCoefficient2d, ↓reduceIte]
    push_cast
    ring
  · norm_num [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]
  · norm_num [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]
  · norm_num [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c1]

theorem bd_2d_w28_six_element_chain_and_quartic_layer_moment_matches_derived :
    bd2dCountedAction 6 5 4 3 = 6 ∧
    bd2dCountedAction 6 5 4 3 = bd2dCountedAction 6 0 0 0 ∧
    bd2dCountedAction 6 5 4 3 + 2 * bdCoefficient 2 3 = 6 ∧
    (0 : ℝ) ^ 4 * bdCoefficient 2 0 + (1 : ℝ) ^ 4 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 4 * bdCoefficient 2 2 = -7 * (bd_2d_coeff_c1.value : ℝ) ∧
    (0 : ℝ) ^ 4 * bdCoefficient 2 0 + (1 : ℝ) ^ 4 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 4 * bdCoefficient 2 2 = 14 * (bd_2d_coeff_c2.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    bd2DChainActionTest_consistent, bd2DCoeffC0Test_consistent, bd2DCoeffC2Test_consistent⟩
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq, bdCoefficient, bdCoefficient2d]
  · norm_num [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c1]
  · norm_num [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]

theorem bd_2d_w28_empty_interval_additivity_and_crown_poset_action_matches_derived :
    (∀ M N : ℝ,
      bd2dEmptyIntervalAction (M + N) = bd2dEmptyIntervalAction M + bd2dEmptyIntervalAction N ∧
      bd2dEmptyIntervalAction (M * N) = M * bd2dEmptyIntervalAction N) ∧
    bd2dCountedAction 6 6 0 0 = -6 ∧
    bd2dCountedAction 6 9 0 0 = -12 ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  refine ⟨?_, ?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DChainActionTest_consistent⟩
  · intro M N
    unfold bd2dEmptyIntervalAction
    exact ⟨by ring, by ring⟩
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq]

theorem bd_2d_w32_seven_chain_matches_derived :
    bd2dCountedAction 7 6 5 4 = 7 ∧
    bd2dCountedAction 7 6 5 4 = bd2dCountedAction 7 0 0 0 ∧
    bd2dCountedAction 7 6 5 4 + 3 * bdCoefficient 2 3 = 7 ∧
    (0 : ℝ) ^ 5 * bdCoefficient 2 0 + (1 : ℝ) ^ 5 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 5 * bdCoefficient 2 2 = 30 * (bd_2d_coeff_c2.value : ℝ) ∧
    ((0 : ℝ) ^ 5 * bdCoefficient 2 0 + (1 : ℝ) ^ 5 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 5 * bdCoefficient 2 2) / 30 ∈ bd_2d_coeff_c2.interval ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_,
    bd2DChainActionTest_consistent, bd2DCoeffC0Test_consistent, bd2DCoeffC2Test_consistent⟩
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq]
  · norm_num [bd2dCountedAction_eq, bdCoefficient, bdCoefficient2d]
  · norm_num [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]
  · norm_num [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]

theorem bd_2d_w32_chain_step_matches_derived :
    (∀ n : ℝ,
      bd2dCountedAction n (n - 1) (n - 2) (n - 3) = n ∧
      bd2dCountedAction (n + 1) n (n - 1) (n - 2) -
        bd2dCountedAction n (n - 1) (n - 2) (n - 3) = 1) ∧
    bd2dCountedAction 8 7 6 5 = 8 ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · intro n
    rw [bd2dCountedAction_eq, bd2dCountedAction_eq]
    constructor <;> ring
  · norm_num [bd2dCountedAction_eq]

assert_pure_kernel bd_2d_chain_action_matches_derived
assert_pure_kernel bd_2d_single_element_action_matches_derived
assert_pure_kernel bd_action_coefficients_table_matches_derived
assert_pure_kernel bd_action_two_chain_pair_sum_matches_derived
assert_pure_kernel bd_2d_layer_moment_and_truncation_matches_derived
assert_pure_kernel bd_2d_chain_per_pair_scaling_matches_derived
assert_pure_kernel bd_2d_second_layer_moment_and_ratio_matches_derived
assert_pure_kernel bd_2d_n_pair_empty_interval_scaling_matches_derived
assert_pure_kernel bd_2d_three_element_chain_action_matches_derived
assert_pure_kernel bd_2d_polynomial_generating_identity_matches_derived
assert_pure_kernel bd_2d_w20_four_element_chain_and_diamond_action_matches_derived
assert_pure_kernel bd_2d_w20_general_chain_scaling_and_alternating_envelope_matches_derived
assert_pure_kernel bd_2d_w24_five_element_chain_and_antichain_equivalence_matches_derived
assert_pure_kernel bd_2d_w24_cubic_layer_moment_and_linear_combination_law_matches_derived
assert_pure_kernel bd_2d_w28_six_element_chain_and_quartic_layer_moment_matches_derived
assert_pure_kernel bd_2d_w28_empty_interval_additivity_and_crown_poset_action_matches_derived
assert_pure_kernel bd_2d_w32_seven_chain_matches_derived
assert_pure_kernel bd_2d_w32_chain_step_matches_derived

end PhysProof
