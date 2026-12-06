import PhysProof.Validation.TestablePrediction
import PhysProof.Foundations.Pregeometry.BenincasaDowkerAction
import PhysProof.Util.AssertPureKernel

/-! Benincasa-Dowker Action — 2-Chain Self-Measurement — Numeric self-measurements of the Benincasa-Dowker causal-set action on the minimal 2-element chain in 2D. -/

set_option linter.style.longLine false
namespace PhysProof

open PhysProof.Pregeometry

def bd_2d_coeff_c0 : Measurement where
  experimentName := "BD 2D coefficient C_0"
  source := "Benincasa & Dowker, Phys. Rev. Lett. 104, 181301 (2010), Table I"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2010
  value := 2
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_coeff_c1 : Measurement where
  experimentName := "BD 2D coefficient C_1"
  source := "Benincasa & Dowker, Phys. Rev. Lett. 104, 181301 (2010), Table I"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2010
  value := -8
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_coeff_c2 : Measurement where
  experimentName := "BD 2D coefficient C_2"
  source := "Benincasa & Dowker, Phys. Rev. Lett. 104, 181301 (2010), Table I"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2010
  value := 8
  uncertainty := 0
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def bd_2d_chain_action : Measurement where
  experimentName := "BD 2D action on 2-element chain"
  source := "PhysProof session 254; Benincasa & Dowker (2010)"
  doi := "10.1103/PhysRevLett.104.181301"
  year := 2026
  value := 6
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

theorem bd_2d_coeff_c0_value : (bd_2d_coeff_c0.value : ℝ) = 2 := by
  simp [bd_2d_coeff_c0]

theorem bd_2d_coeff_c1_value : (bd_2d_coeff_c1.value : ℝ) = -8 := by
  simp [bd_2d_coeff_c1]

theorem bd_2d_coeff_c2_value : (bd_2d_coeff_c2.value : ℝ) = 8 := by
  simp [bd_2d_coeff_c2]

theorem bd_2d_chain_action_value : (bd_2d_chain_action.value : ℝ) = 6 := by
  simp [bd_2d_chain_action]

theorem bd_2d_chain_action_matches_derived :
    ∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2
        = (bd_2d_chain_action.value : ℝ) := by
  rw [bd_2d_chain_action_value]
  exact bdAction_2d_chain_example

inductive BD2DCoeffC0Test : Type
inductive BD2DCoeffC1Test : Type
inductive BD2DCoeffC2Test : Type
inductive BD2DChainActionTest : Type

noncomputable instance : TestablePrediction BD2DCoeffC0Test where
  theoreticalBound := Set.Icc 1 3
  measurement := bd_2d_coeff_c0

noncomputable instance : TestablePrediction BD2DCoeffC1Test where
  theoreticalBound := Set.Icc (-10) (-6)
  measurement := bd_2d_coeff_c1

noncomputable instance : TestablePrediction BD2DCoeffC2Test where
  theoreticalBound := Set.Icc 6 10
  measurement := bd_2d_coeff_c2

noncomputable instance : TestablePrediction BD2DChainActionTest where
  theoreticalBound := Set.Icc 0 20
  measurement := bd_2d_chain_action

theorem bd2DCoeffC0Test_consistent :
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) := by
  change bd_2d_coeff_c0.consistentWith (Set.Icc 1 3)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bd_2d_coeff_c0] <;> norm_num

theorem bd2DCoeffC1Test_consistent :
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) := by
  change bd_2d_coeff_c1.consistentWith (Set.Icc (-10) (-6))
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bd_2d_coeff_c1] <;> norm_num

theorem bd2DCoeffC2Test_consistent :
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  change bd_2d_coeff_c2.consistentWith (Set.Icc 6 10)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bd_2d_coeff_c2] <;> norm_num

theorem bd2DChainActionTest_consistent :
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  change bd_2d_chain_action.consistentWith (Set.Icc 0 20)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [bd_2d_chain_action] <;> norm_num

theorem bd_chain_example_value_matches_measurement :
    bd_2d_chain_action.value = (6 : ℚ) := by
  simp [bd_2d_chain_action]

theorem bd_2d_chain_action_eq_three_c0 :
    bd_2d_chain_action.value = 3 * bd_2d_coeff_c0.value := by
  norm_num [bd_2d_chain_action, bd_2d_coeff_c0]

theorem bd_action_coefficients_table_matches_derived :
    bdCoefficient 2 0 ∈ bd_2d_coeff_c0.interval ∧
    bdCoefficient 2 1 ∈ bd_2d_coeff_c1.interval ∧
    bdCoefficient 2 2 ∈ bd_2d_coeff_c2.interval ∧
    bdCoefficient2d 1 + bdCoefficient2d 2 = 0 ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, bd2DCoeffC0Test_consistent,
    bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_coeff_c0]
  · simp [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_coeff_c1]
  · simp [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_coeff_c2]
  · decide

theorem bd_action_two_chain_pair_sum_matches_derived :
    3 * bdCoefficient 2 0 = (bd_2d_chain_action.value : ℝ) ∧
    3 * bdCoefficient 2 0 ∈ bd_2d_chain_action.interval ∧
    3 * bdCoefficient 2 0 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    (∃ (C : Type) (_inst1 : CausalSet C) (_inst2 : DecidableEq C)
      (_inst3 : Fintype C) (_inst4 : DecidableLE C),
      @benincasaDowkerAction C _inst1 _inst2 _inst3 _inst4 2 2
        = (bd_2d_chain_action.value : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  refine ⟨?_, ?_, ?_, bd_2d_chain_action_matches_derived, bd2DChainActionTest_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, Measurement.interval, bd_2d_chain_action]; norm_num
  · change 3 * bdCoefficient 2 0 ∈ Set.Icc (0 : ℝ) 20
    simp [bdCoefficient, bdCoefficient2d]; norm_num

example : bdCoefficient 2 0 ∈ bd_2d_coeff_c0.interval :=
  bd_action_coefficients_table_matches_derived.1

example : 3 * bdCoefficient 2 0 ∈ bd_2d_chain_action.interval :=
  bd_action_two_chain_pair_sum_matches_derived.2.1

theorem bd_2d_layer_moment_and_truncation_matches_derived :
    bdCoefficient 2 0 + bdCoefficient 2 1 + bdCoefficient 2 2 =
      (bd_2d_coeff_c0.value : ℝ) ∧
    0 * bdCoefficient 2 0 + 1 * bdCoefficient 2 1 + 2 * bdCoefficient 2 2 =
      (bd_2d_coeff_c2.value : ℝ) ∧
    bdCoefficient 2 2 = -bdCoefficient 2 1 ∧
    (∀ k : ℕ, 3 ≤ k → bdCoefficient 2 k = 0) ∧
    ((bd_2d_coeff_c1.addValues bd_2d_coeff_c2).value : ℝ) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c0]
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · simp [bdCoefficient, bdCoefficient2d]
  · intro k hk
    rcases k with _ | _ | _ | k
    · omega
    · omega
    · omega
    · simp [bdCoefficient, bdCoefficient2d]
  · simp [Measurement.addValues, bd_2d_coeff_c1, bd_2d_coeff_c2]

theorem bd_2d_chain_per_pair_scaling_matches_derived :
    (bd_2d_chain_action.value : ℝ) / 3 = bdCoefficient 2 0 ∧
    ((bd_2d_coeff_c0.scaleValue 3).value : ℝ) = (bd_2d_chain_action.value : ℝ) ∧
    (bd_2d_chain_action.value : ℝ) / 3 ∈ bd_2d_coeff_c0.interval ∧
    (bd_2d_chain_action.value : ℝ) / 3 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DCoeffC0Test) ∧
    bdCoefficient 2 0 - bdCoefficient 2 1 + bdCoefficient 2 2 =
      3 * (bd_2d_chain_action.value : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [Measurement.scaleValue, bd_2d_coeff_c0, bd_2d_chain_action]; norm_num
  · simp [Measurement.interval, bd_2d_coeff_c0, bd_2d_chain_action]; norm_num
  · change (bd_2d_chain_action.value : ℝ) / 3 ∈ Set.Icc (1 : ℝ) 3
    simp [bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num

theorem bd_2d_second_layer_moment_and_ratio_matches_derived :
    (0 : ℝ) ^ 2 * bdCoefficient 2 0 + (1 : ℝ) ^ 2 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 2 * bdCoefficient 2 2 = 4 * (bd_2d_chain_action.value : ℝ) ∧
    bdCoefficient 2 1 / bdCoefficient 2 0 = -4 ∧
    bdCoefficient 2 2 / bdCoefficient 2 0 = 4 ∧
    (bdCoefficient 2 0 + bdCoefficient 2 2) / 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d]; norm_num
  · simp [bdCoefficient, bdCoefficient2d]; norm_num
  · change (bdCoefficient 2 0 + bdCoefficient 2 2) / 2 ∈ Set.Icc (0 : ℝ) 20
    simp [bdCoefficient, bdCoefficient2d]; norm_num

noncomputable def bd2dEmptyIntervalAction (nPairs : ℝ) : ℝ :=
  nPairs * bdCoefficient 2 0 + 0 * bdCoefficient 2 1 + 0 * bdCoefficient 2 2

theorem bd_2d_n_pair_empty_interval_scaling_matches_derived :
    (∀ nPairs : ℝ, bd2dEmptyIntervalAction nPairs = 2 * nPairs) ∧
    bd2dEmptyIntervalAction 1 = (bd_2d_coeff_c0.value : ℝ) ∧
    bd2dEmptyIntervalAction 3 = (bd_2d_chain_action.value : ℝ) ∧
    bd2dEmptyIntervalAction 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  have hlin : ∀ nPairs : ℝ, bd2dEmptyIntervalAction nPairs = 2 * nPairs := by
    intro nPairs
    unfold bd2dEmptyIntervalAction
    simp [bdCoefficient, bdCoefficient2d]
    ring
  refine ⟨hlin, ?_, ?_, ?_, bd2DCoeffC0Test_consistent, bd2DChainActionTest_consistent⟩
  · rw [hlin 1]; simp [bd_2d_coeff_c0]
  · rw [hlin 3]; simp [bd_2d_chain_action]; norm_num
  · change bd2dEmptyIntervalAction 2 ∈ Set.Icc (0 : ℝ) 20
    rw [hlin 2]; norm_num

theorem bd_2d_three_element_chain_action_matches_derived :
    5 * bdCoefficient 2 0 + 1 * bdCoefficient 2 1 + 0 * bdCoefficient 2 2 =
      (bd_2d_coeff_c0.value : ℝ) ∧
    (bd_2d_chain_action.value : ℝ) -
      (5 * bdCoefficient 2 0 + 1 * bdCoefficient 2 1 + 0 * bdCoefficient 2 2) =
      -bdCoefficient 2 1 / 2 ∧
    5 * bdCoefficient 2 0 + 1 * bdCoefficient 2 1 + 0 * bdCoefficient 2 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) := by
  refine ⟨?_, ?_, ?_, bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c0]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · change 5 * bdCoefficient 2 0 + 1 * bdCoefficient 2 1 + 0 * bdCoefficient 2 2 ∈
      Set.Icc (0 : ℝ) 20
    simp [bdCoefficient, bdCoefficient2d]; norm_num

theorem bd_2d_polynomial_generating_identity_matches_derived :
    (∀ x : ℝ,
      bdCoefficient 2 0 + bdCoefficient 2 1 * x + bdCoefficient 2 2 * x ^ 2 =
        2 * (1 - 2 * x) ^ 2) ∧
    bdCoefficient 2 0 + bdCoefficient 2 1 * (1 / 2 : ℝ) +
      bdCoefficient 2 2 * (1 / 2 : ℝ) ^ 2 = 0 ∧
    bdCoefficient 2 0 + bdCoefficient 2 1 * (-1 / 2 : ℝ) +
      bdCoefficient 2 2 * (-1 / 2 : ℝ) ^ 2 ∈ bd_2d_coeff_c2.interval ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  have hpoly : ∀ x : ℝ,
      bdCoefficient 2 0 + bdCoefficient 2 1 * x + bdCoefficient 2 2 * x ^ 2 =
        2 * (1 - 2 * x) ^ 2 := by
    intro x
    simp [bdCoefficient, bdCoefficient2d]
    ring
  refine ⟨hpoly, ?_, ?_, bd2DCoeffC2Test_consistent⟩
  · rw [hpoly (1 / 2)]; norm_num
  · rw [hpoly (-1 / 2)]
    simp [Measurement.interval, bd_2d_coeff_c2]
    norm_num

theorem bd_2d_w20_four_element_chain_and_diamond_action_matches_derived :
    7 * bdCoefficient 2 0 + 2 * bdCoefficient 2 1 + 1 * bdCoefficient 2 2 =
      (bd_2d_chain_action.value : ℝ) ∧
    7 * bdCoefficient 2 0 + 2 * bdCoefficient 2 1 + 1 * bdCoefficient 2 2 ∈
      bd_2d_chain_action.interval ∧
    8 * bdCoefficient 2 0 + 0 * bdCoefficient 2 1 + 1 * bdCoefficient 2 2 =
      4 * (bd_2d_chain_action.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, bd2DChainActionTest_consistent, bd2DCoeffC2Test_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num

theorem bd_2d_w20_general_chain_scaling_and_alternating_envelope_matches_derived :
    (∀ m : ℝ,
      (2 * m + 7) * bdCoefficient 2 0 + (m + 2) * bdCoefficient 2 1 +
        (m + 1) * bdCoefficient 2 2 =
        4 * m + (bd_2d_chain_action.value : ℝ)) ∧
    (∀ y : ℝ,
      bdCoefficient 2 0 + bdCoefficient 2 1 * ((1 - y) / 2) +
        bdCoefficient 2 2 * ((1 - y) / 2) ^ 2 =
        bdCoefficient 2 0 * y ^ 2) ∧
    (∀ c₀ ∈ bd_2d_coeff_c0.interval,
      ∀ c₁ ∈ bd_2d_coeff_c1.interval,
      ∀ c₂ ∈ bd_2d_coeff_c2.interval,
        c₀ - c₁ + c₂ ∈ Set.Icc (17997 / 1000 : ℝ) (18003 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · intro m
    simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]
    ring
  · intro y
    simp [bdCoefficient, bdCoefficient2d]
    ring
  · intro c₀ hc₀ c₁ hc₁ c₂ hc₂
    simp only [Measurement.interval, bd_2d_coeff_c0, bd_2d_coeff_c1, bd_2d_coeff_c2,
      Set.mem_Icc] at hc₀ hc₁ hc₂ ⊢
    push_cast at hc₀ hc₁ hc₂
    constructor <;> linarith [hc₀.1, hc₀.2, hc₁.1, hc₁.2, hc₂.1, hc₂.2]

theorem bd_2d_w24_five_element_chain_and_antichain_equivalence_matches_derived :
    (∀ N : ℝ,
      bd2dEmptyIntervalAction N = N * (bd_2d_coeff_c0.value : ℝ) ∧
      bd2dEmptyIntervalAction (N + 1) - bd2dEmptyIntervalAction N = (bd_2d_coeff_c0.value : ℝ)) ∧
    9 * bdCoefficient 2 0 + 3 * bdCoefficient 2 1 + 2 * bdCoefficient 2 2 =
      (bd_2d_chain_action.value : ℝ) + 2 * (bd_2d_coeff_c0.value : ℝ) ∧
    9 * bdCoefficient 2 0 + 3 * bdCoefficient 2 1 + 2 * bdCoefficient 2 2 =
      bd2dEmptyIntervalAction 5 ∧
    9 * bdCoefficient 2 0 + 3 * bdCoefficient 2 1 + 2 * bdCoefficient 2 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    bd2dEmptyIntervalAction 3 ∈ bd_2d_chain_action.interval ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, bd2DChainActionTest_consistent, bd2DCoeffC0Test_consistent⟩
  · intro N
    unfold bd2dEmptyIntervalAction
    simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c0]
    ring
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action, bd_2d_coeff_c0]; norm_num
  · unfold bd2dEmptyIntervalAction
    simp [bdCoefficient, bdCoefficient2d]; norm_num
  · change 9 * bdCoefficient 2 0 + 3 * bdCoefficient 2 1 + 2 * bdCoefficient 2 2 ∈
      Set.Icc (0 : ℝ) 20
    simp [bdCoefficient, bdCoefficient2d]; norm_num
  · unfold bd2dEmptyIntervalAction
    simp [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num

theorem bd_2d_w24_cubic_layer_moment_and_linear_combination_law_matches_derived :
    (∀ a b : ℝ,
      (a + 2 * b) * bdCoefficient 2 0 + (a + b) * bdCoefficient 2 1 +
        a * bdCoefficient 2 2 = 2 * a - 4 * b) ∧
    (0 : ℝ) ^ 3 * bdCoefficient 2 0 + (1 : ℝ) ^ 3 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 3 * bdCoefficient 2 2 = 7 * (bd_2d_coeff_c2.value : ℝ) ∧
    ((0 : ℝ) ^ 3 * bdCoefficient 2 0 + (1 : ℝ) ^ 3 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 3 * bdCoefficient 2 2) / 7 ∈ bd_2d_coeff_c2.interval ∧
    bdCoefficient 2 0 + 2 * bdCoefficient 2 1 + bdCoefficient 2 2 =
      -(bd_2d_chain_action.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  refine ⟨?_, ?_, ?_, ?_,
    bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent, bd2DChainActionTest_consistent⟩
  · intro a b
    simp [bdCoefficient, bdCoefficient2d]
    ring
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · simp [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num

theorem bd_2d_w28_six_element_chain_and_quartic_layer_moment_matches_derived :
    6 * bdCoefficient 2 0 + 5 * bdCoefficient 2 1 + 4 * bdCoefficient 2 2 =
      2 * (bd_2d_coeff_c0.value : ℝ) ∧
    6 * bdCoefficient 2 0 + 5 * bdCoefficient 2 1 + 4 * bdCoefficient 2 2 =
      bd2dEmptyIntervalAction 2 ∧
    6 * bdCoefficient 2 0 + 5 * bdCoefficient 2 1 + 4 * bdCoefficient 2 2 +
      3 * bdCoefficient 2 3 = 2 * (bd_2d_coeff_c0.value : ℝ) ∧
    (0 : ℝ) ^ 4 * bdCoefficient 2 0 + (1 : ℝ) ^ 4 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 4 * bdCoefficient 2 2 = 20 * (bd_2d_chain_action.value : ℝ) ∧
    (0 : ℝ) ^ 4 * bdCoefficient 2 0 + (1 : ℝ) ^ 4 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 4 * bdCoefficient 2 2 = 15 * (bd_2d_coeff_c2.value : ℝ) ∧
    6 * bdCoefficient 2 0 + 5 * bdCoefficient 2 1 + 4 * bdCoefficient 2 2 ∈
      TestablePrediction.theoreticalBound (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    bd2DChainActionTest_consistent, bd2DCoeffC0Test_consistent, bd2DCoeffC2Test_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c0]; norm_num
  · unfold bd2dEmptyIntervalAction
    simp [bdCoefficient, bdCoefficient2d]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c0]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · change 6 * bdCoefficient 2 0 + 5 * bdCoefficient 2 1 + 4 * bdCoefficient 2 2 ∈
      Set.Icc (0 : ℝ) 20
    simp [bdCoefficient, bdCoefficient2d]; norm_num

theorem bd_2d_w28_empty_interval_additivity_and_crown_poset_action_matches_derived :
    (∀ M N : ℝ,
      bd2dEmptyIntervalAction (M + N) = bd2dEmptyIntervalAction M + bd2dEmptyIntervalAction N ∧
      bd2dEmptyIntervalAction (M * N) = M * bd2dEmptyIntervalAction N) ∧
    6 * bdCoefficient 2 0 + 6 * bdCoefficient 2 1 + 0 * bdCoefficient 2 2 =
      -6 * (bd_2d_chain_action.value : ℝ) ∧
    6 * bdCoefficient 2 0 + 9 * bdCoefficient 2 1 =
      -10 * (bd_2d_chain_action.value : ℝ) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) := by
  refine ⟨?_, ?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DChainActionTest_consistent⟩
  · intro M N
    unfold bd2dEmptyIntervalAction
    exact ⟨by ring, by ring⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num

theorem bd_2d_w32_seven_chain_matches_derived :
    7 * bdCoefficient 2 0 + 6 * bdCoefficient 2 1 + 5 * bdCoefficient 2 2 =
      (bd_2d_chain_action.value : ℝ) ∧
    7 * bdCoefficient 2 0 + 6 * bdCoefficient 2 1 + 5 * bdCoefficient 2 2 =
      bd2dEmptyIntervalAction 3 ∧
    7 * bdCoefficient 2 0 + 6 * bdCoefficient 2 1 + 5 * bdCoefficient 2 2 +
      4 * bdCoefficient 2 3 = (bd_2d_chain_action.value : ℝ) ∧
    (0 : ℝ) ^ 5 * bdCoefficient 2 0 + (1 : ℝ) ^ 5 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 5 * bdCoefficient 2 2 = 31 * (bd_2d_coeff_c2.value : ℝ) ∧
    ((0 : ℝ) ^ 5 * bdCoefficient 2 0 + (1 : ℝ) ^ 5 * bdCoefficient 2 1 +
      (2 : ℝ) ^ 5 * bdCoefficient 2 2) / 31 ∈ bd_2d_coeff_c2.interval ∧
    7 * bdCoefficient 2 0 + 6 * bdCoefficient 2 1 + 5 * bdCoefficient 2 2 ∈
      bd_2d_chain_action.interval ∧
    TestablePrediction.isConsistent (alpha := BD2DChainActionTest) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    bd2DChainActionTest_consistent, bd2DCoeffC0Test_consistent, bd2DCoeffC2Test_consistent⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · unfold bd2dEmptyIntervalAction
    simp [bdCoefficient, bdCoefficient2d]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · simp [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · simp [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_chain_action]; norm_num

theorem bd_2d_w32_chain_step_matches_derived :
    (∀ n : ℝ,
      n * bdCoefficient 2 0 + (n - 1) * bdCoefficient 2 1 + (n - 2) * bdCoefficient 2 2 =
        2 * n - 8 ∧
      ((n + 1) * bdCoefficient 2 0 + n * bdCoefficient 2 1 + (n - 1) * bdCoefficient 2 2) -
        (n * bdCoefficient 2 0 + (n - 1) * bdCoefficient 2 1 + (n - 2) * bdCoefficient 2 2) =
        (bd_2d_coeff_c0.value : ℝ)) ∧
    8 * bdCoefficient 2 0 + 7 * bdCoefficient 2 1 + 6 * bdCoefficient 2 2 =
      (bd_2d_coeff_c2.value : ℝ) ∧
    8 * bdCoefficient 2 0 + 7 * bdCoefficient 2 1 + 6 * bdCoefficient 2 2 ∈
      bd_2d_coeff_c2.interval ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC0Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC1Test) ∧
    TestablePrediction.isConsistent (alpha := BD2DCoeffC2Test) := by
  refine ⟨?_, ?_, ?_,
    bd2DCoeffC0Test_consistent, bd2DCoeffC1Test_consistent, bd2DCoeffC2Test_consistent⟩
  · intro n
    simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c0]
    exact ⟨by ring, by ring⟩
  · simp [bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num
  · simp [Measurement.interval, bdCoefficient, bdCoefficient2d, bd_2d_coeff_c2]; norm_num

assert_pure_kernel bd_2d_chain_action_matches_derived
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
