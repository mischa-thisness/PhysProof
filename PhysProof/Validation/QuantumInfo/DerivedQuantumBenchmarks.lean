import PhysProof.Physics.Quantum.SingletBorn
import PhysProof.Physics.Quantum.GroverThreeQubit
import PhysProof.Validation.QuantumInfo.QuantumAlgorithmBenchmarksTest

/-! Quantum benchmark values tied to explicit states — The recorded Grover iteration count is two. -/

namespace PhysProof

theorem grover_recorded_iterations_and_derived_success :
    (grover_3qubit_iterations.value : ℝ) = 2 ∧
    GroverThreeQubit.successProbability = 121 / 128 :=
  ⟨grover_3qubit_iterations_value, GroverThreeQubit.successProbability_eq⟩

theorem singlet_benchmark_from_born (a b : ℝ) :
    SingletBorn.expectation a b = quantumCorrelation_singlet a b :=
  SingletBorn.expectation_eq_bell_correlation a b

example : (grover_3qubit_iterations.value : ℝ) = 2 :=
  grover_recorded_iterations_and_derived_success.1
assert_pure_kernel grover_recorded_iterations_and_derived_success
assert_pure_kernel singlet_benchmark_from_born

theorem grover_three_qubit_benchmark_matches_derived :
    (grover_3qubit_iterations.value : ℝ) =
      ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ) ∧
    GroverThreeQubit.successProbability = 121 / 128 ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) :=
  ⟨grover_3qubit_iterations_matches_derived,
   GroverThreeQubit.successProbability_eq,
   groverThreeQubitTest_consistent⟩

theorem singlet_born_correlation_matches_derived (a b : ℝ) :
    SingletBorn.expectation a b = quantumCorrelation_singlet a b ∧
    SingletBorn.expectation a a = -1 := by
  refine ⟨SingletBorn.expectation_eq_bell_correlation a b, ?_⟩
  rw [SingletBorn.expectation_eq_neg_cos, sub_self, Real.cos_zero]

noncomputable def dqb_w7_singletBornCHSH : ℝ :=
  |SingletBorn.expectation 0 (Real.pi / 4) +
    SingletBorn.expectation 0 (-(Real.pi / 4)) +
    SingletBorn.expectation (Real.pi / 2) (Real.pi / 4) -
    SingletBorn.expectation (Real.pi / 2) (-(Real.pi / 4))|

theorem dqb_w7_grover_unitarity_and_amplification_matches_derived :
    (∑ i, GroverThreeQubit.initial i ^ 2) = 1 ∧
    (∑ i, GroverThreeQubit.afterTwo i ^ 2) = 1 ∧
    GroverThreeQubit.initial 0 ^ 2 = 1 / 8 ∧
    GroverThreeQubit.successProbability / (GroverThreeQubit.initial 0 ^ 2) = 121 / 16 ∧
    (grover_3qubit_iterations.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := GroverThreeQubitTest) ∧
    ¬ grover_3qubit_iterations.consistentWith (Set.Icc (0 : ℝ) 1) := by
  have hinit0 : GroverThreeQubit.initial 0 ^ 2 = 1 / 8 := by
    norm_num [GroverThreeQubit.initial, div_pow, Real.sq_sqrt]
  refine ⟨GroverThreeQubit.initial_unit, GroverThreeQubit.afterTwo_unit, hinit0, ?_, ?_,
    grover_sub_optimal_iterations_falsified⟩
  · rw [GroverThreeQubit.successProbability_eq, hinit0]
    norm_num
  · change (grover_3qubit_iterations.value : ℝ) ∈ Set.Icc (2 : ℝ) 2
    rw [grover_3qubit_iterations_value, Set.mem_Icc]
    norm_num

theorem dqb_w7_singlet_born_chsh_tsirelson_matches_derived :
    (∑ i : Fin 2 × Fin 2, SingletBorn.singlet i ^ 2) = 1 ∧
    (∀ θ : ℝ, SingletBorn.axis θ * SingletBorn.axis θ = 1) ∧
    2 * Real.sqrt 2 = Real.sqrt 8 ∧
    (grover_3qubit_iterations.value : ℝ) < dqb_w7_singletBornCHSH ∧
    (¬ ∃ (model : LocalHiddenVariableModel),
      model.correlation 0 0 = SingletBorn.expectation 0 (Real.pi / 4) ∧
      model.correlation 0 1 = SingletBorn.expectation 0 (-(Real.pi / 4)) ∧
      model.correlation 1 0 = SingletBorn.expectation (Real.pi / 2) (Real.pi / 4) ∧
      model.correlation 1 1 = SingletBorn.expectation (Real.pi / 2) (-(Real.pi / 4))) := by
  refine ⟨SingletBorn.singlet_unit, SingletBorn.axis_sq, two_sqrt_two_eq_sqrt_eight.1, ?_, ?_⟩
  · rw [grover_3qubit_iterations_value]
    unfold dqb_w7_singletBornCHSH
    simp only [SingletBorn.expectation_eq_bell_correlation]
    exact quantum_violates_chsh
  · simp only [SingletBorn.expectation_eq_bell_correlation]
    exact bells_theorem

theorem dqb_w3_grover_unmarked_suppression_and_failure_mass_matches_derived :
    GroverThreeQubit.afterTwo 1 ^ 2 = 1 / 128 ∧
    GroverThreeQubit.successProbability / (GroverThreeQubit.afterTwo 1 ^ 2) = 121 ∧
    1 - GroverThreeQubit.successProbability =
      7 * (GroverThreeQubit.afterTwo 1 ^ 2) ∧
    TestablePrediction.theoreticalBound (alpha := GroverThreeQubitTest) =
      Set.Icc ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ)
        ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ) := by
  have hunmarked : GroverThreeQubit.afterTwo 1 ^ 2 = 1 / 128 := by
    norm_num [GroverThreeQubit.afterTwo_amplitude, div_pow, mul_pow, Real.sq_sqrt]
  refine ⟨hunmarked, ?_, ?_, qalgo_grover_bound_matches_derived.1⟩
  · rw [GroverThreeQubit.successProbability_eq, hunmarked]
    norm_num
  · rw [GroverThreeQubit.successProbability_eq, hunmarked]
    norm_num

theorem dqb_w3_singlet_quadrature_and_tsirelson_square_matches_derived (a : ℝ) :
    SingletBorn.expectation a (a + Real.pi) = 1 ∧
    SingletBorn.expectation a (a + Real.pi / 2) = 0 ∧
    dqb_w7_singletBornCHSH = 2 * Real.sqrt 2 ∧
    dqb_w7_singletBornCHSH ^ 2 = 4 * (grover_3qubit_iterations.value : ℝ) := by
  have hchsh_eq : dqb_w7_singletBornCHSH = 2 * Real.sqrt 2 := by
    unfold dqb_w7_singletBornCHSH
    simp only [SingletBorn.expectation_eq_neg_cos]
    have h1 : (0 : ℝ) - Real.pi / 4 = -(Real.pi / 4) := by ring
    have h2 : (0 : ℝ) - -(Real.pi / 4) = Real.pi / 4 := by ring
    have h3 : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
    have h4 : Real.pi / 2 - -(Real.pi / 4) = Real.pi - Real.pi / 4 := by ring
    rw [h1, h2, h3, h4, Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
    have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hval : -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) +
        -(Real.sqrt 2 / 2) - -(-(Real.sqrt 2 / 2)) = -(2 * Real.sqrt 2) := by ring
    rw [hval, abs_neg, abs_of_pos (by linarith)]
  refine ⟨?_, ?_, hchsh_eq, ?_⟩
  · rw [SingletBorn.expectation_eq_neg_cos, show a - (a + Real.pi) = -Real.pi by ring,
      Real.cos_neg, Real.cos_pi]
    norm_num
  · rw [SingletBorn.expectation_eq_neg_cos, show a - (a + Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  · rw [hchsh_eq, grover_3qubit_iterations_value, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num

theorem dqb_w15_grover_one_step_and_two_step_gain_matches_derived :
    GroverThreeQubit.step GroverThreeQubit.initial 0 = 5 / (2 * Real.sqrt 8) ∧
    (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 = 25 / 32 ∧
    GroverThreeQubit.successProbability -
      (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 = 21 / 128 ∧
    GroverThreeQubit.afterTwo 0 / GroverThreeQubit.afterTwo 1 = -11 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hstep : GroverThreeQubit.step GroverThreeQubit.initial 0 = 5 / (2 * Real.sqrt 8) := by
    norm_num [GroverThreeQubit.step, GroverThreeQubit.diffusion, GroverThreeQubit.oracle,
      GroverThreeQubit.initial, Fin.sum_univ_succ]
    ring
  have h1 : (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 = 25 / 32 := by
    rw [hstep]
    norm_num [div_pow, mul_pow, Real.sq_sqrt]
  have ha0 : GroverThreeQubit.afterTwo 0 = 11 / (4 * Real.sqrt 8) := by
    rw [GroverThreeQubit.afterTwo_amplitude]
    simp
  have ha1 : GroverThreeQubit.afterTwo 1 = -1 / (4 * Real.sqrt 8) := by
    rw [GroverThreeQubit.afterTwo_amplitude]
    simp
  refine ⟨hstep, h1, ?_, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [GroverThreeQubit.successProbability_eq, h1]
    norm_num
  · rw [ha0, ha1]
    have hsqrt8 : Real.sqrt 8 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [hsqrt8]

theorem dqb_w15_singlet_hexagonal_axes_and_chsh_excess_matches_derived (a : ℝ) :
    SingletBorn.expectation a (a + Real.pi / 3) = -1 / 2 ∧
    SingletBorn.expectation a (a + 2 * Real.pi / 3) = 1 / 2 ∧
    SingletBorn.expectation a (a + Real.pi / 3) +
      SingletBorn.expectation a (a + 2 * Real.pi / 3) = 0 ∧
    dqb_w7_singletBornCHSH ^ 2 - (grover_3qubit_iterations.value : ℝ) ^ 2 = 4 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hexp1 : SingletBorn.expectation a (a + Real.pi / 3) = -1 / 2 := by
    rw [SingletBorn.expectation_eq_neg_cos,
      show a - (a + Real.pi / 3) = -(Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_div_three]
    norm_num
  have hexp2 : SingletBorn.expectation a (a + 2 * Real.pi / 3) = 1 / 2 := by
    rw [SingletBorn.expectation_eq_neg_cos,
      show a - (a + 2 * Real.pi / 3) = -(Real.pi - Real.pi / 3) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  refine ⟨hexp1, hexp2, by linarith, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  rw [(dqb_w3_singlet_quadrature_and_tsirelson_square_matches_derived a).2.2.2,
    grover_3qubit_iterations_value]
  norm_num

theorem dqb_w19_grover_one_step_unmarked_and_norm_split_matches_derived :
    GroverThreeQubit.step GroverThreeQubit.initial 1 = 1 / (2 * Real.sqrt 8) ∧
    (GroverThreeQubit.step GroverThreeQubit.initial 1) ^ 2 = 1 / 32 ∧
    (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 +
      7 * (GroverThreeQubit.step GroverThreeQubit.initial 1) ^ 2 = 1 ∧
    (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 /
      (GroverThreeQubit.step GroverThreeQubit.initial 1) ^ 2 = 25 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hstep1 : GroverThreeQubit.step GroverThreeQubit.initial 1 = 1 / (2 * Real.sqrt 8) := by
    norm_num [GroverThreeQubit.step, GroverThreeQubit.diffusion, GroverThreeQubit.oracle,
      GroverThreeQubit.initial, Fin.sum_univ_succ]
    ring
  have hsq1 : (GroverThreeQubit.step GroverThreeQubit.initial 1) ^ 2 = 1 / 32 := by
    rw [hstep1]
    norm_num [div_pow, mul_pow, Real.sq_sqrt]
  have hsq0 : (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 = 25 / 32 :=
    dqb_w15_grover_one_step_and_two_step_gain_matches_derived.2.1
  refine ⟨hstep1, hsq1, ?_, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [hsq0, hsq1]
    norm_num
  · rw [hsq0, hsq1]
    norm_num

theorem dqb_w19_singlet_quarter_pi_and_chsh_summand_decomposition_matches_derived (a : ℝ) :
    SingletBorn.expectation a (a + Real.pi / 4) = -Real.sqrt 2 / 2 ∧
    SingletBorn.expectation a (a + 3 * Real.pi / 4) = Real.sqrt 2 / 2 ∧
    SingletBorn.expectation a (a + Real.pi / 4) +
      SingletBorn.expectation a (a + 3 * Real.pi / 4) = 0 ∧
    (SingletBorn.expectation a (a + 3 * Real.pi / 4) -
      SingletBorn.expectation a (a + Real.pi / 4)) ^ 2 =
        (grover_3qubit_iterations.value : ℝ) ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hexp1 : SingletBorn.expectation a (a + Real.pi / 4) = -Real.sqrt 2 / 2 := by
    rw [SingletBorn.expectation_eq_neg_cos,
      show a - (a + Real.pi / 4) = -(Real.pi / 4) by ring,
      Real.cos_neg, Real.cos_pi_div_four]
    ring
  have hexp2 : SingletBorn.expectation a (a + 3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    rw [SingletBorn.expectation_eq_neg_cos,
      show a - (a + 3 * Real.pi / 4) = -(Real.pi - Real.pi / 4) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_four]
    ring
  refine ⟨hexp1, hexp2, by linarith, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  rw [hexp1, hexp2, grover_3qubit_iterations_value]
  calc (Real.sqrt 2 / 2 - -Real.sqrt 2 / 2) ^ 2
      = (Real.sqrt 2) ^ 2 := by ring
    _ = 2 := Real.sq_sqrt (by norm_num)
    _ = ((2 : ℚ) : ℝ) := by norm_num

theorem dqb_w23_grover_step_to_step_probability_ratios_and_chebyshev_bridge_matches_derived :
    (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 =
      qalgo_groverSuccessProb1 (GroverThreeQubit.initial 0 ^ 2) ∧
    GroverThreeQubit.successProbability =
      qalgo_groverSuccessProb2 (GroverThreeQubit.initial 0 ^ 2) ∧
    GroverThreeQubit.successProbability /
      (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 = 121 / 100 ∧
    (GroverThreeQubit.afterTwo 1 ^ 2) /
      (GroverThreeQubit.step GroverThreeQubit.initial 1) ^ 2 = 1 / 4 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hinit0 : GroverThreeQubit.initial 0 ^ 2 = 1 / 8 :=
    dqb_w7_grover_unitarity_and_amplification_matches_derived.2.2.1
  have hsq0 : (GroverThreeQubit.step GroverThreeQubit.initial 0) ^ 2 = 25 / 32 :=
    dqb_w15_grover_one_step_and_two_step_gain_matches_derived.2.1
  have hsq1 : (GroverThreeQubit.step GroverThreeQubit.initial 1) ^ 2 = 1 / 32 :=
    dqb_w19_grover_one_step_unmarked_and_norm_split_matches_derived.2.1
  have hunm2 : GroverThreeQubit.afterTwo 1 ^ 2 = 1 / 128 :=
    dqb_w3_grover_unmarked_suppression_and_failure_mass_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [hsq0, hinit0]
    unfold qalgo_groverSuccessProb1
    norm_num
  · rw [GroverThreeQubit.successProbability_eq, hinit0]
    unfold qalgo_groverSuccessProb2
    norm_num
  · rw [GroverThreeQubit.successProbability_eq, hsq0]
    norm_num
  · rw [hunm2, hsq1]
    norm_num

theorem dqb_w23_singlet_sixth_pi_and_pythagorean_quadrature_matches_derived (a θ : ℝ) :
    (SingletBorn.expectation a (a + θ)) ^ 2 +
      (SingletBorn.expectation a (a + θ + Real.pi / 2)) ^ 2 = 1 ∧
    SingletBorn.expectation a (a + Real.pi / 6) = -Real.sqrt 3 / 2 ∧
    (SingletBorn.expectation a (a + Real.pi / 6)) ^ 2 = 3 / 4 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hexp6 : SingletBorn.expectation a (a + Real.pi / 6) = -Real.sqrt 3 / 2 := by
    rw [SingletBorn.expectation_eq_neg_cos,
      show a - (a + Real.pi / 6) = -(Real.pi / 6) by ring,
      Real.cos_neg, Real.cos_pi_div_six]
    ring
  refine ⟨?_, hexp6, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [SingletBorn.expectation_eq_neg_cos, SingletBorn.expectation_eq_neg_cos,
      show a - (a + θ) = -θ by ring,
      show a - (a + θ + Real.pi / 2) = -(θ + Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_neg, Real.cos_add_pi_div_two]
    calc (-Real.cos θ) ^ 2 + (- -Real.sin θ) ^ 2
        = Real.cos θ ^ 2 + Real.sin θ ^ 2 := by ring
      _ = 1 := Real.cos_sq_add_sin_sq θ
  · rw [hexp6]
    calc (-Real.sqrt 3 / 2) ^ 2
        = (Real.sqrt 3) ^ 2 / 4 := by ring
      _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]

theorem dqb_w27_grover_marked_unmarked_probability_conservation_and_ratio_matches_derived :
    GroverThreeQubit.afterTwo 0 ^ 2 + 7 * (GroverThreeQubit.afterTwo 1 ^ 2) = 1 ∧
    GroverThreeQubit.step GroverThreeQubit.initial 0 /
      GroverThreeQubit.step GroverThreeQubit.initial 1 = 5 ∧
    (GroverThreeQubit.afterTwo 0 / GroverThreeQubit.afterTwo 1) ^ 2 = 121 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have h0_1 : GroverThreeQubit.step GroverThreeQubit.initial 0 = 5 / (2 * Real.sqrt 8) :=
    dqb_w15_grover_one_step_and_two_step_gain_matches_derived.1
  have h1_1 : GroverThreeQubit.step GroverThreeQubit.initial 1 = 1 / (2 * Real.sqrt 8) :=
    dqb_w19_grover_one_step_unmarked_and_norm_split_matches_derived.1
  have hrat2 : GroverThreeQubit.afterTwo 0 / GroverThreeQubit.afterTwo 1 = -11 :=
    dqb_w15_grover_one_step_and_two_step_gain_matches_derived.2.2.2.1
  have hsqrt : Real.sqrt 8 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_, groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · norm_num [GroverThreeQubit.afterTwo_amplitude, div_pow, mul_pow, Real.sq_sqrt]
  · rw [h0_1, h1_1]
    field_simp [hsqrt]
  · rw [hrat2]
    norm_num

theorem dqb_w27_singlet_five_sixth_pi_and_opposite_axis_sum_matches_derived (a θ : ℝ) :
    SingletBorn.expectation a (a + θ) + SingletBorn.expectation a (a + θ + Real.pi) = 0 ∧
    SingletBorn.expectation a (a + 5 * Real.pi / 6) = Real.sqrt 3 / 2 ∧
    (SingletBorn.expectation a (a + 5 * Real.pi / 6)) ^ 2 = 3 / 4 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hexp56 : SingletBorn.expectation a (a + 5 * Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [SingletBorn.expectation_eq_neg_cos,
      show a - (a + 5 * Real.pi / 6) = -(Real.pi - Real.pi / 6) by ring,
      Real.cos_neg, Real.cos_pi_sub, Real.cos_pi_div_six]
    ring
  refine ⟨?_, hexp56, ?_, groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [SingletBorn.expectation_eq_neg_cos, SingletBorn.expectation_eq_neg_cos,
      show a - (a + θ) = -θ by ring,
      show a - (a + θ + Real.pi) = -(θ + Real.pi) by ring,
      Real.cos_neg, Real.cos_neg, Real.cos_add_pi]
    ring
  · rw [hexp56]
    calc (Real.sqrt 3 / 2) ^ 2
        = (Real.sqrt 3) ^ 2 / 4 := by ring
      _ = 3 / 4 := by rw [Real.sq_sqrt (by norm_num)]

theorem dqb_w31_grover_amp_prob_gap_matches_derived :
    GroverThreeQubit.afterTwo 0 - GroverThreeQubit.afterTwo 1 = 3 / Real.sqrt 8 ∧
    (GroverThreeQubit.afterTwo 0 - GroverThreeQubit.afterTwo 1) ^ 2 = 9 / 8 ∧
    GroverThreeQubit.afterTwo 0 ^ 2 - 7 * (GroverThreeQubit.afterTwo 1 ^ 2) = 57 / 64 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have ha0 : GroverThreeQubit.afterTwo 0 = 11 / (4 * Real.sqrt 8) := by
    rw [GroverThreeQubit.afterTwo_amplitude]
    simp
  have ha1 : GroverThreeQubit.afterTwo 1 = -1 / (4 * Real.sqrt 8) := by
    rw [GroverThreeQubit.afterTwo_amplitude]
    simp
  have hdiff : GroverThreeQubit.afterTwo 0 - GroverThreeQubit.afterTwo 1 = 3 / Real.sqrt 8 := by
    rw [ha0, ha1]
    ring
  have hp0 : GroverThreeQubit.afterTwo 0 ^ 2 = 121 / 128 := by
    rw [ha0]
    norm_num [div_pow, mul_pow, Real.sq_sqrt]
  have hp1 : GroverThreeQubit.afterTwo 1 ^ 2 = 1 / 128 :=
    dqb_w3_grover_unmarked_suppression_and_failure_mass_matches_derived.1
  refine ⟨hdiff, ?_, ?_, groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [hdiff]
    calc (3 / Real.sqrt 8) ^ 2
        = 9 / (Real.sqrt 8) ^ 2 := by ring
      _ = 9 / 8 := by rw [Real.sq_sqrt (by norm_num)]
  · rw [hp0, hp1]
    norm_num

theorem dqb_w31_singlet_refl_pi_diff_matches_derived (a θ : ℝ) :
    SingletBorn.expectation a (a - θ) = SingletBorn.expectation a (a + θ) ∧
    SingletBorn.expectation a a - SingletBorn.expectation a (a + Real.pi) =
      -(grover_3qubit_iterations.value : ℝ) ∧
    (SingletBorn.expectation a a - SingletBorn.expectation a (a + Real.pi)) ^ 2 = 4 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  have hdiff : SingletBorn.expectation a a - SingletBorn.expectation a (a + Real.pi) = -2 := by
    rw [(singlet_born_correlation_matches_derived a a).2,
      (dqb_w3_singlet_quadrature_and_tsirelson_square_matches_derived a).1]
    norm_num
  refine ⟨?_, ?_, ?_, groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · rw [SingletBorn.expectation_eq_neg_cos, SingletBorn.expectation_eq_neg_cos,
      show a - (a - θ) = θ by ring,
      show a - (a + θ) = -θ by ring,
      Real.cos_neg]
  · rw [hdiff, grover_3qubit_iterations_value]
  · rw [hdiff]
    norm_num

example :
    GroverThreeQubit.successProbability / (GroverThreeQubit.initial 0 ^ 2) = 121 / 16 :=
  dqb_w7_grover_unitarity_and_amplification_matches_derived.2.2.2.1
assert_pure_kernel grover_three_qubit_benchmark_matches_derived
assert_pure_kernel singlet_born_correlation_matches_derived
assert_pure_kernel dqb_w7_singletBornCHSH
assert_pure_kernel dqb_w7_grover_unitarity_and_amplification_matches_derived
assert_pure_kernel dqb_w7_singlet_born_chsh_tsirelson_matches_derived
assert_pure_kernel dqb_w3_grover_unmarked_suppression_and_failure_mass_matches_derived
assert_pure_kernel dqb_w3_singlet_quadrature_and_tsirelson_square_matches_derived
assert_pure_kernel dqb_w15_grover_one_step_and_two_step_gain_matches_derived
assert_pure_kernel dqb_w15_singlet_hexagonal_axes_and_chsh_excess_matches_derived
assert_pure_kernel dqb_w19_grover_one_step_unmarked_and_norm_split_matches_derived
assert_pure_kernel dqb_w19_singlet_quarter_pi_and_chsh_summand_decomposition_matches_derived
assert_pure_kernel dqb_w23_grover_step_to_step_probability_ratios_and_chebyshev_bridge_matches_derived
assert_pure_kernel dqb_w23_singlet_sixth_pi_and_pythagorean_quadrature_matches_derived
assert_pure_kernel dqb_w27_grover_marked_unmarked_probability_conservation_and_ratio_matches_derived
assert_pure_kernel dqb_w27_singlet_five_sixth_pi_and_opposite_axis_sum_matches_derived
assert_pure_kernel dqb_w31_grover_amp_prob_gap_matches_derived
assert_pure_kernel dqb_w31_singlet_refl_pi_diff_matches_derived
end PhysProof
