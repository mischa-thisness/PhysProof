import PhysProof.Validation.TestablePrediction
import PhysProof.Util.AssertPureKernel

/-! Quantum-Algorithm Benchmarks — Grover, Heisenberg, Magic-State — Theory of three quantum-algorithm bounds; no measured phase-estimation scaling exponent is recorded. -/

set_option linter.style.longLine false

namespace PhysProof

def grover_3qubit_iterations : Measurement where
  experimentName := "Grover 3-qubit optimal iteration count (IonQ 2017)"
  source := "Figgatt et al., Nature Comms 8, 1918 (2017); Grover STOC 1996"
  doi := "10.1038/s41467-017-01904-7"
  year := 2017
  value := 2
  uncertainty := 0
  uncertainty_nonneg := le_refl 0
  dimension := Dimension.dimensionless

theorem grover_3qubit_iterations_value :
    (grover_3qubit_iterations.value : ℝ) = 2 := by
  simp [grover_3qubit_iterations]

theorem quantum_algorithm_benchmarks_positive :
    (0 : ℝ) < (grover_3qubit_iterations.value : ℝ) := by
  simp [grover_3qubit_iterations]

inductive GroverThreeQubitTest : Type

noncomputable instance : TestablePrediction GroverThreeQubitTest where
  theoreticalBound := Set.Icc 2 2
  measurement := grover_3qubit_iterations

theorem groverThreeQubitTest_consistent :
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  change grover_3qubit_iterations.consistentWith (Set.Icc 2 2)
  rw [Measurement.consistentWith_Icc_iff]
  refine ⟨?_, ?_⟩ <;> simp [grover_3qubit_iterations] <;> norm_num

def magicStateErrorRateThreshold : ℚ := 1415 / 10000

theorem grover_sub_optimal_iterations_falsified :
    ¬ (grover_3qubit_iterations.consistentWith (Set.Icc (0 : ℝ) 1)) := by
  intro hc
  have hd := (Measurement.consistentWith_Icc_iff _ _ _).mp hc
  have hub : ((grover_3qubit_iterations.value : ℝ) +
      grover_3qubit_iterations.uncertainty) ≤ 1 := hd.2
  simp [grover_3qubit_iterations] at hub

theorem grover_3qubit_iterations_matches_derived :
    (grover_3qubit_iterations.value : ℝ) = ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ) := by
  have hfloor : ⌊(Real.pi / 4) * Real.sqrt 8⌋ = 2 := by
    rw [Int.floor_eq_iff]
    have h8 : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 8 := Real.sqrt_nonneg 8
    constructor
    · push_cast; nlinarith [h8, hnn, Real.pi_gt_three, Real.pi_lt_d2]
    · push_cast; nlinarith [h8, hnn, Real.pi_gt_three, Real.pi_lt_d2]
  rw [grover_3qubit_iterations_value, hfloor]; norm_num

theorem qalgo_grover_bound_matches_derived :
    TestablePrediction.theoreticalBound (alpha := GroverThreeQubitTest) =
      Set.Icc ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ)
        ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ) ∧
    grover_3qubit_iterations.consistentWith
      (Set.Icc ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ)
        ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ)) := by
  have hval : ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ) = 2 := by
    rw [← grover_3qubit_iterations_matches_derived, grover_3qubit_iterations_value]
  rw [hval]
  exact ⟨rfl, groverThreeQubitTest_consistent⟩

noncomputable def qalgo_fisherScalingExponent (p : ℝ) : ℝ := p / 2

theorem qalgo_heisenberg_scaling_matches_derived :
    qalgo_fisherScalingExponent 1 = 1 / 2 ∧
    qalgo_fisherScalingExponent 2 = 1 := by
  refine ⟨?_, ?_⟩
  · norm_num [qalgo_fisherScalingExponent]
  · norm_num [qalgo_fisherScalingExponent]

noncomputable def qalgo_bk15to1OutputError (ε : ℝ) : ℝ := 35 * ε ^ 3

example : qalgo_bk15to1OutputError (6 / 100) = 189 / 25000 := by
  norm_num [qalgo_bk15to1OutputError]

noncomputable def qalgo_groverSuccessProb1 (s : ℝ) : ℝ := s * (3 - 4 * s) ^ 2

noncomputable def qalgo_groverSuccessProb2 (s : ℝ) : ℝ :=
  s * (5 - 20 * s + 16 * s ^ 2) ^ 2

theorem qalgo_w4_grover_chebyshev_success_probabilities_matches_derived :
    qalgo_groverSuccessProb1 (1 / 8) = 25 / 32 ∧
    qalgo_groverSuccessProb2 (1 / 8) = 121 / 128 ∧
    qalgo_groverSuccessProb1 (1 / 8) < qalgo_groverSuccessProb2 (1 / 8) ∧
    ((⌊(Real.pi / 4) * Real.sqrt 8⌋ : ℤ) : ℝ) = (grover_3qubit_iterations.value : ℝ) ∧
    ¬ grover_3qubit_iterations.consistentWith (Set.Icc (0 : ℝ) 1) := by
  exact ⟨by norm_num [qalgo_groverSuccessProb1], by norm_num [qalgo_groverSuccessProb2],
    by norm_num [qalgo_groverSuccessProb1, qalgo_groverSuccessProb2],
    grover_3qubit_iterations_matches_derived.symm, grover_sub_optimal_iterations_falsified⟩

theorem qalgo_w15_grover_quarter_exact_and_three_qubit_gain_matches_derived :
    qalgo_groverSuccessProb1 (1 / 4) = 1 ∧
    qalgo_groverSuccessProb2 (1 / 8) - qalgo_groverSuccessProb1 (1 / 8) = 21 / 128 ∧
    1 - qalgo_groverSuccessProb1 (1 / 8) = 4 * (1 - qalgo_groverSuccessProb2 (1 / 8)) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  exact ⟨by norm_num [qalgo_groverSuccessProb1],
    by norm_num [qalgo_groverSuccessProb1, qalgo_groverSuccessProb2],
    by norm_num [qalgo_groverSuccessProb1, qalgo_groverSuccessProb2],
    groverThreeQubitTest_consistent⟩

theorem qalgo_w19_grover_four_qubit_and_half_marked_refl_matches_derived :
    qalgo_groverSuccessProb1 (1 / 16) = 121 / 256 ∧
    qalgo_groverSuccessProb2 (1 / 16) = 3721 / 4096 ∧
    qalgo_groverSuccessProb2 (1 / 16) - qalgo_groverSuccessProb1 (1 / 16) = 1785 / 4096 ∧
    qalgo_groverSuccessProb2 (1 / 16) ∈ Set.Icc (8585 / 10000 : ℝ) 1 ∧
    qalgo_groverSuccessProb1 (1 / 2) = 1 / 2 ∧
    qalgo_groverSuccessProb2 (1 / 2) = 1 / 2 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_,
    groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · unfold qalgo_groverSuccessProb1; norm_num
  · unfold qalgo_groverSuccessProb2; norm_num
  · unfold qalgo_groverSuccessProb2 qalgo_groverSuccessProb1; norm_num
  · unfold qalgo_groverSuccessProb2; rw [Set.mem_Icc]; norm_num
  · unfold qalgo_groverSuccessProb1; norm_num
  · unfold qalgo_groverSuccessProb2; norm_num

theorem qalgo_w19_fisher_midpoint_matches_derived :
    qalgo_fisherScalingExponent (3 / 2) = 3 / 4 ∧
    (qalgo_fisherScalingExponent 1 + qalgo_fisherScalingExponent 2) / 2 =
      qalgo_fisherScalingExponent (3 / 2) := by
  refine ⟨?_, ?_⟩
  · unfold qalgo_fisherScalingExponent; norm_num
  · unfold qalgo_fisherScalingExponent; norm_num

theorem qalgo_w23_grover_chebyshev_difference_factorization_and_three_quarter_matches_derived :
    (∀ s : ℝ,
      qalgo_groverSuccessProb2 s - qalgo_groverSuccessProb1 s =
        16 * s * (1 - s) * (1 - 2 * s) * (1 - 8 * s + 8 * s ^ 2)) ∧
    qalgo_groverSuccessProb1 (3 / 4) = 0 ∧
    qalgo_groverSuccessProb2 (3 / 4) = 3 / 4 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  refine ⟨?_, ?_, ?_, groverThreeQubitTest_consistent, groverThreeQubitTest_consistent⟩
  · intro s
    unfold qalgo_groverSuccessProb2 qalgo_groverSuccessProb1
    ring
  · unfold qalgo_groverSuccessProb1; norm_num
  · unfold qalgo_groverSuccessProb2; norm_num

theorem qalgo_w23_bk_cubic_scaling_matches_derived :
    (∀ c ε : ℝ,
      qalgo_bk15to1OutputError (c * ε) = c ^ 3 * qalgo_bk15to1OutputError ε) ∧
    qalgo_bk15to1OutputError (1 / 40) = 7 / 12800 ∧
    qalgo_bk15to1OutputError (1 / 40) = (1 / 8) * qalgo_bk15to1OutputError (1 / 20) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c ε
    unfold qalgo_bk15to1OutputError
    ring
  · unfold qalgo_bk15to1OutputError; norm_num
  · unfold qalgo_bk15to1OutputError; norm_num

theorem qalgo_w27_grover_complement_factorization_and_five_qubit_matches_derived :
    (∀ s : ℝ,
      1 - qalgo_groverSuccessProb1 s = (1 - s) * (1 - 4 * s) ^ 2 ∧
      1 - qalgo_groverSuccessProb2 s = (1 - s) * (1 - 12 * s + 16 * s ^ 2) ^ 2) ∧
    qalgo_groverSuccessProb1 (1 / 32) = 529 / 2048 ∧
    qalgo_groverSuccessProb2 (1 / 32) = 78961 / 131072 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  refine ⟨?_, ?_, ?_, ?_, groverThreeQubitTest_consistent⟩
  · intro s
    unfold qalgo_groverSuccessProb1 qalgo_groverSuccessProb2
    constructor <;> ring
  · unfold qalgo_groverSuccessProb1; norm_num
  · unfold qalgo_groverSuccessProb2; norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    simp [grover_3qubit_iterations]

theorem qalgo_w27_fisher_linear_additivity_and_bk_ratio_matches_derived :
    (∀ a b p q : ℝ,
      qalgo_fisherScalingExponent (a * p + b * q) =
        a * qalgo_fisherScalingExponent p + b * qalgo_fisherScalingExponent q) ∧
    (∀ ε : ℝ, ε ≠ 0 → qalgo_bk15to1OutputError ε / ε = 35 * ε ^ 2) := by
  refine ⟨?_, ?_⟩
  · intro a b p q
    unfold qalgo_fisherScalingExponent
    ring
  · intro ε hε
    unfold qalgo_bk15to1OutputError
    field_simp [hε]

theorem qalgo_w31_grover_six_qubit_matches_derived :
    (∀ s : ℝ, s ≠ 0 → qalgo_groverSuccessProb2 s / s = (5 - 20 * s + 16 * s ^ 2) ^ 2) ∧
    qalgo_groverSuccessProb1 (1 / 64) = 2209 / 16384 ∧
    qalgo_groverSuccessProb2 (1 / 64) = 1442401 / 4194304 ∧
    grover_3qubit_iterations.consistentWith (Set.Icc (2 : ℝ) 2) ∧
    TestablePrediction.isConsistent (alpha := GroverThreeQubitTest) := by
  refine ⟨?_, ?_, ?_, ?_, groverThreeQubitTest_consistent⟩
  · intro s hs
    unfold qalgo_groverSuccessProb2
    exact mul_div_cancel_left₀ ((5 - 20 * s + 16 * s ^ 2) ^ 2) hs
  · norm_num [qalgo_groverSuccessProb1]
  · norm_num [qalgo_groverSuccessProb2]
  · rw [Measurement.consistentWith_Icc_iff]
    simp [grover_3qubit_iterations]

theorem qalgo_w31_bk_diff_matches_derived :
    ∀ a b : ℝ,
      qalgo_bk15to1OutputError a - qalgo_bk15to1OutputError b =
        35 * (a - b) * (a ^ 2 + a * b + b ^ 2) := by
  intro a b
  unfold qalgo_bk15to1OutputError
  ring

assert_pure_kernel grover_3qubit_iterations_matches_derived
assert_pure_kernel qalgo_grover_bound_matches_derived
assert_pure_kernel qalgo_heisenberg_scaling_matches_derived
assert_pure_kernel qalgo_w4_grover_chebyshev_success_probabilities_matches_derived
assert_pure_kernel qalgo_w15_grover_quarter_exact_and_three_qubit_gain_matches_derived
assert_pure_kernel qalgo_w19_grover_four_qubit_and_half_marked_refl_matches_derived
assert_pure_kernel qalgo_w19_fisher_midpoint_matches_derived
assert_pure_kernel qalgo_w23_grover_chebyshev_difference_factorization_and_three_quarter_matches_derived
assert_pure_kernel qalgo_w23_bk_cubic_scaling_matches_derived
assert_pure_kernel qalgo_w27_grover_complement_factorization_and_five_qubit_matches_derived
assert_pure_kernel qalgo_w27_fisher_linear_additivity_and_bk_ratio_matches_derived
assert_pure_kernel qalgo_w31_grover_six_qubit_matches_derived
assert_pure_kernel qalgo_w31_bk_diff_matches_derived

end PhysProof
