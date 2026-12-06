import PhysProof.Physics.Quantum.PageWoottersTwoTimeInstrument

/-! Model bounds, not new measurements — The ideal uniform-phase two-time protocol is distinct from the predecessor's single-time response POVM. -/

namespace PhysProof.Validation.PageWoottersTwoTimeBridge
noncomputable section
open PhysProof.Quantum.PageWoottersTwoTimeInstrument

theorem conditional_HV_bounds (δ : ℝ) :
    1/4 ≤ conditional δ 0 1 ∧ conditional δ 0 1 ≤ 3/4 := by
  rw [conditional_HV]
  constructor
  · nlinarith [sq_nonneg (Real.cos δ)]
  · nlinarith [sq_nonneg (Real.sin δ), Real.sin_sq_add_cos_sq δ]

theorem attained_extrema :
    conditional 0 0 1 = 3/4 ∧ conditional (Real.pi/2) 0 1 = 1/4 ∧
    averagedClock 0 0 = 1/4 ∧ averagedClock (Real.pi/2) 0 = 1/4 := by
  norm_num [conditional_HV, averagedClock_eq]

theorem positive_selection (δ : ℝ) (b : Fin 2) :
    (∑ x, Complex.normSq (selected x)) = 1/2 ∧ 0 < averagedClock δ b := by
  rw [selection_success, averagedClock_eq]
  norm_num

theorem pw_two_time_envelope_matches_derived (δ : ℝ) :
    conditional δ 0 1 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) :=
  conditional_HV_bounds δ

theorem pw_two_time_extrema_matches_derived :
    conditional 0 0 1 = 3 / 4 ∧ conditional (Real.pi / 2) 0 1 = 1 / 4 :=
  ⟨attained_extrema.1, attained_extrema.2.1⟩

theorem pw_two_w6_positive_selection_and_distribution_matches_derived (δ : ℝ) (b : Fin 2) :
    (∑ x, Complex.normSq (selected x)) = 1 / 2 ∧
      averagedClock δ b = 1 / 4 ∧
      (∑ j, conditional δ b j) = 1 :=
  ⟨(positive_selection δ b).1, averagedClock_eq δ b, (conditional_distribution δ b).2⟩

theorem pw_two_w6_averaging_order_control_matches_derived :
    twoPhaseConditional = 17 / 20 ∧
      averageConditionals = 5 / 8 ∧
      twoPhaseConditional ≠ averageConditionals := by
  refine ⟨averaging_order_control.2.2.1, averaging_order_control.2.2.2, ?_⟩
  rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]
  norm_num

theorem pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived (δ : ℝ) :
    (1 / 4 ≤ conditional δ 1 1 ∧ conditional δ 1 1 ≤ 3 / 4) ∧
    conditional 0 1 1 = 1 / 4 ∧
    conditional (Real.pi / 2) 1 1 = 3 / 4 ∧
    conditional δ 0 1 + conditional δ 1 1 = 1 := by
  refine ⟨?_, by norm_num [conditional_VV], by norm_num [conditional_VV], ?_⟩
  · rw [conditional_VV]
    constructor
    · nlinarith [sq_nonneg (Real.sin δ)]
    · nlinarith [sq_nonneg (Real.cos δ), Real.sin_sq_add_cos_sq δ]
  · rw [conditional_HV, conditional_VV]
    nlinarith [Real.sin_sq_add_cos_sq δ]

theorem pw_two_s987_protocol_distinction_and_moreva_eq11_matches_derived (φ : ℝ) :
    (PhysProof.Quantum.PageWoottersConditioning.conditionalProb
      (PhysProof.Quantum.PageWoottersConditioning.evolve
        (PhysProof.Quantum.PageWoottersConditioning.rotation φ)
        (PhysProof.Quantum.PageWoottersConditioning.rotation φ)
        PhysProof.Quantum.PageWoottersConditioning.singlet)
      (PhysProof.Quantum.PageWoottersConditioning.clockKet 0) 1 = 1 ∧
    conditional 0 0 1 = 3 / 4) ∧
    (phaseAverage (fun θ => Real.sin (θ + 0) ^ 2 * Real.cos θ ^ 2) = 1 / 8 ∧
      phaseAverage (fun θ => Real.sin (θ + 0) ^ 2 * Real.cos θ ^ 2) ≠
        (1 + 2 * Real.cos (0 : ℝ) ^ 2) / 8) ∧
    averagedJoint 0 (0, 1) = 3 / 16 ∧
    averagedJoint 0 (1, 1) = 1 / 16 :=
  ⟨initial_measurement_changes_protocol φ,
   moreva_v1_eq11_disagrees_at_zero,
   by norm_num [averagedJoint_HV],
   by norm_num [averagedJoint_VV]⟩

def pw_two_w14_fringeVisibility (pMax pMin : ℝ) : ℝ := (pMax - pMin) / (pMax + pMin)

theorem pw_two_w14_joint_bayes_factorization_and_envelope_matches_derived (δ : ℝ) :
    averagedJoint δ (0, 1) = averagedClock δ 0 * conditional δ 0 1 ∧
    averagedJoint δ (1, 1) = averagedClock δ 1 * conditional δ 1 1 ∧
    averagedJoint δ (0, 1) + averagedJoint δ (1, 1) = 1 / 4 ∧
    averagedJoint δ (0, 1) ∈ Set.Icc (1 / 16 : ℝ) (3 / 16) ∧
    averagedJoint δ (1, 1) ∈ Set.Icc (1 / 16 : ℝ) (3 / 16) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [averagedJoint_HV, averagedClock_eq, conditional_HV]; ring
  · rw [averagedJoint_VV, averagedClock_eq, conditional_VV]; ring
  · rw [averagedJoint_HV, averagedJoint_VV]
    nlinarith [Real.sin_sq_add_cos_sq δ]
  · rw [Set.mem_Icc, averagedJoint_HV]
    constructor
    · nlinarith [sq_nonneg (Real.cos δ)]
    · nlinarith [sq_nonneg (Real.sin δ), Real.sin_sq_add_cos_sq δ]
  · rw [Set.mem_Icc, averagedJoint_VV]
    constructor
    · nlinarith [sq_nonneg (Real.sin δ)]
    · nlinarith [sq_nonneg (Real.cos δ), Real.sin_sq_add_cos_sq δ]

theorem pw_two_w14_fringe_visibility_and_jensen_gap_matches_derived (δ : ℝ) :
    pw_two_w14_fringeVisibility (conditional 0 0 1) (conditional (Real.pi / 2) 0 1) = 1 / 2 ∧
    conditional δ 0 1 - conditional δ 1 1 = (Real.cos δ ^ 2 - Real.sin δ ^ 2) / 2 ∧
    conditional δ 0 1 - conditional δ 1 1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) ∧
    twoPhaseConditional - averageConditionals = 9 / 40 ∧
    twoPhaseConditional - averageConditionals ∈ Set.Icc (22 / 100 : ℝ) (23 / 100) := by
  have h01 := conditional_HV_bounds δ
  have h11 := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).1
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pw_two_w14_fringeVisibility
    rw [attained_extrema.1, attained_extrema.2.1]
    norm_num
  · rw [conditional_HV, conditional_VV]; ring
  · rw [Set.mem_Icc]
    constructor <;> linarith [h01.1, h01.2, h11.1, h11.2]
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    norm_num
  · rw [Set.mem_Icc, averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    constructor <;> norm_num

theorem pw_two_w19_complementary_outcomes_and_cross_branch_duality_matches_derived (δ : ℝ) :
    conditional δ 0 0 + conditional δ 0 1 = 1 ∧
    conditional δ 1 0 + conditional δ 1 1 = 1 ∧
    conditional δ 0 0 = conditional δ 1 1 ∧
    conditional δ 1 0 = conditional δ 0 1 ∧
    conditional δ 0 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) ∧
    conditional δ 1 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  have hsum0 : conditional δ 0 0 + conditional δ 0 1 = 1 := by
    simpa [Fin.sum_univ_two] using (conditional_distribution δ 0).2
  have hsum1 : conditional δ 1 0 + conditional δ 1 1 = 1 := by
    simpa [Fin.sum_univ_two] using (conditional_distribution δ 1).2
  have hcomp := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).2.2.2
  have h01 := conditional_HV_bounds δ
  have h11 := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).1
  refine ⟨hsum0, hsum1, by linarith, by linarith, ?_, ?_⟩
  · rw [Set.mem_Icc]; constructor <;> linarith [h11.1, h11.2]
  · rw [Set.mem_Icc]; constructor <;> linarith [h01.1, h01.2]

theorem pw_two_w19_subpopulation_bayes_weights_and_collision_purity_matches_derived (δ : ℝ) :
    clockMassAt 0 0 0 + clockMassAt (Real.pi / 3) 0 0 = 5 / 8 ∧
    clockMassAt 0 0 0 / (clockMassAt 0 0 0 + clockMassAt (Real.pi / 3) 0 0) = 4 / 5 ∧
    clockMassAt (Real.pi / 3) 0 0 / (clockMassAt 0 0 0 + clockMassAt (Real.pi / 3) 0 0) = 1 / 5 ∧
    twoPhaseConditional / averageConditionals = 34 / 25 ∧
    twoPhaseConditional / averageConditionals ∈ Set.Icc (135 / 100 : ℝ) (137 / 100) ∧
    conditional δ 0 1 ^ 2 + conditional δ 1 1 ^ 2 =
      1 / 2 + 2 * (conditional δ 0 1 - 1 / 2) ^ 2 ∧
    conditional δ 0 1 ^ 2 + conditional δ 1 1 ^ 2 ∈ Set.Icc (1 / 2 : ℝ) (5 / 8) := by
  have hcomp := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).2.2.2
  have h01 := conditional_HV_bounds δ
  have hid :
      conditional δ 0 1 ^ 2 + conditional δ 1 1 ^ 2 =
        1 / 2 + 2 * (conditional δ 0 1 - 1 / 2) ^ 2 := by
    have h11 : conditional δ 1 1 = 1 - conditional δ 0 1 := by linarith [hcomp]
    rw [h11]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, hid, ?_⟩
  · rw [averaging_order_control.1, averaging_order_control.2.1]; norm_num
  · rw [averaging_order_control.1, averaging_order_control.2.1]; norm_num
  · rw [averaging_order_control.1, averaging_order_control.2.1]; norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]; norm_num
  · rw [Set.mem_Icc, averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    constructor <;> norm_num
  · rw [Set.mem_Icc, hid]
    constructor
    · nlinarith [sq_nonneg (conditional δ 0 1 - 1 / 2)]
    · have hprod : 0 ≤ (conditional δ 0 1 - 1 / 4) * (3 / 4 - conditional δ 0 1) :=
        mul_nonneg (by linarith [h01.1]) (by linarith [h01.2])
      nlinarith [hprod]

def pw_two_w23_bernoulliVariance (p : ℝ) : ℝ := p * (1 - p)

theorem pw_two_w23_bernoulli_variance_and_four_outcome_partition_matches_derived (δ : ℝ) :
    pw_two_w23_bernoulliVariance (conditional δ 0 1) =
      conditional δ 0 1 * conditional δ 1 1 ∧
    pw_two_w23_bernoulliVariance (conditional δ 0 1) =
      1 / 4 - (conditional δ 0 1 - 1 / 2) ^ 2 ∧
    pw_two_w23_bernoulliVariance (conditional δ 0 1) ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) ∧
    averagedJoint δ (0, 0) = averagedJoint δ (1, 1) ∧
    averagedJoint δ (1, 0) = averagedJoint δ (0, 1) ∧
    averagedJoint δ (0, 0) + averagedJoint δ (0, 1) +
      averagedJoint δ (1, 0) + averagedJoint δ (1, 1) = 1 / 2 := by
  have hcomp := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).2.2.2
  have h01 := conditional_HV_bounds δ
  have hvar_eq :
      pw_two_w23_bernoulliVariance (conditional δ 0 1) =
        1 / 4 - (conditional δ 0 1 - 1 / 2) ^ 2 := by
    unfold pw_two_w23_bernoulliVariance; ring
  have hclock0 : averagedJoint δ (0, 0) + averagedJoint δ (0, 1) = 1 / 4 := by
    simpa [averagedClock, Fin.sum_univ_two] using averagedClock_eq δ 0
  have hclock1 : averagedJoint δ (1, 0) + averagedJoint δ (1, 1) = 1 / 4 := by
    simpa [averagedClock, Fin.sum_univ_two] using averagedClock_eq δ 1
  have hjoint1 : averagedJoint δ (0, 1) + averagedJoint δ (1, 1) = 1 / 4 :=
    (pw_two_w14_joint_bayes_factorization_and_envelope_matches_derived δ).2.2.1
  refine ⟨?_, hvar_eq, ?_, by linarith, by linarith, by linarith⟩
  · unfold pw_two_w23_bernoulliVariance
    have h11 : conditional δ 1 1 = 1 - conditional δ 0 1 := by linarith [hcomp]
    rw [h11]
  · rw [Set.mem_Icc]
    constructor
    · unfold pw_two_w23_bernoulliVariance
      have hprod : 0 ≤ (conditional δ 0 1 - 1 / 4) * (3 / 4 - conditional δ 0 1) :=
        mul_nonneg (by linarith [h01.1]) (by linarith [h01.2])
      nlinarith [hprod]
    · rw [hvar_eq]
      nlinarith [sq_nonneg (conditional δ 0 1 - 1 / 2)]

theorem pw_two_w23_pi_div_three_readout_and_conditioning_means_matches_derived :
    conditional (Real.pi / 3) 0 1 = 3 / 8 ∧
    conditional (Real.pi / 3) 1 1 = 5 / 8 ∧
    averagedJoint (Real.pi / 3) (0, 1) = 3 / 32 ∧
    averagedJoint (Real.pi / 3) (1, 1) = 5 / 32 ∧
    2 * twoPhaseConditional * averageConditionals /
      (twoPhaseConditional + averageConditionals) = 85 / 118 ∧
    2 * twoPhaseConditional * averageConditionals /
      (twoPhaseConditional + averageConditionals) ∈ Set.Icc (72 / 100 : ℝ) (73 / 100) ∧
    (twoPhaseConditional + averageConditionals) / 2 = 59 / 80 ∧
    (twoPhaseConditional + averageConditionals) / 2 ∈ Set.Icc (73 / 100 : ℝ) (74 / 100) := by
  have hs : Real.sin (Real.pi / 3) ^ 2 = 3 / 4 := by
    have h := Real.sin_sq_add_cos_sq (Real.pi / 3)
    rw [Real.cos_pi_div_three] at h
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [conditional_HV, Real.cos_pi_div_three]; norm_num
  · rw [conditional_VV, hs]; norm_num
  · rw [averagedJoint_HV, Real.cos_pi_div_three]; norm_num
  · rw [averagedJoint_VV, hs]; norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]; norm_num
  · rw [Set.mem_Icc, averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]; norm_num
  · rw [Set.mem_Icc, averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    constructor <;> norm_num

def pw_two_w27_collisionPurity (p_plus p_minus : ℝ) : ℝ :=
  p_plus ^ 2 + p_minus ^ 2

def pw_two_w27_weightedBranchAverage (w0 p0 p1 : ℝ) : ℝ :=
  w0 * p0 + (1 - w0) * p1

theorem pw_two_w27_collision_purity_and_variance_duality_matches_derived :
    (∀ δ : ℝ,
      pw_two_w27_collisionPurity (conditional δ 0 1) (conditional δ 1 1) +
        2 * pw_two_w23_bernoulliVariance (conditional δ 0 1) = 1) ∧
    (∀ δ : ℝ,
      2 * pw_two_w27_collisionPurity (conditional δ 0 1) (conditional δ 1 1) =
        1 + (conditional δ 0 1 - conditional δ 1 1) ^ 2) ∧
    pw_two_w27_collisionPurity twoPhaseConditional (1 - twoPhaseConditional) = 149 / 200 ∧
    pw_two_w27_collisionPurity twoPhaseConditional (1 - twoPhaseConditional) ∈
      Set.Icc (74 / 100 : ℝ) (75 / 100) ∧
    pw_two_w27_collisionPurity averageConditionals (1 - averageConditionals) = 17 / 32 ∧
    pw_two_w27_collisionPurity averageConditionals (1 - averageConditionals) ∈
      Set.Icc (53 / 100 : ℝ) (54 / 100) ∧
    pw_two_w27_collisionPurity twoPhaseConditional (1 - twoPhaseConditional) -
      pw_two_w27_collisionPurity averageConditionals (1 - averageConditionals) ∈
      Set.Icc (21 / 100 : ℝ) (22 / 100) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ
    have hcomp := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).2.2.2
    have h11 : conditional δ 1 1 = 1 - conditional δ 0 1 := by linarith [hcomp]
    rw [h11]
    unfold pw_two_w27_collisionPurity pw_two_w23_bernoulliVariance
    ring
  · intro δ
    have hcomp := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).2.2.2
    have h11 : conditional δ 1 1 = 1 - conditional δ 0 1 := by linarith [hcomp]
    rw [h11]
    unfold pw_two_w27_collisionPurity
    ring
  · rw [averaging_order_control.2.2.1]
    unfold pw_two_w27_collisionPurity
    norm_num
  · rw [averaging_order_control.2.2.1, Set.mem_Icc]
    unfold pw_two_w27_collisionPurity
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.2]
    unfold pw_two_w27_collisionPurity
    norm_num
  · rw [averaging_order_control.2.2.2, Set.mem_Icc]
    unfold pw_two_w27_collisionPurity
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2, Set.mem_Icc]
    unfold pw_two_w27_collisionPurity
    constructor <;> norm_num

theorem pw_two_w27_bayesian_weight_covariance_and_conditioning_ratio_matches_derived :
    (∀ w0 p0 p1 : ℝ,
      pw_two_w27_weightedBranchAverage w0 p0 p1 -
        pw_two_w27_weightedBranchAverage (1 / 2) p0 p1 =
        (w0 - 1 / 2) * (p0 - p1)) ∧
    pw_two_w27_weightedBranchAverage (4 / 5) 1 (1 / 4) = twoPhaseConditional ∧
    pw_two_w27_weightedBranchAverage (1 / 2) 1 (1 / 4) = averageConditionals ∧
    (4 / 5 - 1 / 2 : ℝ) * (1 - 1 / 4) = twoPhaseConditional - averageConditionals ∧
    twoPhaseConditional - averageConditionals ∈ Set.Icc (22 / 100 : ℝ) (23 / 100) ∧
    twoPhaseConditional / averageConditionals = 34 / 25 ∧
    twoPhaseConditional / averageConditionals ∈ Set.Icc (135 / 100 : ℝ) (137 / 100) := by
  refine ⟨fun w0 p0 p1 => by unfold pw_two_w27_weightedBranchAverage; ring,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [averaging_order_control.2.2.1]
    unfold pw_two_w27_weightedBranchAverage
    norm_num
  · rw [averaging_order_control.2.2.2]
    unfold pw_two_w27_weightedBranchAverage
    norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2, Set.mem_Icc]
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2, Set.mem_Icc]
    constructor <;> norm_num

theorem pw_two_w31_gini_impurity_matches_derived :
    (∀ p : ℝ,
      1 - pw_two_w27_collisionPurity p (1 - p) = 2 * pw_two_w23_bernoulliVariance p ∧
      4 * pw_two_w23_bernoulliVariance p + (2 * p - 1) ^ 2 = 1) ∧
    (∀ δ : ℝ,
      pw_two_w23_bernoulliVariance (conditional δ 0 1) =
        pw_two_w23_bernoulliVariance (conditional δ 1 1)) ∧
    pw_two_w23_bernoulliVariance twoPhaseConditional = 51 / 400 ∧
    pw_two_w23_bernoulliVariance twoPhaseConditional ∈
      Set.Icc (127 / 1000 : ℝ) (128 / 1000) ∧
    pw_two_w23_bernoulliVariance averageConditionals = 15 / 64 ∧
    pw_two_w23_bernoulliVariance averageConditionals ∈
      Set.Icc (234 / 1000 : ℝ) (235 / 1000) ∧
    pw_two_w23_bernoulliVariance averageConditionals -
      pw_two_w23_bernoulliVariance twoPhaseConditional = 171 / 1600 ∧
    pw_two_w23_bernoulliVariance averageConditionals -
      pw_two_w23_bernoulliVariance twoPhaseConditional ∈
      Set.Icc (106 / 1000 : ℝ) (107 / 1000) := by
  refine ⟨fun p => ⟨by unfold pw_two_w27_collisionPurity pw_two_w23_bernoulliVariance; ring,
                    by unfold pw_two_w23_bernoulliVariance; ring⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro δ
    have hcomp := (pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived δ).2.2.2
    have h11 : conditional δ 1 1 = 1 - conditional δ 0 1 := by linarith [hcomp]
    rw [h11]
    unfold pw_two_w23_bernoulliVariance
    ring
  · rw [averaging_order_control.2.2.1]
    unfold pw_two_w23_bernoulliVariance
    norm_num
  · rw [averaging_order_control.2.2.1, Set.mem_Icc]
    unfold pw_two_w23_bernoulliVariance
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.2]
    unfold pw_two_w23_bernoulliVariance
    norm_num
  · rw [averaging_order_control.2.2.2, Set.mem_Icc]
    unfold pw_two_w23_bernoulliVariance
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    unfold pw_two_w23_bernoulliVariance
    norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2, Set.mem_Icc]
    unfold pw_two_w23_bernoulliVariance
    constructor <;> norm_num

theorem pw_two_w31_bayes_convex_gap_matches_derived :
    (∀ w1 w2 p0 p1 : ℝ,
      pw_two_w27_weightedBranchAverage w1 p0 p1 -
        pw_two_w27_weightedBranchAverage w2 p0 p1 = (w1 - w2) * (p0 - p1)) ∧
    (∀ w0 p0 p1 : ℝ,
      1 - pw_two_w27_weightedBranchAverage w0 p0 p1 =
        pw_two_w27_weightedBranchAverage w0 (1 - p0) (1 - p1)) ∧
    pw_two_w27_weightedBranchAverage (4 / 5) 0 (3 / 4) = 1 - twoPhaseConditional ∧
    pw_two_w27_weightedBranchAverage (1 / 2) 0 (3 / 4) = 1 - averageConditionals ∧
    pw_two_w14_fringeVisibility twoPhaseConditional averageConditionals = 9 / 59 ∧
    pw_two_w14_fringeVisibility twoPhaseConditional averageConditionals ∈
      Set.Icc (152 / 1000 : ℝ) (153 / 1000) ∧
    pw_two_w14_fringeVisibility twoPhaseConditional (1 - twoPhaseConditional) = 7 / 10 ∧
    pw_two_w14_fringeVisibility averageConditionals (1 - averageConditionals) = 1 / 4 := by
  refine ⟨fun w1 w2 p0 p1 => by unfold pw_two_w27_weightedBranchAverage; ring,
          fun w0 p0 p1 => by unfold pw_two_w27_weightedBranchAverage; ring,
          ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [averaging_order_control.2.2.1]
    unfold pw_two_w27_weightedBranchAverage
    norm_num
  · rw [averaging_order_control.2.2.2]
    unfold pw_two_w27_weightedBranchAverage
    norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2]
    unfold pw_two_w14_fringeVisibility
    norm_num
  · rw [averaging_order_control.2.2.1, averaging_order_control.2.2.2, Set.mem_Icc]
    unfold pw_two_w14_fringeVisibility
    constructor <;> norm_num
  · rw [averaging_order_control.2.2.1]
    unfold pw_two_w14_fringeVisibility
    norm_num
  · rw [averaging_order_control.2.2.2]
    unfold pw_two_w14_fringeVisibility
    norm_num

assert_pure_kernel conditional_HV_bounds
assert_pure_kernel attained_extrema
assert_pure_kernel positive_selection
assert_pure_kernel pw_two_time_envelope_matches_derived
assert_pure_kernel pw_two_time_extrema_matches_derived
assert_pure_kernel pw_two_w6_positive_selection_and_distribution_matches_derived
assert_pure_kernel pw_two_w6_averaging_order_control_matches_derived
assert_pure_kernel pw_two_s987_vv_branch_envelope_and_complementarity_matches_derived
assert_pure_kernel pw_two_s987_protocol_distinction_and_moreva_eq11_matches_derived
assert_pure_kernel pw_two_w14_joint_bayes_factorization_and_envelope_matches_derived
assert_pure_kernel pw_two_w14_fringe_visibility_and_jensen_gap_matches_derived
assert_pure_kernel pw_two_w19_complementary_outcomes_and_cross_branch_duality_matches_derived
assert_pure_kernel pw_two_w19_subpopulation_bayes_weights_and_collision_purity_matches_derived
assert_pure_kernel pw_two_w23_bernoulli_variance_and_four_outcome_partition_matches_derived
assert_pure_kernel pw_two_w23_pi_div_three_readout_and_conditioning_means_matches_derived
assert_pure_kernel pw_two_w27_collision_purity_and_variance_duality_matches_derived
assert_pure_kernel pw_two_w27_bayesian_weight_covariance_and_conditioning_ratio_matches_derived
assert_pure_kernel pw_two_w31_gini_impurity_matches_derived
assert_pure_kernel pw_two_w31_bayes_convex_gap_matches_derived

end
end PhysProof.Validation.PageWoottersTwoTimeBridge
