import PhysProof.Physics.Quantum.AttemptedMeasurementTrials
import PhysProof.Validation.QuantumInfo.QDReadoutBridge

/-! Attempted-copy budgets and retained witness outcomes — This derived model preserves the original 729-setting tomography, reconstruction and error records. -/

set_option maxRecDepth 2000

open scoped BigOperators
noncomputable section
namespace PhysProof.Validation.QDAttemptedTrialsBridge
open AttemptedMeasurementTrials BinaryReadoutChannel RepeatedMeasurementWitness
open FiniteEnsembleWitness QDBranchingBBridge QDBiseparableBridge QDDensityWitnessBridge
open QDReadoutBridge QDRepeatedWitnessBridge BranchingStateCuts

def acceptFive (D : ProbDistribution (Option Bool)) : ℝ :=
  eventMass (attempts D 5) (fun s => 3 ≤ retainedCount s ∧ noRetainedFalse s)

theorem acceptFive_counts (D : ProbDistribution (Option Bool)) :
    acceptFive D = cleanMass D 5 3 + cleanMass D 5 4 + cleanMass D 5 5 := by
  classical
  unfold acceptFive cleanMass eventMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hb := retainedCount_le s
  by_cases h : noRetainedFalse s
  · by_cases h3 : retainedCount s = 3
    · simp [h,h3]
    · by_cases h4 : retainedCount s = 4
      · simp [h,h4]
      · by_cases h5 : retainedCount s = 5
        · simp [h,h5]
        · have hn : ¬ 3 ≤ retainedCount s := by omega
          simp [h,h3,h4,h5,hn]
  · simp [h]

theorem acceptFive_formula (D : ProbDistribution (Option Bool)) :
    acceptFive D = 10*(D (some true) : ℝ)^3*(D none : ℝ)^2 +
      5*(D (some true) : ℝ)^4*(D none : ℝ) + (D (some true) : ℝ)^5 := by
  rw [acceptFive_counts]
  norm_num [cleanMass_eq, countWeight_binomial, Nat.choose]

attribute [local irreducible]
  allSuccess eventMass trials copiedLaw retention acceptFive cleanMass countMass

theorem conditional_count_law (ρ : MState (Fin 6 → Bool)) (r : Retention)
    (hD : 0 < retention (targetPOVM targetB targetB_norm) ρ r)
    (hD1 : retention (targetPOVM targetB targetB_norm) ρ r < 1)
    (n k : ℕ) (hk : k ≤ n) :
    cleanMass ((lossy (targetPOVM targetB targetB_norm) r).measure ρ) n k /
      countMass ((lossy (targetPOVM targetB targetB_norm) r).measure ρ) n k =
        (retained (targetPOVM targetB targetB_norm) ρ r hD true : ℝ)^k := by
  rw [retained_factorization _ _ _ hD]
  exact mul_div_cancel_left₀ _ (ne_of_gt (count_positive _ _ _ hD hD1 n k hk))

def fairHalf : Retention where
  yes := 1/2
  no := 1/2
  yes_nonneg := by norm_num
  yes_le_one := by norm_num
  no_nonneg := by norm_num
  no_le_one := by norm_num

def halfEnsemble : CutEnsemble 6 1 where
  cut _ := mixedCuts 1
  weight _ := 1
  left _ := mixedLeft 1
  right _ := mixedRight 1
  nonneg _ := by norm_num
  normalized := by simp
  left_unit _ := (mixed_factors_normalized 1).1
  right_unit _ := (mixed_factors_normalized 1).2

def halfDensity := halfEnsemble.toDensity

theorem half_represented : RepresentedBiseparable halfDensity :=
  ⟨1, halfEnsemble, rfl⟩

theorem half_acceptance : acceptance targetB targetB_norm halfDensity = 1/2 := by
  rw [halfDensity, CutEnsemble.acceptance]
  simp only [GHZFidelityWitness.ensembleFidelity, Fin.sum_univ_one,
    halfEnsemble, one_mul]
  change GHZFidelityWitness.pureFidelity targetB (mixedState 1) = 1/2
  rw [mixedState_one, zero_product_fidelity]

attribute [local irreducible] halfEnsemble halfDensity

theorem fair_half_control :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) =
      51/1024 ∧ (51/1024 : ℝ) < 1/20 := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1/2 := half_acceptance
  rw [acceptFive_formula, loss_yes, loss_discard, hp]
  norm_num [fairHalf]

theorem unfair_half_control :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) =
      3206871/8000000 ∧ (2/5 : ℝ) < 3206871/8000000 := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1/2 := half_acceptance
  rw [acceptFive_formula, loss_yes, loss_discard, hp]
  norm_num [biasedRetention]

theorem ideal_fair_power :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (density targetB targetB_norm)) = 1/2 := by
  rw [acceptFive_formula, loss_yes, loss_discard]
  have hp : yesProbability (targetPOVM targetB targetB_norm)
      (density targetB targetB_norm) = 1 := by
    change acceptance targetB targetB_norm (density targetB targetB_norm) = 1
    rw [acceptance_pure, ideal_target_above_cut_ceiling.1]
  rw [hp]
  norm_num [fairHalf]

theorem actual_boundary_fair_control :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      boundaryDensity) =
      (10*cutCeiling^3+5*cutCeiling^4+cutCeiling^5)/32 ∧
      (1/4 : ℝ) <
        acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
          boundaryDensity) := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) boundaryDensity = cutCeiling :=
    boundary_acceptance
  have he : acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      boundaryDensity) = (10*cutCeiling^3+5*cutCeiling^4+cutCeiling^5)/32 := by
    rw [acceptFive_formula, loss_yes, loss_discard, hp]
    simp only [fairHalf]
    ring
  refine ⟨he, ?_⟩
  rw [he]
  have h3 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/10)
    ceiling_gt_nine_tenths.le 3
  have h4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/10)
    ceiling_gt_nine_tenths.le 4
  have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 9/10)
    ceiling_gt_nine_tenths.le 5
  norm_num at h3 h4 h5
  linarith

theorem half_all_raw_outcomes_positive (o : Option Bool) :
    0 < ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity o : ℝ) := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1/2 := half_acceptance
  cases o with
  | none => rw [loss_discard, hp]; norm_num [biasedRetention]
  | some b => cases b
              · rw [loss_no, hp]; norm_num [biasedRetention]
              · rw [loss_yes, hp]; norm_num [biasedRetention]

theorem zero_retention_rejects (ρ : MState (Fin 6 → Bool)) (r : Retention)
    (hy : r.yes = 0) (hn : r.no = 0) :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) r).measure ρ) = 0 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) r).measure ρ) 5 0 = 1 := by
  rw [acceptFive_formula, loss_yes, hy, no_detection, zero_retention _ _ _ hy hn]
  norm_num

theorem qd_fair_loss_ordering_matches_derived :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) < 1 / 20 ∧
    (1 / 4 : ℝ) <
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure boundaryDensity) ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (density targetB targetB_norm)) = 1 / 2 := by
  refine ⟨?_, actual_boundary_fair_control.2, ideal_fair_power⟩
  rw [fair_half_control.1]
  exact fair_half_control.2

theorem qd_selective_loss_bias_matches_derived :
    RepresentedBiseparable halfDensity ∧
    (2 / 5 : ℝ) <
      acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) <
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) := by
  refine ⟨half_represented, ?_, ?_⟩
  · rw [unfair_half_control.1]
    exact unfair_half_control.2
  · rw [fair_half_control.1, unfair_half_control.1]
    norm_num

theorem qd_att_w7_fairHalf_retention_eq (ρ : MState (Fin 6 → Bool)) :
    retention (targetPOVM targetB targetB_norm) ρ fairHalf = 1 / 2 := by
  rw [retention_eq]
  norm_num [fairHalf]
  ring

theorem qd_att_w7_fairHalf_retention_pos (ρ : MState (Fin 6 → Bool)) :
    0 < retention (targetPOVM targetB targetB_norm) ρ fairHalf := by
  rw [qd_att_w7_fairHalf_retention_eq]
  norm_num

theorem qd_att_w7_fairHalf_retention_lt_one (ρ : MState (Fin 6 → Bool)) :
    retention (targetPOVM targetB targetB_norm) ρ fairHalf < 1 := by
  rw [qd_att_w7_fairHalf_retention_eq]
  norm_num

theorem qd_att_w7_fair_vs_biased_retention_factorization_matches_derived :
    retention (targetPOVM targetB targetB_norm) halfDensity fairHalf = 1 / 2 ∧
    (retained (targetPOVM targetB targetB_norm) halfDensity fairHalf
      (qd_att_w7_fairHalf_retention_pos halfDensity) true : ℝ) = 1 / 2 ∧
    (∀ n k : ℕ, k ≤ n →
      cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) n k /
        countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) n k =
          (1 / 2 : ℝ) ^ k) ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) =
      51 / 1024 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) =
      3206871 / 8000000 ∧
    acceptance targetB targetB_norm halfDensity ∈
      TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB := by
  have hret_yes :
      (retained (targetPOVM targetB targetB_norm) halfDensity fairHalf
        (qd_att_w7_fairHalf_retention_pos halfDensity) true : ℝ) = 1 / 2 := by
    rw [equal_retention _ _ _ (qd_att_w7_fairHalf_retention_pos halfDensity)
      (by rfl : fairHalf.yes = fairHalf.no)]
    exact half_acceptance
  refine ⟨qd_att_w7_fairHalf_retention_eq halfDensity, hret_yes, ?_,
    fair_half_control.1, unfair_half_control.1, ?_⟩
  · intro n k hk
    rw [conditional_count_law halfDensity fairHalf
      (qd_att_w7_fairHalf_retention_pos halfDensity)
      (qd_att_w7_fairHalf_retention_lt_one halfDensity) n k hk, hret_yes]
  · rw [half_acceptance]
    change (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    norm_num

theorem qd_att_w7_interval_fair_retention_and_boundary_matches_derived (f : ℝ)
    (hf : f ∈ qdPhotonicBranchingFidelityB.interval) :
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (intervalEnsemble f hf).toDensity) =
      (10 * f ^ 3 + 5 * f ^ 4 + f ^ 5) / 32 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) <
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
          (intervalEnsemble f hf).toDensity) ∧
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (intervalEnsemble f hf).toDensity) <
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure boundaryDensity) ∧
    f ∈ TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB := by
  have hp :
      yesProbability (targetPOVM targetB targetB_norm) (intervalEnsemble f hf).toDensity = f :=
    (interval_density_control f hf).2.1
  have hform :
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
          (intervalEnsemble f hf).toDensity) =
        (10 * f ^ 3 + 5 * f ^ 4 + f ^ 5) / 32 := by
    rw [acceptFive_formula, loss_yes, loss_discard, hp]
    simp only [fairHalf]
    ring
  have hlo := hf.1
  norm_num [Measurement.interval, qdPhotonicBranchingFidelityB] at hlo
  have hhalf_lt : (1 / 2 : ℝ) < f := by linarith
  have hf_lt_c : f < cutCeiling := recorded_interval_below_product f hf
  have hf_nn : (0 : ℝ) ≤ f := by linarith
  refine ⟨hform, ?_, ?_, qdPhotonicObjectivityTestB_consistent hf⟩
  · rw [fair_half_control.1, hform]
    have h3 : (1 / 2 : ℝ) ^ 3 < f ^ 3 := pow_lt_pow_left₀ hhalf_lt (by norm_num) (by decide)
    have h4 : (1 / 2 : ℝ) ^ 4 < f ^ 4 := pow_lt_pow_left₀ hhalf_lt (by norm_num) (by decide)
    have h5 : (1 / 2 : ℝ) ^ 5 < f ^ 5 := pow_lt_pow_left₀ hhalf_lt (by norm_num) (by decide)
    norm_num at h3 h4 h5
    linarith
  · rw [hform, actual_boundary_fair_control.1]
    have h3 : f ^ 3 < cutCeiling ^ 3 := pow_lt_pow_left₀ hf_lt_c hf_nn (by decide)
    have h4 : f ^ 4 < cutCeiling ^ 4 := pow_lt_pow_left₀ hf_lt_c hf_nn (by decide)
    have h5 : f ^ 5 < cutCeiling ^ 5 := pow_lt_pow_left₀ hf_lt_c hf_nn (by decide)
    linarith

theorem qd_att_w4_fair_count_distribution_and_ideal_clean_matches_derived
    (ρ : MState (Fin 6 → Bool)) :
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 0 = 1 / 32 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 3 = 5 / 16 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 4 = 5 / 32 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 5 = 1 / 32 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 3 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 4 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 5 =
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (density targetB targetB_norm)) ∧
    (∀ f ∈ qdPhotonicBranchingFidelityB.interval,
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (density targetB targetB_norm)) < f) := by
  have hc0 : countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 0 = 1 / 32 := by
    rw [lossy_count, qd_att_w7_fairHalf_retention_eq ρ]
    norm_num [Nat.choose]
  have hc3 : countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 3 = 5 / 16 := by
    rw [lossy_count, qd_att_w7_fairHalf_retention_eq ρ]
    norm_num [Nat.choose]
  have hc4 : countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 4 = 5 / 32 := by
    rw [lossy_count, qd_att_w7_fairHalf_retention_eq ρ]
    norm_num [Nat.choose]
  have hc5 : countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 5 = 1 / 32 := by
    rw [lossy_count, qd_att_w7_fairHalf_retention_eq ρ]
    norm_num [Nat.choose]
  refine ⟨hc0, hc3, hc4, hc5, ?_, ?_⟩
  · rw [hc3, hc4, hc5, ideal_fair_power]
    norm_num
  · intro f hf
    rw [ideal_fair_power]
    have hlo := hf.1
    norm_num [Measurement.interval, qdPhotonicBranchingFidelityB] at hlo
    linarith

theorem qd_att_w4_heterogeneous_fair_attempt_and_zero_retention_matches_derived :
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        heterogeneousEnsemble.toDensity) =
      (10 * ((9 + Real.sqrt 5) / 16) ^ 3 +
        5 * ((9 + Real.sqrt 5) / 16) ^ 4 +
        ((9 + Real.sqrt 5) / 16) ^ 5) / 32 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) <
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
          heterogeneousEnsemble.toDensity) ∧
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        heterogeneousEnsemble.toDensity) <
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure boundaryDensity) ∧
    (∀ o : Option Bool,
      0 < ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
        halfDensity o : ℝ)) ∧
    (∀ (ρ : MState (Fin 6 → Bool)) (r : Retention),
      r.yes = 0 → r.no = 0 →
      acceptFive ((lossy (targetPOVM targetB targetB_norm) r).measure ρ) = 0 ∧
      countMass ((lossy (targetPOVM targetB targetB_norm) r).measure ρ) 5 0 = 1) := by
  have hp :
      yesProbability (targetPOVM targetB targetB_norm) heterogeneousEnsemble.toDensity =
        (9 + Real.sqrt 5) / 16 := heterogeneous_density_control.2.1
  have hform :
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
          heterogeneousEnsemble.toDensity) =
        (10 * ((9 + Real.sqrt 5) / 16) ^ 3 +
          5 * ((9 + Real.sqrt 5) / 16) ^ 4 +
          ((9 + Real.sqrt 5) / 16) ^ 5) / 32 := by
    rw [acceptFive_formula, loss_yes, loss_discard, hp]
    simp only [fairHalf]
    ring
  have hint := qd_att_w7_interval_fair_retention_and_boundary_matches_derived
    ((9 + Real.sqrt 5) / 16) heterogeneous_density_control.2.2
  refine ⟨hform, ?_, ?_, half_all_raw_outcomes_positive, zero_retention_rejects⟩
  · rw [hform, ← hint.1]
    exact hint.2.1
  · rw [hform, ← hint.1]
    exact hint.2.2.1

theorem qd_att_w15_fair_low_count_masses_and_subthreshold_sum_matches_derived
    (ρ : MState (Fin 6 → Bool)) :
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 1 = 5 / 32 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 2 = 5 / 16 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 0 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 1 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 2 = 1 / 2 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hc0 :
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 0 = 1 / 32 :=
    (qd_att_w4_fair_count_distribution_and_ideal_clean_matches_derived ρ).1
  have hc1 :
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 1 = 5 / 32 := by
    rw [lossy_count, qd_att_w7_fairHalf_retention_eq ρ]
    norm_num [Nat.choose]
  have hc2 :
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 2 = 5 / 16 := by
    rw [lossy_count, qd_att_w7_fairHalf_retention_eq ρ]
    norm_num [Nat.choose]
  refine ⟨hc1, hc2, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hc0, hc1, hc2]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w15_half_clean_masses_and_selective_gain_matches_derived :
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 3 =
      5 / 128 ∧
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 4 =
      5 / 512 ∧
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 5 =
      1 / 1024 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) -
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) =
        5616867 / 16000000 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 := half_acceptance
  refine ⟨?_, ?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [cleanMass_eq, countWeight_binomial, loss_yes, loss_discard, hp]
    norm_num [fairHalf, Nat.choose]
  · rw [cleanMass_eq, countWeight_binomial, loss_yes, loss_discard, hp]
    norm_num [fairHalf, Nat.choose]
  · rw [cleanMass_eq, countWeight_binomial, loss_yes, loss_discard, hp]
    norm_num [fairHalf, Nat.choose]
  · rw [unfair_half_control.1, fair_half_control.1]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w18_fair_count_partition_of_unity_and_ideal_gap_matches_derived
    (ρ : MState (Fin 6 → Bool)) :
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 0 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 1 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 2 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 3 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 4 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 5 = 1 ∧
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (density targetB targetB_norm)) -
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) =
      461 / 1024 ∧
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) <
      acceptFive
        ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
          (density targetB targetB_norm)) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hlow := (qd_att_w15_fair_low_count_masses_and_subthreshold_sum_matches_derived ρ).2.2.1
  have hhi := qd_att_w4_fair_count_distribution_and_ideal_clean_matches_derived ρ
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · linarith [hlow, hhi.2.1, hhi.2.2.1, hhi.2.2.2.1]
  · rw [ideal_fair_power, fair_half_control.1]
    norm_num
  · rw [unfair_half_control.1, ideal_fair_power]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w18_center_fair_acceptance_and_raw_outcome_conservation_matches_derived :
    acceptFive
      ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity) =
      (10 * (703 / 1000 : ℝ) ^ 3 +
        5 * (703 / 1000 : ℝ) ^ 4 +
        (703 / 1000 : ℝ) ^ 5) / 32 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some true) : ℝ)) = 1 / 4 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some false) : ℝ)) = 1 / 4 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      none : ℝ)) = 1 / 2 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some true) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some false) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      none : ℝ)) = 1 ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 := half_acceptance
  have hst :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
        (some true) : ℝ)) = 1 / 4 := by
    rw [loss_yes, hp]
    norm_num [fairHalf]
  have hsf :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
        (some false) : ℝ)) = 1 / 4 := by
    rw [loss_no, hp]
    norm_num [fairHalf]
  have hnone :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
        none : ℝ)) = 1 / 2 := by
    rw [loss_discard, hp]
    norm_num [fairHalf]
  refine ⟨?_, hst, hsf, hnone, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [(qd_att_w7_interval_fair_retention_and_boundary_matches_derived _ qd_den_w7_centerMem).1]
    norm_num [qdPhotonicBranchingFidelityB]
  · rw [hst, hsf, hnone]
    norm_num

theorem qd_att_w22_ideal_vs_unfair_half_and_fair_half_accept_five_gaps_matches_derived :
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (density targetB targetB_norm)) -
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) =
      461 / 1024 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (density targetB targetB_norm)) -
      acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) =
      793129 / 8000000 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) <
      acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) <
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (density targetB targetB_norm)) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [ideal_fair_power, fair_half_control.1]
    norm_num
  · rw [ideal_fair_power, unfair_half_control.1]
    norm_num
  · rw [fair_half_control.1, unfair_half_control.1]
    norm_num
  · rw [unfair_half_control.1, ideal_fair_power]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w22_fair_retention_invariance_and_half_biased_retention_gap_matches_derived
    (ρ : MState (Fin 6 → Bool)) :
    retention (targetPOVM targetB targetB_norm) ρ fairHalf -
      retention (targetPOVM targetB targetB_norm) halfDensity biasedRetention =
      9 / 200 ∧
    retention (targetPOVM targetB targetB_norm)
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity biasedRetention -
      retention (targetPOVM targetB targetB_norm) ρ fairHalf =
      13567 / 100000 ∧
    retention (targetPOVM targetB targetB_norm)
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity biasedRetention -
      retention (targetPOVM targetB targetB_norm) halfDensity biasedRetention =
      18067 / 100000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hfair := qd_att_w7_fairHalf_retention_eq ρ
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 :=
    half_acceptance
  have hhalf :
      retention (targetPOVM targetB targetB_norm) halfDensity biasedRetention =
        91 / 200 := by
    rw [retention_eq, hp]
    norm_num [biasedRetention]
  have hctr := qd_ro_w18_interval_biased_retention_band_and_center_matches_derived.2.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hfair, hhalf]
    norm_num
  · rw [hctr, hfair]
    norm_num
  · rw [hctr, hhalf]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_att_w26_half_biased_raw_outcomes_and_conservation_matches_derived :
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      (some true) : ℝ)) = 9 / 20 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      (some false) : ℝ)) = 1 / 200 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      none : ℝ)) = 109 / 200 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      (some true) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      (some false) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      none : ℝ)) = 1 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      (some true) : ℝ)) -
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some true) : ℝ)) = 1 / 5 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 := half_acceptance
  have hst :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
        (some true) : ℝ)) = 9 / 20 := by
    rw [loss_yes, hp]
    norm_num [biasedRetention]
  have hsf :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
        (some false) : ℝ)) = 1 / 200 := by
    rw [loss_no, hp]
    norm_num [biasedRetention]
  have hnone :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
        none : ℝ)) = 109 / 200 := by
    rw [loss_discard, hp]
    norm_num [biasedRetention]
  have hfair_st :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
        (some true) : ℝ)) = 1 / 4 := by
    rw [loss_yes, hp]
    norm_num [fairHalf]
  refine ⟨hst, hsf, hnone, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hst, hsf, hnone]
    norm_num
  · rw [hst, hfair_st]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w26_fair_count_symmetry_and_threshold_clean_sum_matches_derived
    (ρ : MState (Fin 6 → Bool)) :
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 0 =
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 5 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 1 =
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 4 ∧
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 2 =
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 3 ∧
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 3 +
      cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 4 +
      cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 5 =
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hhi := qd_att_w4_fair_count_distribution_and_ideal_clean_matches_derived ρ
  have hlow := qd_att_w15_fair_low_count_masses_and_subthreshold_sum_matches_derived ρ
  have hclean := qd_att_w15_half_clean_masses_and_selective_gain_matches_derived
  refine ⟨?_, ?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hhi.1, hhi.2.2.2.1]
  · rw [hlow.1, hhi.2.2.1]
  · rw [hlow.2.1, hhi.2.1]
  · rw [hclean.1, hclean.2.1, hclean.2.2.1, fair_half_control.1]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_att_w30_center_fair_raw_outcomes_and_conservation_matches_derived :
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) = 703 / 2000 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some false) : ℝ)) = 297 / 2000 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity none : ℝ)) = 1 / 2 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some false) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity none : ℝ)) = 1 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) -
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some true) : ℝ)) = 203 / 2000 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hp :
      yesProbability (targetPOVM targetB targetB_norm)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity = 703 / 1000 := by
    change acceptance targetB targetB_norm
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity = 703 / 1000
    rw [(interval_density_control _ qd_den_w7_centerMem).2.1]
    norm_num [qdPhotonicBranchingFidelityB]
  have hst :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity (some true) : ℝ)) = 703 / 2000 := by
    rw [loss_yes, hp]
    norm_num [fairHalf]
  have hsf :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity (some false) : ℝ)) = 297 / 2000 := by
    rw [loss_no, hp]
    norm_num [fairHalf]
  have hnone :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity none : ℝ)) = 1 / 2 := by
    rw [loss_discard, hp]
    norm_num [fairHalf]
  have hhalf_p : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 :=
    half_acceptance
  have hhalf_st :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
        (some true) : ℝ)) = 1 / 4 := by
    rw [loss_yes, hhalf_p]
    norm_num [fairHalf]
  refine ⟨hst, hsf, hnone, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hst, hsf, hnone]
    norm_num
  · rw [hst, hhalf_st]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w30_fair_threshold_count_sum_and_unfair_half_gain_matches_derived
    (ρ : MState (Fin 6 → Bool)) :
    countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 3 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 4 +
      countMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure ρ) 5 5 = 1 / 2 ∧
    acceptFive ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity) -
      acceptFive ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) =
      5616867 / 16000000 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some false) : ℝ)) -
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure halfDensity
      (some false) : ℝ)) = 49 / 200 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hhi := qd_att_w4_fair_count_distribution_and_ideal_clean_matches_derived ρ
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 := half_acceptance
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hhi.2.1, hhi.2.2.1, hhi.2.2.2.1]
    norm_num
  · rw [unfair_half_control.1, fair_half_control.1]
    norm_num
  · rw [loss_no, loss_no, hp]
    norm_num [fairHalf, biasedRetention]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_att_w34_clean_gaps_matches_derived :
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 3 -
      cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 4 =
      15 / 512 ∧
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 4 -
      cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 5 =
      9 / 1024 ∧
    cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 3 -
      cleanMass ((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity) 5 5 =
      39 / 1024 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hclean := qd_att_w15_half_clean_masses_and_selective_gain_matches_derived
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hclean.1, hclean.2.1]
    norm_num
  · rw [hclean.2.1, hclean.2.2.1]
    norm_num
  · rw [hclean.1, hclean.2.2.1]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_att_w34_ctr_loss_matches_derived :
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
      (some false) : ℝ)) -
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some false) : ℝ)) = 203 / 2000 ∧
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity none : ℝ)) -
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity none : ℝ)) = 0 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) -
    (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) = 703 / 2500 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hc := qd_att_w30_center_fair_raw_outcomes_and_conservation_matches_derived
  have hcb := qd_ro_w26_center_lossy_outcomes_and_heterogeneous_retention_gap_matches_derived.1
  have hp : yesProbability (targetPOVM targetB targetB_norm) halfDensity = 1 / 2 := half_acceptance
  have hhalf_sf :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity
        (some false) : ℝ)) = 1 / 4 := by
    rw [loss_no, hp]
    norm_num [fairHalf]
  have hhalf_none :
      (((lossy (targetPOVM targetB targetB_norm) fairHalf).measure halfDensity none : ℝ)) =
        1 / 2 := by
    rw [loss_discard, hp]
    norm_num [fairHalf]
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hhalf_sf, hc.2.1]
    norm_num
  · rw [hc.2.2.1, hhalf_none]
    norm_num
  · rw [hcb, hc.1]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

example :
    retention (targetPOVM targetB targetB_norm) halfDensity fairHalf = 1 / 2 :=
  qd_att_w7_fair_vs_biased_retention_factorization_matches_derived.1
assert_pure_kernel acceptFive_counts
assert_pure_kernel acceptFive_formula
assert_pure_kernel conditional_count_law
assert_pure_kernel halfEnsemble
assert_pure_kernel half_represented
assert_pure_kernel half_acceptance
assert_pure_kernel fair_half_control
assert_pure_kernel unfair_half_control
assert_pure_kernel ideal_fair_power
assert_pure_kernel actual_boundary_fair_control
assert_pure_kernel half_all_raw_outcomes_positive
assert_pure_kernel zero_retention_rejects
assert_pure_kernel qd_fair_loss_ordering_matches_derived
assert_pure_kernel qd_selective_loss_bias_matches_derived
assert_pure_kernel qd_att_w7_fairHalf_retention_eq
assert_pure_kernel qd_att_w7_fairHalf_retention_pos
assert_pure_kernel qd_att_w7_fairHalf_retention_lt_one
assert_pure_kernel qd_att_w7_fair_vs_biased_retention_factorization_matches_derived
assert_pure_kernel qd_att_w7_interval_fair_retention_and_boundary_matches_derived
assert_pure_kernel qd_att_w4_fair_count_distribution_and_ideal_clean_matches_derived
assert_pure_kernel qd_att_w4_heterogeneous_fair_attempt_and_zero_retention_matches_derived
assert_pure_kernel qd_att_w15_fair_low_count_masses_and_subthreshold_sum_matches_derived
assert_pure_kernel qd_att_w15_half_clean_masses_and_selective_gain_matches_derived
assert_pure_kernel qd_att_w18_fair_count_partition_of_unity_and_ideal_gap_matches_derived
assert_pure_kernel qd_att_w18_center_fair_acceptance_and_raw_outcome_conservation_matches_derived
assert_pure_kernel qd_att_w22_ideal_vs_unfair_half_and_fair_half_accept_five_gaps_matches_derived
assert_pure_kernel qd_att_w22_fair_retention_invariance_and_half_biased_retention_gap_matches_derived
assert_pure_kernel qd_att_w26_half_biased_raw_outcomes_and_conservation_matches_derived
assert_pure_kernel qd_att_w26_fair_count_symmetry_and_threshold_clean_sum_matches_derived
assert_pure_kernel qd_att_w30_center_fair_raw_outcomes_and_conservation_matches_derived
assert_pure_kernel qd_att_w30_fair_threshold_count_sum_and_unfair_half_gain_matches_derived
assert_pure_kernel qd_att_w34_clean_gaps_matches_derived
assert_pure_kernel qd_att_w34_ctr_loss_matches_derived
end PhysProof.Validation.QDAttemptedTrialsBridge
