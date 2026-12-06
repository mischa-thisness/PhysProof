import PhysProof.Physics.Quantum.BinaryReadoutChannel
import PhysProof.Validation.QuantumInfo.QDRepeatedWitnessBridge

/-! Derived calibration for a noisy target-witness readout — The original paper reconstructs a density from 729 local Pauli settings and reports a resampling uncertainty. -/

set_option linter.style.longLine false
set_option maxRecDepth 2000
open scoped BigOperators
noncomputable section
namespace PhysProof.Validation.QDReadoutBridge
open BinaryReadoutChannel FiniteEnsembleWitness RepeatedMeasurementWitness
open QDBranchingBBridge QDDensityWitnessBridge QDRepeatedWitnessBridge

attribute [local irreducible] allSuccess eventMass trials copiedLaw retention

def onePercent : Confusion where
  alpha := 1/100
  beta := 1/100
  alpha_nonneg := by norm_num
  alpha_le_one := by norm_num
  beta_nonneg := by norm_num
  beta_le_one := by norm_num

theorem one_percent_uniform (ρ : MState (Fin 6 → Bool)) :
    |yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) ρ -
      acceptance targetB targetB_norm ρ| ≤ 1/100 := by
  exact calibrated_to_delta _ ρ onePercent (1/100) (by norm_num [onePercent])
    (by norm_num [onePercent])

theorem one_percent_false_positive (ρ : MState (Fin 6 → Bool))
    (hρ : RepresentedBiseparable ρ) :
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure ρ) 40 < 1/20 :=
  forty_trial_false_positive ρ hρ _ (one_percent_uniform ρ)

theorem one_percent_null_sharp (ρ : MState (Fin 6 → Bool))
    (hρ : RepresentedBiseparable ρ) (n : ℕ) :
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure ρ) n ≤
      (1/100 + (98/100)*cutCeiling)^n := by
  apply allSuccess_bound
  have h := monotone_ceiling (targetPOVM targetB targetB_norm) ρ
    onePercent cutCeiling (by norm_num [onePercent]) (represented_acceptance_bound ρ hρ)
  convert h using 1 <;> norm_num [onePercent, yesProbability]

theorem endpoints_attained :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density targetB targetB_norm) = 99/100 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density flippedTarget flippedTarget_norm) = 1/100 := by
  have hi : yesProbability (targetPOVM targetB targetB_norm)
      (density targetB targetB_norm) = 1 := by
    change acceptance targetB targetB_norm (density targetB targetB_norm) = 1
    rw [acceptance_pure, ideal_target_above_cut_ceiling.1]
  have hz : yesProbability (targetPOVM targetB targetB_norm)
      (density flippedTarget flippedTarget_norm) = 0 := flipped_target_zero_acceptance
  constructor <;> rw [confused_probability] <;> norm_num [hi,hz,onePercent]

theorem noisy_ideal_power :
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure
      (density targetB targetB_norm)) 40 = (99/100 : ℝ)^40 ∧
    (1/2 : ℝ) < (99/100 : ℝ)^40 ∧ (99/100 : ℝ)^40 < 1 := by
  constructor
  · rw [allSuccess_eq]; change (yesProbability _ _)^40 = _; rw [endpoints_attained.1]
  · norm_num

def biasedRetention : Retention where
  yes := 9/10
  no := 1/100
  yes_nonneg := by norm_num
  yes_le_one := by norm_num
  no_nonneg := by norm_num
  no_le_one := by norm_num

theorem ceiling_gt_nine_tenths : (9/10 : ℝ) < cutCeiling := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hn := Real.sqrt_nonneg (5 : ℝ)
  unfold cutCeiling
  nlinarith

theorem boundary_retention_positive :
    0 < retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention := by
  rw [retention_eq]
  change 0 < biasedRetention.yes * acceptance _ _ _ + biasedRetention.no * (1-acceptance _ _ _)
  rw [boundary_acceptance]
  norm_num [biasedRetention]
  linarith [cutCeiling_pos]

def selectedBoundary : ProbDistribution Bool :=
  retained (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention boundary_retention_positive

theorem all_loss_outcomes_populated :
    ∀ o : Option Bool, 0 < ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      boundaryDensity o : ℝ) := by
  intro o
  have hc : yesProbability (targetPOVM targetB targetB_norm) boundaryDensity = cutCeiling :=
    boundary_acceptance
  cases o with
  | none =>
    rw [loss_discard, hc]
    norm_num [biasedRetention]
    nlinarith [cutCeiling_pos, ideal_target_above_cut_ceiling.2]
  | some b =>
    cases b
    · rw [loss_no,hc]
      exact mul_pos (by norm_num [biasedRetention])
        (sub_pos.mpr ideal_target_above_cut_ceiling.2)
    · rw [loss_yes,hc]
      exact mul_pos (by norm_num [biasedRetention]) cutCeiling_pos

theorem selection_exceeds_99 : (99/100 : ℝ) < (selectedBoundary true : ℝ) := by
  rw [selectedBoundary, retained_yes]
  apply (lt_div_iff₀ boundary_retention_positive).2
  rw [retention_eq]
  change (99/100 : ℝ)*(biasedRetention.yes*acceptance _ _ _ +
    biasedRetention.no*(1-acceptance _ _ _)) < biasedRetention.yes*acceptance _ _ _
  rw [boundary_acceptance]
  norm_num [biasedRetention]
  linarith [ceiling_gt_nine_tenths]

theorem selection_false_positive_control :
    RepresentedBiseparable boundaryDensity ∧ (1/2 : ℝ) < allSuccess selectedBoundary 40 := by
  refine ⟨boundary_represented, ?_⟩
  rw [allSuccess_eq]
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 99/100) selection_exceeds_99.le 40
  have hnum : (1/2 : ℝ) < (99/100 : ℝ)^40 := by norm_num
  linarith

theorem qd_noisy_readout_separation_matches_derived (ρ : MState (Fin 6 → Bool))
    (hρ : RepresentedBiseparable ρ) :
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure ρ) 40 < 1 / 20 ∧
    (1 / 2 : ℝ) <
      allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure
        (density targetB targetB_norm)) 40 := by
  refine ⟨one_percent_false_positive ρ hρ, ?_⟩
  rw [noisy_ideal_power.1]
  exact noisy_ideal_power.2.1

theorem qd_readout_endpoint_gap_and_selection_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density targetB targetB_norm) -
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density flippedTarget flippedTarget_norm) = 49 / 50 ∧
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure
      boundaryDensity) 40 < 1 / 20 ∧
    (1 / 2 : ℝ) < allSuccess selectedBoundary 40 := by
  refine ⟨?_, one_percent_false_positive boundaryDensity boundary_represented,
    selection_false_positive_control.2⟩
  rw [endpoints_attained.1, endpoints_attained.2]
  norm_num

theorem qd_ro_w7_affine_confused_interval_readout_matches_derived (f : ℝ)
    (hf : f ∈ qdPhotonicBranchingFidelityB.interval) :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (intervalEnsemble f hf).toDensity = 1 / 100 + (98 / 100) * f ∧
    |yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (intervalEnsemble f hf).toDensity - f| ≤ 1 / 100 ∧
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure
      (intervalEnsemble f hf).toDensity) 40 ≤ (1 / 100 + (98 / 100) * cutCeiling) ^ 40 ∧
    allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure
      (intervalEnsemble f hf).toDensity) 40 < 1 / 20 ∧
    1 / 100 + (98 / 100) * f ∈ TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB := by
  have hctrl := interval_density_control f hf
  have haff :
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble f hf).toDensity = 1 / 100 + (98 / 100) * f := by
    rw [confused_affine]
    change onePercent.alpha + (1 - onePercent.alpha - onePercent.beta) *
      acceptance targetB targetB_norm (intervalEnsemble f hf).toDensity = _
    rw [hctrl.2.1]
    norm_num [onePercent]
  refine ⟨haff, ?_, one_percent_null_sharp _ hctrl.1 40,
    one_percent_false_positive _ hctrl.1, ?_⟩
  · have hunif := one_percent_uniform (intervalEnsemble f hf).toDensity
    rwa [hctrl.2.1] at hunif
  · change 1 / 100 + (98 / 100) * f ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    have hlo := hf.1
    have hhi := hf.2
    norm_num [Measurement.interval, qdPhotonicBranchingFidelityB] at hlo hhi
    constructor <;> linarith

theorem qd_ro_w7_retained_bias_and_loss_outcomes_matches_derived :
    (selectedBoundary true : ℝ) - cutCeiling =
      cutCeiling * (1 - cutCeiling) * (89 / 100) /
        retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention ∧
    cutCeiling < (99 / 100 : ℝ) ∧
    (99 / 100 : ℝ) < (selectedBoundary true : ℝ) ∧
    (∀ o : Option Bool,
      0 < ((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
        boundaryDensity o : ℝ)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, selection_exceeds_99, all_loss_outcomes_populated,
    qdPhotonicObjectivityTestB_consistent⟩
  · have hb := retained_bias (targetPOVM targetB targetB_norm) boundaryDensity
      biasedRetention boundary_retention_positive
    change (selectedBoundary true : ℝ) -
      acceptance targetB targetB_norm boundaryDensity =
      acceptance targetB targetB_norm boundaryDensity *
        (1 - acceptance targetB targetB_norm boundaryDensity) *
        (biasedRetention.yes - biasedRetention.no) /
        retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention at hb
    rw [boundary_acceptance] at hb
    have hdiff : biasedRetention.yes - biasedRetention.no = 89 / 100 := by
      norm_num [biasedRetention]
    rwa [hdiff] at hb
  · linarith [ceiling_lt_91]

theorem qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity =
      (249 + 49 * Real.sqrt 5) / 400 ∧
    (∀ n : ℕ,
      allSuccess ((confused (targetPOVM targetB targetB_norm) onePercent).measure
        boundaryDensity) n =
        (1 / 100 + (98 / 100) * cutCeiling) ^ n) ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density targetB targetB_norm) -
      acceptance targetB targetB_norm (density targetB targetB_norm) = -(1 / 100) ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density flippedTarget flippedTarget_norm) -
      acceptance targetB targetB_norm (density flippedTarget flippedTarget_norm) = 1 / 100 ∧
    (∀ ρ : MState (Fin 6 → Bool),
      |yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) ρ -
        acceptance targetB targetB_norm ρ| ≤ 1 / 100) := by
  have hbd_yes :
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity =
        1 / 100 + (98 / 100) * cutCeiling := by
    rw [confused_affine]
    change onePercent.alpha + (1 - onePercent.alpha - onePercent.beta) *
      acceptance targetB targetB_norm boundaryDensity = _
    rw [boundary_acceptance]
    norm_num [onePercent]
  refine ⟨?_, ?_, ?_, ?_, one_percent_uniform⟩
  · rw [hbd_yes]
    unfold cutCeiling
    ring
  · intro n
    rw [allSuccess_eq]
    change (yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      boundaryDensity) ^ n = _
    rw [hbd_yes]
  · rw [endpoints_attained.1, acceptance_pure, ideal_target_above_cut_ceiling.1]
    norm_num
  · rw [endpoints_attained.2, flipped_target_zero_acceptance]
    norm_num

theorem qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      heterogeneousEnsemble.toDensity = (449 + 49 * Real.sqrt 5) / 800 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      heterogeneousEnsemble.toDensity <
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        boundaryDensity ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      heterogeneousEnsemble.toDensity ∈
      TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB ∧
    retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention =
      (453 + 89 * Real.sqrt 5) / 800 := by
  have hhet_yes :
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        heterogeneousEnsemble.toDensity = (449 + 49 * Real.sqrt 5) / 800 := by
    rw [confused_affine]
    change onePercent.alpha + (1 - onePercent.alpha - onePercent.beta) *
      acceptance targetB targetB_norm heterogeneousEnsemble.toDensity = _
    rw [heterogeneous_density_control.2.1]
    norm_num [onePercent]
    ring
  refine ⟨hhet_yes, ?_, ?_, ?_⟩
  · rw [hhet_yes, qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived.1]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [hhet_yes]
    change (449 + 49 * Real.sqrt 5) / 800 ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    constructor <;> nlinarith [Real.sqrt_nonneg 5]
  · rw [retention_eq]
    change biasedRetention.yes * acceptance targetB targetB_norm boundaryDensity +
      biasedRetention.no * (1 - acceptance targetB targetB_norm boundaryDensity) = _
    rw [boundary_acceptance]
    unfold cutCeiling
    norm_num [biasedRetention]
    ring

theorem qd_ro_w15_confused_interval_shift_and_band_matches_derived :
    (∀ f ∈ qdPhotonicBranchingFidelityB.interval,
      ∀ hf : f ∈ qdPhotonicBranchingFidelityB.interval,
        yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (intervalEnsemble f hf).toDensity - f = (1 - 2 * f) / 100 ∧
        (34751 / 50000 : ℝ) ≤
          yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
            (intervalEnsemble f hf).toDensity ∧
        yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (intervalEnsemble f hf).toDensity ≤ 35143 / 50000) ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ) qd_den_w7_centerMem).toDensity =
      34947 / 50000 ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · intro f _ hf
    have haff := (qd_ro_w7_affine_confused_interval_readout_matches_derived f hf).1
    have hf_mem := hf
    rw [Measurement.interval, Set.mem_Icc] at hf_mem
    simp only [qdPhotonicBranchingFidelityB] at hf_mem
    push_cast at hf_mem
    refine ⟨?_, ?_, ?_⟩
    · rw [haff]
      ring
    · rw [haff]
      linarith [hf_mem.1]
    · rw [haff]
      linarith [hf_mem.2]
  · rw [(qd_ro_w7_affine_confused_interval_readout_matches_derived _ qd_den_w7_centerMem).1]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_ro_w15_lossy_outcome_decomposition_and_retention_bracket_matches_derived :
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
      (some true) : ℝ)) = (45 + 9 * Real.sqrt 5) / 80 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
      (some false) : ℝ)) = (3 - Real.sqrt 5) / 800 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
      none : ℝ)) = (347 - 89 * Real.sqrt 5) / 800 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
      (some true) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
      (some false) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
      none : ℝ)) = 1 ∧
    (4 / 5 : ℝ) < retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention ∧
    retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention < 82 / 100 ∧
    retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention ∈
      TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB := by
  have hc : yesProbability (targetPOVM targetB targetB_norm) boundaryDensity = cutCeiling :=
    boundary_acceptance
  have hst :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
        (some true) : ℝ)) = (45 + 9 * Real.sqrt 5) / 80 := by
    rw [loss_yes, hc]
    unfold cutCeiling
    norm_num [biasedRetention]
    ring
  have hsf :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
        (some false) : ℝ)) = (3 - Real.sqrt 5) / 800 := by
    rw [loss_no, hc]
    unfold cutCeiling
    norm_num [biasedRetention]
    ring
  have hnone :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure boundaryDensity
        none : ℝ)) = (347 - 89 * Real.sqrt 5) / 800 := by
    rw [loss_discard, hc]
    unfold cutCeiling
    norm_num [biasedRetention]
    ring
  have hret := qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived.2.2.2
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  refine ⟨hst, hsf, hnone, ?_, ?_, ?_, ?_⟩
  · rw [hst, hsf, hnone]
    ring
  · rw [hret]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [hret]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [hret]
    change (453 + 89 * Real.sqrt 5) / 800 ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    constructor <;> nlinarith [Real.sqrt_nonneg 5]

theorem qd_ro_w18_confused_endpoint_sum_and_boundary_heterogeneous_gap_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density targetB targetB_norm) +
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density flippedTarget flippedTarget_norm) = 1 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density targetB targetB_norm) -
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (density flippedTarget flippedTarget_norm) = 98 / 100 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        heterogeneousEnsemble.toDensity = (49 + 49 * Real.sqrt 5) / 800 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [endpoints_attained.1, endpoints_attained.2]
    norm_num
  · rw [endpoints_attained.1, endpoints_attained.2]
    norm_num
  · rw [qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived.1,
        qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived.1]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_ro_w18_interval_biased_retention_band_and_center_matches_derived :
    (∀ f ∈ qdPhotonicBranchingFidelityB.interval,
      ∀ hf : f ∈ qdPhotonicBranchingFidelityB.interval,
        retention (targetPOVM targetB targetB_norm)
          (intervalEnsemble f hf).toDensity biasedRetention =
          1 / 100 + (89 / 100) * f ∧
        (63211 / 100000 : ℝ) ≤
          retention (targetPOVM targetB targetB_norm)
            (intervalEnsemble f hf).toDensity biasedRetention ∧
        retention (targetPOVM targetB targetB_norm)
          (intervalEnsemble f hf).toDensity biasedRetention ≤
          63923 / 100000) ∧
    retention (targetPOVM targetB targetB_norm)
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity biasedRetention =
      63567 / 100000 ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (14 / 1000 : ℝ) (26 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hret_f : ∀ f (hf : f ∈ qdPhotonicBranchingFidelityB.interval),
      retention (targetPOVM targetB targetB_norm)
        (intervalEnsemble f hf).toDensity biasedRetention =
        1 / 100 + (89 / 100) * f := by
    intro f hf
    rw [retention_eq]
    change biasedRetention.yes *
        acceptance targetB targetB_norm (intervalEnsemble f hf).toDensity +
      biasedRetention.no *
        (1 - acceptance targetB targetB_norm (intervalEnsemble f hf).toDensity) = _
    rw [(interval_density_control f hf).2.1]
    norm_num [biasedRetention]
    ring
  refine ⟨?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · intro f _ hf
    have hf_mem := hf
    rw [Measurement.interval, Set.mem_Icc] at hf_mem
    simp only [qdPhotonicBranchingFidelityB] at hf_mem
    push_cast at hf_mem
    refine ⟨hret_f f hf, ?_, ?_⟩
    · rw [hret_f f hf]
      linarith [hf_mem.1]
    · rw [hret_f f hf]
      linarith [hf_mem.2]
  · rw [hret_f _ qd_den_w7_centerMem]
    norm_num [qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceB]

theorem qd_ro_w22_center_confused_readout_vs_endpoints_and_sum_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density targetB targetB_norm) -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity =
      14553 / 50000 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density flippedTarget flippedTarget_norm) =
      34447 / 50000 ∧
    (yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density targetB targetB_norm) -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity) +
    (yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density flippedTarget flippedTarget_norm)) =
      49 / 50 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have he := endpoints_attained
  have hc := qd_ro_w15_confused_interval_shift_and_band_matches_derived.2.1
  have h1 :
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (density targetB targetB_norm) -
        yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
            qd_den_w7_centerMem).toDensity =
        14553 / 50000 := by
    rw [he.1, hc]
    norm_num
  have h2 :
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
            qd_den_w7_centerMem).toDensity -
        yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (density flippedTarget flippedTarget_norm) =
        34447 / 50000 := by
    rw [hc, he.2]
    norm_num
  refine ⟨h1, h2, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [h1, h2]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_ro_w22_boundary_vs_heterogeneous_biased_retention_gap_matches_derived :
    retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention -
      retention (targetPOVM targetB targetB_norm)
        heterogeneousEnsemble.toDensity biasedRetention =
      (89 + 89 * Real.sqrt 5) / 1600 ∧
    retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention -
      retention (targetPOVM targetB targetB_norm)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity biasedRetention =
      (11125 * Real.sqrt 5 - 6942) / 100000 ∧
    retention (targetPOVM targetB targetB_norm)
      heterogeneousEnsemble.toDensity biasedRetention <
      retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hb := qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived.2.2.2
  have hh :
      retention (targetPOVM targetB targetB_norm)
        heterogeneousEnsemble.toDensity biasedRetention =
      (817 + 89 * Real.sqrt 5) / 1600 := by
    rw [retention_eq]
    change biasedRetention.yes * acceptance targetB targetB_norm heterogeneousEnsemble.toDensity +
      biasedRetention.no * (1 - acceptance targetB targetB_norm heterogeneousEnsemble.toDensity) = _
    rw [heterogeneous_density_control.2.1]
    norm_num [biasedRetention]
    ring
  have hc := qd_ro_w18_interval_biased_retention_band_and_center_matches_derived.2.1
  have hdiff :
      retention (targetPOVM targetB targetB_norm) boundaryDensity biasedRetention -
        retention (targetPOVM targetB targetB_norm)
          heterogeneousEnsemble.toDensity biasedRetention =
        (89 + 89 * Real.sqrt 5) / 1600 := by
    rw [hb, hh]
    ring
  refine ⟨hdiff, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hb, hc]
    ring
  · have hpos : (0 : ℝ) < (89 + 89 * Real.sqrt 5) / 1600 := by
      positivity
    exact sub_pos.mp (hdiff.symm ▸ hpos)
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_ro_w26_boundary_vs_center_confused_readout_and_ideal_headroom_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity =
      (6125 * Real.sqrt 5 - 3822) / 50000 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density targetB targetB_norm) -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity =
      (294 - 98 * Real.sqrt 5) / 800 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity <
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hb := qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived.1
  have hc := qd_ro_w15_confused_interval_shift_and_band_matches_derived.2.1
  have he := endpoints_attained.1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have hdiff :
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity -
        yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
          (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
            qd_den_w7_centerMem).toDensity =
        (6125 * Real.sqrt 5 - 3822) / 50000 := by
    rw [hb, hc]
    ring
  refine ⟨hdiff, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [he, hb]
    ring
  · have hpos : (0 : ℝ) < (6125 * Real.sqrt 5 - 3822) / 50000 := by
      nlinarith [Real.sqrt_nonneg 5]
    exact sub_pos.mp (hdiff.symm ▸ hpos)
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_ro_w26_center_lossy_outcomes_and_heterogeneous_retention_gap_matches_derived :
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) = 6327 / 10000 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some false) : ℝ)) = 297 / 100000 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity none : ℝ)) = 36433 / 100000 ∧
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some true) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity (some false) : ℝ)) +
    (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity none : ℝ)) = 1 ∧
    retention (targetPOVM targetB targetB_norm)
      (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
        qd_den_w7_centerMem).toDensity biasedRetention -
      retention (targetPOVM targetB targetB_norm)
        heterogeneousEnsemble.toDensity biasedRetention =
      (25009 - 11125 * Real.sqrt 5) / 200000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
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
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity (some true) : ℝ)) = 6327 / 10000 := by
    rw [loss_yes, hp]
    norm_num [biasedRetention]
  have hsf :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity (some false) : ℝ)) = 297 / 100000 := by
    rw [loss_no, hp]
    norm_num [biasedRetention]
  have hnone :
      (((lossy (targetPOVM targetB targetB_norm) biasedRetention).measure
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity none : ℝ)) = 36433 / 100000 := by
    rw [loss_discard, hp]
    norm_num [biasedRetention]
  have hc := qd_ro_w18_interval_biased_retention_band_and_center_matches_derived.2.1
  have hh :
      retention (targetPOVM targetB targetB_norm)
        heterogeneousEnsemble.toDensity biasedRetention =
      (817 + 89 * Real.sqrt 5) / 1600 := by
    rw [retention_eq]
    change biasedRetention.yes * acceptance targetB targetB_norm heterogeneousEnsemble.toDensity +
      biasedRetention.no * (1 - acceptance targetB targetB_norm heterogeneousEnsemble.toDensity) = _
    rw [heterogeneous_density_control.2.1]
    norm_num [biasedRetention]
    ring
  refine ⟨hst, hsf, hnone, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hst, hsf, hnone]
    norm_num
  · rw [hc, hh]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_ro_w30_center_vs_heterogeneous_confused_readout_and_ideal_headroom_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        heterogeneousEnsemble.toDensity =
      (13769 - 6125 * Real.sqrt 5) / 100000 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density targetB targetB_norm) -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        heterogeneousEnsemble.toDensity =
      (343 - 49 * Real.sqrt 5) / 800 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity -
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density flippedTarget flippedTarget_norm) =
      (245 + 49 * Real.sqrt 5) / 400 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hc := qd_ro_w15_confused_interval_shift_and_band_matches_derived.2.1
  have hh := qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived.1
  have hb := qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived.1
  have he := endpoints_attained
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hc, hh]
    ring
  · rw [he.1, hh]
    ring
  · rw [hb, he.2]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_ro_w30_ideal_and_flipped_biased_retentions_and_center_headroom_matches_derived :
    retention (targetPOVM targetB targetB_norm) (density targetB targetB_norm) biasedRetention =
      9 / 10 ∧
    retention (targetPOVM targetB targetB_norm)
      (density flippedTarget flippedTarget_norm) biasedRetention =
      1 / 100 ∧
    retention (targetPOVM targetB targetB_norm) (density targetB targetB_norm) biasedRetention -
      retention (targetPOVM targetB targetB_norm)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity biasedRetention =
      26433 / 100000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hideal :
      retention (targetPOVM targetB targetB_norm) (density targetB targetB_norm) biasedRetention =
        9 / 10 := by
    rw [retention_eq]
    change biasedRetention.yes * acceptance targetB targetB_norm (density targetB targetB_norm) +
      biasedRetention.no * (1 - acceptance targetB targetB_norm (density targetB targetB_norm)) = _
    rw [acceptance_pure, ideal_target_above_cut_ceiling.1]
    norm_num [biasedRetention]
  have hflip :
      retention (targetPOVM targetB targetB_norm)
        (density flippedTarget flippedTarget_norm) biasedRetention =
        1 / 100 := by
    rw [retention_eq]
    change biasedRetention.yes *
        acceptance targetB targetB_norm (density flippedTarget flippedTarget_norm) +
      biasedRetention.no *
        (1 - acceptance targetB targetB_norm (density flippedTarget flippedTarget_norm)) = _
    rw [flipped_target_zero_acceptance]
    norm_num [biasedRetention]
  have hc := qd_ro_w18_interval_biased_retention_band_and_center_matches_derived.2.1
  refine ⟨hideal, hflip, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hideal, hc]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_ro_w34_conf_sums_matches_derived :
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity +
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        heterogeneousEnsemble.toDensity =
      (947 + 147 * Real.sqrt 5) / 800 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent) boundaryDensity +
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density targetB targetB_norm) =
      (645 + 49 * Real.sqrt 5) / 400 ∧
    yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        heterogeneousEnsemble.toDensity +
      yesProbability (confused (targetPOVM targetB targetB_norm) onePercent)
        (density flippedTarget flippedTarget_norm) =
      (457 + 49 * Real.sqrt 5) / 800 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hb := qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived.1
  have hh := qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived.1
  have he := endpoints_attained
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hb, hh]
    ring
  · rw [hb, he.1]
    ring
  · rw [hh, he.2]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_ro_w34_ret_sums_matches_derived :
    retention (targetPOVM targetB targetB_norm) (density targetB targetB_norm) biasedRetention +
      retention (targetPOVM targetB targetB_norm)
        (density flippedTarget flippedTarget_norm) biasedRetention =
      91 / 100 ∧
    retention (targetPOVM targetB targetB_norm)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity biasedRetention +
      retention (targetPOVM targetB targetB_norm)
        (density flippedTarget flippedTarget_norm) biasedRetention =
      64567 / 100000 ∧
    retention (targetPOVM targetB targetB_norm)
        (intervalEnsemble (qdPhotonicBranchingFidelityB.value : ℝ)
          qd_den_w7_centerMem).toDensity biasedRetention +
      retention (targetPOVM targetB targetB_norm) (density targetB targetB_norm) biasedRetention =
      153567 / 100000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hideal := qd_ro_w30_ideal_and_flipped_biased_retentions_and_center_headroom_matches_derived.1
  have hflip := qd_ro_w30_ideal_and_flipped_biased_retentions_and_center_headroom_matches_derived.2.1
  have hc := qd_ro_w18_interval_biased_retention_band_and_center_matches_derived.2.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hideal, hflip]
    norm_num
  · rw [hc, hflip]
    norm_num
  · rw [hc, hideal]
    norm_num
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

example : cutCeiling < (99 / 100 : ℝ) :=
  qd_ro_w7_retained_bias_and_loss_outcomes_matches_derived.2.1
assert_pure_kernel one_percent_uniform
assert_pure_kernel one_percent_false_positive
assert_pure_kernel one_percent_null_sharp
assert_pure_kernel endpoints_attained
assert_pure_kernel noisy_ideal_power
assert_pure_kernel ceiling_gt_nine_tenths
assert_pure_kernel boundary_retention_positive
assert_pure_kernel all_loss_outcomes_populated
assert_pure_kernel selection_exceeds_99
assert_pure_kernel selection_false_positive_control
assert_pure_kernel qd_noisy_readout_separation_matches_derived
assert_pure_kernel qd_readout_endpoint_gap_and_selection_matches_derived
assert_pure_kernel qd_ro_w7_affine_confused_interval_readout_matches_derived
assert_pure_kernel qd_ro_w7_retained_bias_and_loss_outcomes_matches_derived
assert_pure_kernel qd_ro_w4_boundary_attains_sharp_confused_null_matches_derived
assert_pure_kernel qd_ro_w4_heterogeneous_confused_readout_and_retention_matches_derived
assert_pure_kernel qd_ro_w15_confused_interval_shift_and_band_matches_derived
assert_pure_kernel qd_ro_w15_lossy_outcome_decomposition_and_retention_bracket_matches_derived
assert_pure_kernel qd_ro_w18_confused_endpoint_sum_and_boundary_heterogeneous_gap_matches_derived
assert_pure_kernel qd_ro_w18_interval_biased_retention_band_and_center_matches_derived
assert_pure_kernel qd_ro_w22_center_confused_readout_vs_endpoints_and_sum_matches_derived
assert_pure_kernel qd_ro_w22_boundary_vs_heterogeneous_biased_retention_gap_matches_derived
assert_pure_kernel qd_ro_w26_boundary_vs_center_confused_readout_and_ideal_headroom_matches_derived
assert_pure_kernel qd_ro_w26_center_lossy_outcomes_and_heterogeneous_retention_gap_matches_derived
assert_pure_kernel qd_ro_w30_center_vs_heterogeneous_confused_readout_and_ideal_headroom_matches_derived
assert_pure_kernel qd_ro_w30_ideal_and_flipped_biased_retentions_and_center_headroom_matches_derived
assert_pure_kernel qd_ro_w34_conf_sums_matches_derived
assert_pure_kernel qd_ro_w34_ret_sums_matches_derived
end PhysProof.Validation.QDReadoutBridge
