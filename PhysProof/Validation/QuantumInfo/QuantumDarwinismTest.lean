import PhysProof.Validation.TestablePrediction
import PhysProof.Validation.Falsifiability
import PhysProof.Foundations.QuantumDarwinism.ObjectivityBound
import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastPointerDephasing
import PhysProof.Physics.Quantum.GHZFidelityWitness

/-! Quantum Darwinism Photonic Test — Six-photon branching-state fidelities from Chen et al. (2019). -/

namespace PhysProof

def qdPhotonicBranchingFidelityA : Measurement where
  experimentName := "Photonic quantum Darwinism branching state, setting θ→A"
  source := "Chen et al., Science Bulletin 64, 580-585 (2019)"
  doi := "10.1016/j.scib.2019.03.032"
  year := 2019
  value := 859/1000
  uncertainty := 2/1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def qdPhotonicBranchingFidelityB : Measurement where
  experimentName := "Photonic quantum Darwinism branching state, setting θ→B"
  source := "Chen et al., Science Bulletin 64, 580-585 (2019)"
  doi := "10.1016/j.scib.2019.03.032"
  year := 2019
  value := 703/1000
  uncertainty := 4/1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def qdPhotonicPointerCoherenceA : Measurement where
  experimentName := "QD pointer-basis relative-entropy coherence C(ρ_S), setting θ→A"
  source := "Chen et al., Science Bulletin 64, 580-585 (2019); arXiv:1808.07388 L145"
  doi := "10.1016/j.scib.2019.03.032"
  year := 2019
  value := 1/1000
  uncertainty := 4/1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

def qdPhotonicPointerCoherenceB : Measurement where
  experimentName := "QD pointer-basis relative-entropy coherence C(ρ_S), setting θ→B"
  source := "Chen et al., Science Bulletin 64, 580-585 (2019); arXiv:1808.07388 L145"
  doi := "10.1016/j.scib.2019.03.032"
  year := 2019
  value := 20/1000
  uncertainty := 6/1000
  uncertainty_nonneg := by norm_num
  dimension := Dimension.dimensionless

theorem qd_photonic_pointer_coherence_suppressed :
    qdPhotonicPointerCoherenceA.consistentWith (Set.Icc (-1/100 : ℝ) (5/100)) ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (-1/100 : ℝ) (5/100)) ∧
    qdPhotonicPointerCoherenceA.disjointFrom qdPhotonicPointerCoherenceB := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Measurement.consistentWith_Icc_iff]
    constructor <;> norm_num [qdPhotonicPointerCoherenceA]
  · rw [Measurement.consistentWith_Icc_iff]
    constructor <;> norm_num [qdPhotonicPointerCoherenceB]
  · apply Measurement.disjointFrom_of_upper_lt_lower
    simp [qdPhotonicPointerCoherenceA, qdPhotonicPointerCoherenceB]
    norm_num

inductive QDPhotonicObjectivityTestA : Type

noncomputable instance : TestablePrediction QDPhotonicObjectivityTestA where
  theoreticalBound := Set.Icc (1/2) 1
  measurement := qdPhotonicBranchingFidelityA

theorem qdPhotonicObjectivityTestA_consistent :
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  show qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (1/2) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> push_cast <;> norm_num [qdPhotonicBranchingFidelityA]

inductive QDPhotonicObjectivityTestB : Type

noncomputable instance : TestablePrediction QDPhotonicObjectivityTestB where
  theoreticalBound := Set.Icc (1/2) 1
  measurement := qdPhotonicBranchingFidelityB

theorem qdPhotonicObjectivityTestB_consistent :
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  show qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (1/2) 1)
  rw [Measurement.consistentWith_Icc_iff]
  constructor <;> push_cast <;> norm_num [qdPhotonicBranchingFidelityB]

inductive QDPhotonicPointerCoherenceATest : Type

noncomputable instance : TestablePrediction QDPhotonicPointerCoherenceATest where
  theoreticalBound := Set.Icc (-1 / 100) (5 / 100)
  measurement := qdPhotonicPointerCoherenceA

theorem qdPhotonicPointerCoherenceATest_consistent :
    TestablePrediction.isConsistent (alpha := QDPhotonicPointerCoherenceATest) :=
  qd_photonic_pointer_coherence_suppressed.1

inductive QDPhotonicPointerCoherenceBTest : Type

noncomputable instance : TestablePrediction QDPhotonicPointerCoherenceBTest where
  theoreticalBound := Set.Icc (-1 / 100) (5 / 100)
  measurement := qdPhotonicPointerCoherenceB

theorem qdPhotonicPointerCoherenceBTest_consistent :
    TestablePrediction.isConsistent (alpha := QDPhotonicPointerCoherenceBTest) :=
  qd_photonic_pointer_coherence_suppressed.2.1

theorem qd_photonic_falsifies_biseparability (T : Prop)
    (hT : T → (qdPhotonicBranchingFidelityA.value : ℝ) -
      qdPhotonicBranchingFidelityA.uncertainty ≤ 1/2) :
    ¬ T := by
  intro hT_true
  have h := hT hT_true
  norm_num [qdPhotonicBranchingFidelityA] at h

theorem ghz_model_plateau_ratio_one :
    QuantumDarwinism.fragmentMutualInfo
        QuantumDarwinism.broadcastQubitSetup {0} /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 1 := by
  rw [QuantumDarwinism.broadcastQubit_plateau]
  exact div_self (ne_of_gt QuantumDarwinism.mixedQubit_entropy_pos)

theorem ghz_model_ceiling_ratio_two :
    QuantumDarwinism.fragmentMutualInfo
        QuantumDarwinism.broadcastQubitSetup Finset.univ /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 2 := by
  rw [QuantumDarwinism.broadcastQubit_full_env_ceiling, mul_div_assoc]
  have hH : QuantumDarwinism.broadcastQubitSetup.system_entropy ≠ 0 :=
    ne_of_gt QuantumDarwinism.mixedQubit_entropy_pos
  rw [div_self hH, mul_one]

open scoped BigOperators TensorProduct

theorem qd_A_excludes_balanced_cut_ensemble
    {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype J]
    (L R : J → Type*)
    [∀ j, NormedAddCommGroup (L j)] [∀ j, InnerProductSpace ℂ (L j)]
    [∀ j, NormedAddCommGroup (R j)] [∀ j, InnerProductSpace ℂ (R j)]
    (target : H) (weight : J → ℝ) (state : J → H)
    (cut : ∀ j, H →ₗᵢ[ℂ] (L j ⊗[ℂ] R j))
    (a : ∀ j, Fin 2 → L j) (b : ∀ j, Fin 2 → R j)
    (x : ∀ j, L j) (y : ∀ j, R j)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (ha : ∀ j, Orthonormal ℂ (a j)) (hb : ∀ j, Orthonormal ℂ (b j))
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1)
    (htarget : ∀ j, cut j target = GHZFidelityWitness.balancedTarget (a j) (b j))
    (hstate : ∀ j, cut j (state j) = x j ⊗ₜ[ℂ] y j) :
    GHZFidelityWitness.ensembleFidelity target weight state ∉
      qdPhotonicBranchingFidelityA.interval := by
  have hbound := GHZFidelityWitness.finite_biseparable_fidelity_le L R
    target weight state cut (fun _ => fun _ : Fin 2 => GHZFidelityWitness.halfAmplitude)
    a b x y hweight hsum ha hb hx hy htarget hstate (1 / 2) (by norm_num)
    (fun _ _ => le_of_eq GHZFidelityWitness.halfAmplitude_norm_sq)
  intro hmem
  have hlo := hmem.1
  norm_num [Measurement.interval, qdPhotonicBranchingFidelityA] at hlo
  linarith

assert_pure_kernel qd_A_excludes_balanced_cut_ensemble

theorem qd_ghz_plateau_and_ceiling_matches_derived :
    QuantumDarwinism.fragmentMutualInfo
        QuantumDarwinism.broadcastQubitSetup {0} /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 1 ∧
    QuantumDarwinism.fragmentMutualInfo
        QuantumDarwinism.broadcastQubitSetup Finset.univ /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 2 ∧
    qdPhotonicPointerCoherenceA.consistentWith (Set.Icc (-1 / 100) (5 / 100)) ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (-1 / 100) (5 / 100)) :=
  ⟨ghz_model_plateau_ratio_one,
   ghz_model_ceiling_ratio_two,
   qd_photonic_pointer_coherence_suppressed.1,
   qd_photonic_pointer_coherence_suppressed.2.1⟩

theorem qd_settingA_schmidt_witness_matches_derived :
    ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 = 1 / 2 ∧
    (1 / 2 : ℝ) ∉ qdPhotonicBranchingFidelityA.interval ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨GHZFidelityWitness.halfAmplitude_norm_sq, ?_,
    qdPhotonicObjectivityTestA_consistent, qdPhotonicObjectivityTestB_consistent⟩
  simp only [Measurement.interval, Set.mem_Icc, qdPhotonicBranchingFidelityA]
  intro h
  have hlo := h.1
  norm_num at hlo

theorem qd_w5_broadcast_redundancy_and_einselection_matches_derived :
    QuantumDarwinism.redundancy QuantumDarwinism.broadcastQubitSetup (1 / 2) = 2 ∧
    QuantumDarwinism.minSufficientFraction
      QuantumDarwinism.broadcastQubitSetup (1 / 2) = 1 / 2 ∧
    (∀ F : Finset (Fin 2), F ≠ ∅ → F ≠ Finset.univ →
      QuantumDarwinism.fragmentMutualInfo
        QuantumDarwinism.broadcastQubitSetup F =
        QuantumDarwinism.broadcastQubitSetup.system_entropy) ∧
    (qdPhotonicPointerCoherenceA.value : ℝ) ∈ qdPhotonicPointerCoherenceA.interval ∧
    (qdPhotonicPointerCoherenceB.value : ℝ) ∈ qdPhotonicPointerCoherenceB.interval ∧
    qdPhotonicPointerCoherenceA.value + qdPhotonicPointerCoherenceA.uncertainty <
      qdPhotonicBranchingFidelityB.value - qdPhotonicBranchingFidelityB.uncertainty ∧
    qdPhotonicPointerCoherenceB.value + qdPhotonicPointerCoherenceB.uncertainty <
      qdPhotonicBranchingFidelityB.value - qdPhotonicBranchingFidelityB.uncertainty := by
  refine ⟨QuantumDarwinism.broadcastQubit_redundancy,
          QuantumDarwinism.broadcastQubit_minSufficientFraction,
          QuantumDarwinism.broadcastQubit_mutualInfo_of_ne,
          ?_, ?_,
          by norm_num [qdPhotonicPointerCoherenceA, qdPhotonicBranchingFidelityB],
          by norm_num [qdPhotonicPointerCoherenceB, qdPhotonicBranchingFidelityB]⟩
  · rw [Measurement.interval, Set.mem_Icc]
    simp [qdPhotonicPointerCoherenceA]; norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [qdPhotonicPointerCoherenceB]; norm_num

theorem qd_w5_branch_mixture_and_fidelity_separation_matches_derived :
    (∀ (p : ℝ),
      let a := EuclideanSpace.basisFun (Fin 2) ℂ
      GHZFidelityWitness.ensembleFidelity
        (GHZFidelityWitness.balancedTarget a a) ![p, 1 - p]
        (fun i : Fin 2 => a i ⊗ₜ[ℂ] a i) = 1 / 2) ∧
    ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 = 1 / 2 ∧
    ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ∉
      qdPhotonicBranchingFidelityA.interval ∧
    ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ∉
      qdPhotonicBranchingFidelityB.interval ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := QDPhotonicObjectivityTestA) ∧
    (qdPhotonicBranchingFidelityB.value : ℝ) ∈
      TestablePrediction.theoreticalBound (alpha := QDPhotonicObjectivityTestB) ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) ∈
      qdPhotonicBranchingFidelityA.interval ∧
    (qdPhotonicBranchingFidelityB.value : ℝ) ∈
      qdPhotonicBranchingFidelityB.interval := by
  have hhalf : ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 = 1 / 2 :=
    GHZFidelityWitness.halfAmplitude_norm_sq
  refine ⟨?_, hhalf, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    exact GHZFidelityWitness.balanced_branch_mixture_saturates
      (EuclideanSpace.basisFun (Fin 2) ℂ) (EuclideanSpace.basisFun (Fin 2) ℂ)
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal p
  · rw [hhalf]
    exact qd_settingA_schmidt_witness_matches_derived.2.1
  · rw [hhalf, Measurement.interval, Set.mem_Icc]
    simp only [qdPhotonicBranchingFidelityB]
    intro h
    push_cast at h
    linarith [h.1]
  · change (qdPhotonicBranchingFidelityA.value : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    simp only [qdPhotonicBranchingFidelityA]
    push_cast; constructor <;> norm_num
  · change (qdPhotonicBranchingFidelityB.value : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    simp only [qdPhotonicBranchingFidelityB]
    push_cast; constructor <;> norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [qdPhotonicBranchingFidelityA]; norm_num
  · rw [Measurement.interval, Set.mem_Icc]
    simp [qdPhotonicBranchingFidelityB]; norm_num

theorem qd_w4_objectivity_bound_and_strong_qd_witness_matches_derived :
    QuantumDarwinism.redundancy QuantumDarwinism.broadcastQubitSetup (1 / 2) *
      ((1 - 1 / 2) * QuantumDarwinism.broadcastQubitSetup.system_entropy) =
      QuantumDarwinism.broadcastQubitSetup.system_entropy ∧
    QuantumDarwinism.redundancy QuantumDarwinism.broadcastQubitSetup (1 / 2) *
      ((1 - 1 / 2) * QuantumDarwinism.broadcastQubitSetup.system_entropy) ≤
      2 * (2 : ℝ) * QuantumDarwinism.vonNeumannEntropy QuantumDarwinism.mixedQubit ∧
    QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup ∅ = 0 ∧
    (∀ k : Fin 2,
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {k} ≥
        (1 - 1 / 2) * QuantumDarwinism.broadcastQubitSetup.system_entropy) ∧
    qdPhotonicPointerCoherenceA.disjointFrom qdPhotonicPointerCoherenceB ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, QuantumDarwinism.broadcastQubit_objectivity_bound,
    QuantumDarwinism.broadcastQubit_I_empty,
    QuantumDarwinism.broadcastQubit_singleton_meets_half,
    qd_photonic_pointer_coherence_suppressed.2.2,
    qdPhotonicObjectivityTestA_consistent,
    qdPhotonicObjectivityTestB_consistent⟩
  rw [QuantumDarwinism.broadcastQubit_redundancy]
  ring

theorem qd_w4_unbalanced_and_nonorthogonal_schmidt_controls_matches_derived :
    (let a := EuclideanSpace.basisFun (Fin 2) ℂ
     GHZFidelityWitness.pureFidelity
       (GHZFidelityWitness.balancedTarget a a)
       (GHZFidelityWitness.balancedTarget a a) = 1 ∧
     ¬ ∃ (x y : EuclideanSpace ℂ (Fin 2)),
       ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ GHZFidelityWitness.balancedTarget a a = x ⊗ₜ[ℂ] y) ∧
    (let a := EuclideanSpace.basisFun (Fin 2) ℂ
     let s : Fin 2 → ℂ := ![(Real.sqrt (3 / 4 : ℝ) : ℂ), (1 / 2 : ℂ)]
     ‖GHZFidelityWitness.schmidtState s a a‖ = 1 ∧
     GHZFidelityWitness.pureFidelity
       (GHZFidelityWitness.schmidtState s a a) (a 0 ⊗ₜ[ℂ] a 0) = 3 / 4) ∧
    (qdPhotonicBranchingFidelityB.value : ℝ) + qdPhotonicBranchingFidelityB.uncertainty <
      3 / 4 ∧
    (3 / 4 : ℝ) <
      (qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty ∧
    qdPhotonicBranchingFidelityB.disjointFrom qdPhotonicBranchingFidelityA := by
  refine ⟨GHZFidelityWitness.balanced_target_not_product _ _
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal,
    GHZFidelityWitness.unbalanced_product_control _ _
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal,
    by norm_num [qdPhotonicBranchingFidelityB],
    by norm_num [qdPhotonicBranchingFidelityA], ?_⟩
  apply Measurement.disjointFrom_of_upper_lt_lower
  simp [qdPhotonicBranchingFidelityB, qdPhotonicBranchingFidelityA]
  norm_num

theorem qd_w15_settingA_biseparable_excess_and_coherence_gap_matches_derived :
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      357 / 1000 ≤ a - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ∧
      a - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ≤ 361 / 1000) ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        3 / 20 ≤ a - b ∧ a - b ≤ 41 / 250) ∧
    (∀ cA ∈ qdPhotonicPointerCoherenceA.interval,
      ∀ cB ∈ qdPhotonicPointerCoherenceB.interval,
        9 / 1000 ≤ cB - cA ∧ cB - cA ≤ 29 / 1000) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    rw [Measurement.interval, Set.mem_Icc] at ha
    simp only [qdPhotonicBranchingFidelityA] at ha
    push_cast at ha
    rw [GHZFidelityWitness.halfAmplitude_norm_sq]
    constructor <;> linarith [ha.1, ha.2]
  · intro a ha b hb
    rw [Measurement.interval, Set.mem_Icc] at ha hb
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at ha hb
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · intro cA hcA cB hcB
    rw [Measurement.interval, Set.mem_Icc] at hcA hcB
    simp only [qdPhotonicPointerCoherenceA] at hcA
    simp only [qdPhotonicPointerCoherenceB] at hcB
    push_cast at hcA hcB
    constructor <;> linarith [hcA.1, hcA.2, hcB.1, hcB.2]

theorem qd_w15_ghz_full_minus_plateau_and_nonorthogonal_control_matches_derived :
    (QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup Finset.univ -
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0}) /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 1 ∧
    (let a := EuclideanSpace.basisFun (Fin 2) ℂ
     let right := ∑ i : Fin 2, GHZFidelityWitness.halfAmplitude • a i
     let target := GHZFidelityWitness.schmidtState
       (fun _ : Fin 2 => GHZFidelityWitness.halfAmplitude) (fun _ => a 0) a
     ‖a 0‖ = 1 ∧ ‖right‖ = 1 ∧ target = a 0 ⊗ₜ[ℂ] right ∧
       GHZFidelityWitness.pureFidelity target (a 0 ⊗ₜ[ℂ] right) = 1) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_,
    GHZFidelityWitness.nonorthogonal_branch_control _ _
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal
      (EuclideanSpace.basisFun (Fin 2) ℂ).orthonormal,
    qdPhotonicObjectivityTestA_consistent,
    qdPhotonicObjectivityTestB_consistent⟩
  rw [sub_div, ghz_model_ceiling_ratio_two, ghz_model_plateau_ratio_one]
  norm_num

theorem qd_w18_singleton_plateau_symmetry_and_settingB_biseparable_excess_matches_derived :
    QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} =
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1} ∧
    QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} +
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1} =
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup Finset.univ ∧
    (∀ b ∈ qdPhotonicBranchingFidelityB.interval,
      199 / 1000 ≤ b - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ∧
      b - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ≤ 207 / 1000) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) := by
  have h0 :
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} =
        QuantumDarwinism.broadcastQubitSetup.system_entropy :=
    QuantumDarwinism.broadcastQubit_mutualInfo_of_ne {0} (by decide) (by decide)
  have h1 :
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1} =
        QuantumDarwinism.broadcastQubitSetup.system_entropy :=
    QuantumDarwinism.broadcastQubit_mutualInfo_of_ne {1} (by decide) (by decide)
  refine ⟨by rw [h0, h1], ?_, ?_, ?_⟩
  · rw [h0, h1, QuantumDarwinism.broadcastQubit_full_env_ceiling]
    ring
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at hb
    rw [GHZFidelityWitness.halfAmplitude_norm_sq]
    constructor <;> linarith [hb.1, hb.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_w18_settingA_headroom_and_pointer_coherence_tight_enclosures_matches_derived :
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      139 / 1000 ≤ 1 - a ∧
      1 - a ≤ 143 / 1000 ∧
      (1 - a) + (a - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) =
        ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) +
      (qdPhotonicBranchingFidelityB.value : ℝ)) / 2 = 781 / 1000 ∧
    qdPhotonicPointerCoherenceA.consistentWith (Set.Icc (-3 / 1000 : ℝ) (5 / 1000)) ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (14 / 1000 : ℝ) (26 / 1000)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    rw [Measurement.interval, Set.mem_Icc] at ha
    simp only [qdPhotonicBranchingFidelityA] at ha
    push_cast at ha
    rw [GHZFidelityWitness.halfAmplitude_norm_sq]
    refine ⟨by linarith [ha.2], by linarith [ha.1], by ring⟩
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceB]

theorem qd_w22_broadcast_plateau_double_and_settingB_headroom_matches_derived :
    2 * QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} =
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup Finset.univ ∧
    (QuantumDarwinism.redundancy QuantumDarwinism.broadcastQubitSetup (1 / 2) : ℝ) *
      QuantumDarwinism.minSufficientFraction QuantumDarwinism.broadcastQubitSetup (1 / 2) = 1 ∧
    (∀ b ∈ qdPhotonicBranchingFidelityB.interval,
      293 / 1000 ≤ 1 - b ∧
      1 - b ≤ 301 / 1000 ∧
      (1 - b) + (b - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) =
        ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [QuantumDarwinism.broadcastQubit_plateau, QuantumDarwinism.broadcastQubit_full_env_ceiling]
  · rw [QuantumDarwinism.broadcastQubit_redundancy,
        QuantumDarwinism.broadcastQubit_minSufficientFraction]
    norm_num
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at hb
    rw [GHZFidelityWitness.halfAmplitude_norm_sq]
    refine ⟨by linarith [hb.2], by linarith [hb.1], by ring⟩
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_w22_fidelity_coherence_tradeoff_and_interval_sums_matches_derived :
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        1556 / 1000 ≤ a + b ∧
        a + b ≤ 1568 / 1000 ∧
        (a - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) -
          (b - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) = a - b) ∧
    (∀ cA ∈ qdPhotonicPointerCoherenceA.interval,
      ∀ cB ∈ qdPhotonicPointerCoherenceB.interval,
        11 / 1000 ≤ cA + cB ∧ cA + cB ≤ 31 / 1000) ∧
    qdPhotonicPointerCoherenceA.consistentWith (Set.Icc (-3 / 1000 : ℝ) (5 / 1000)) ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (14 / 1000 : ℝ) (26 / 1000)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [Measurement.interval, Set.mem_Icc] at ha hb
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at ha hb
    refine ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2], by ring⟩
  · intro cA hcA cB hcB
    rw [Measurement.interval, Set.mem_Icc] at hcA hcB
    simp only [qdPhotonicPointerCoherenceA] at hcA
    simp only [qdPhotonicPointerCoherenceB] at hcB
    push_cast at hcA hcB
    constructor <;> linarith [hcA.1, hcA.2, hcB.1, hcB.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceB]

theorem qd_w26_second_fragment_discord_and_unbalanced_excess_matches_derived :
    (QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup Finset.univ -
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1}) /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 1 ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      107 / 1000 ≤ a - 3 / 4 ∧ a - 3 / 4 ≤ 111 / 1000) ∧
    (∀ b ∈ qdPhotonicBranchingFidelityB.interval,
      43 / 1000 ≤ 3 / 4 - b ∧ 3 / 4 - b ≤ 51 / 1000) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have h01 :
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1} =
        QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} :=
    qd_w18_singleton_plateau_symmetry_and_settingB_biseparable_excess_matches_derived.1.symm
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [h01, sub_div, ghz_model_ceiling_ratio_two, ghz_model_plateau_ratio_one]
    norm_num
  · intro a ha
    rw [Measurement.interval, Set.mem_Icc] at ha
    simp only [qdPhotonicBranchingFidelityA] at ha
    push_cast at ha
    constructor <;> linarith [ha.1, ha.2]
  · intro b hb
    rw [Measurement.interval, Set.mem_Icc] at hb
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at hb
    constructor <;> linarith [hb.1, hb.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_w26_joint_headroom_sum_and_fidelity_coherence_difference_matches_derived :
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        432 / 1000 ≤ (1 - a) + (1 - b) ∧
        (1 - a) + (1 - b) ≤ 444 / 1000 ∧
        (1 - b) - (1 - a) = a - b) ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ cA ∈ qdPhotonicPointerCoherenceA.interval,
        852 / 1000 ≤ a - cA ∧ a - cA ≤ 864 / 1000) ∧
    (∀ b ∈ qdPhotonicBranchingFidelityB.interval,
      ∀ cB ∈ qdPhotonicPointerCoherenceB.interval,
        673 / 1000 ≤ b - cB ∧ b - cB ≤ 693 / 1000) ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · intro a ha b hb
    rw [Measurement.interval, Set.mem_Icc] at ha hb
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at ha hb
    refine ⟨by linarith [ha.2, hb.2], by linarith [ha.1, hb.1], by ring⟩
  · intro a ha cA hcA
    rw [Measurement.interval, Set.mem_Icc] at ha hcA
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicPointerCoherenceA] at hcA
    push_cast at ha hcA
    constructor <;> linarith [ha.1, ha.2, hcA.1, hcA.2]
  · intro b hb cB hcB
    rw [Measurement.interval, Set.mem_Icc] at hb hcB
    simp only [qdPhotonicBranchingFidelityB] at hb
    simp only [qdPhotonicPointerCoherenceB] at hcB
    push_cast at hb hcB
    constructor <;> linarith [hb.1, hb.2, hcB.1, hcB.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_w30_singleton_plateau_mean_and_midpoint_biseparable_excess_matches_derived :
    (QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} +
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1}) / 2 =
      QuantumDarwinism.broadcastQubitSetup.system_entropy ∧
    QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup Finset.univ -
      (QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} +
        QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {1}) = 0 ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        278 / 1000 ≤ (a + b) / 2 - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ∧
        (a + b) / 2 - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2 ≤ 284 / 1000) ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have h01 := qd_w18_singleton_plateau_symmetry_and_settingB_biseparable_excess_matches_derived.1
  have hsum := qd_w18_singleton_plateau_symmetry_and_settingB_biseparable_excess_matches_derived.2.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [← h01, QuantumDarwinism.broadcastQubit_plateau]
    ring
  · linarith [hsum]
  · intro a ha b hb
    rw [Measurement.interval, Set.mem_Icc] at ha hb
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at ha hb
    rw [GHZFidelityWitness.halfAmplitude_norm_sq]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_w30_fidelity_plus_coherence_intervals_and_unbalanced_sum_matches_derived :
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ cA ∈ qdPhotonicPointerCoherenceA.interval,
        854 / 1000 ≤ a + cA ∧ a + cA ≤ 866 / 1000) ∧
    (∀ b ∈ qdPhotonicBranchingFidelityB.interval,
      ∀ cB ∈ qdPhotonicPointerCoherenceB.interval,
        713 / 1000 ≤ b + cB ∧ b + cB ≤ 733 / 1000) ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        56 / 1000 ≤ (a - 3 / 4) + (b - 3 / 4) ∧
        (a - 3 / 4) + (b - 3 / 4) ≤ 68 / 1000) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · intro a ha cA hcA
    rw [Measurement.interval, Set.mem_Icc] at ha hcA
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicPointerCoherenceA] at hcA
    push_cast at ha hcA
    constructor <;> linarith [ha.1, ha.2, hcA.1, hcA.2]
  · intro b hb cB hcB
    rw [Measurement.interval, Set.mem_Icc] at hb hcB
    simp only [qdPhotonicBranchingFidelityB] at hb
    simp only [qdPhotonicPointerCoherenceB] at hcB
    push_cast at hb hcB
    constructor <;> linarith [hb.1, hb.2, hcB.1, hcB.2]
  · intro a ha b hb
    rw [Measurement.interval, Set.mem_Icc] at ha hb
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at ha hb
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_w34_plateau_ceiling_matches_derived :
    (QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup {0} +
      QuantumDarwinism.fragmentMutualInfo QuantumDarwinism.broadcastQubitSetup Finset.univ) /
      QuantumDarwinism.broadcastQubitSetup.system_entropy = 3 ∧
    (QuantumDarwinism.redundancy QuantumDarwinism.broadcastQubitSetup (1 / 2) : ℝ) *
      QuantumDarwinism.minSufficientFraction QuantumDarwinism.broadcastQubitSetup (1 / 2) = 1 ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        556 / 1000 ≤
          (a - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) +
            (b - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) ∧
        (a - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) +
          (b - ‖GHZFidelityWitness.halfAmplitude‖ ^ 2) ≤ 568 / 1000) ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [add_div, ghz_model_plateau_ratio_one, ghz_model_ceiling_ratio_two]
    norm_num
  · rw [QuantumDarwinism.broadcastQubit_redundancy,
        QuantumDarwinism.broadcastQubit_minSufficientFraction]
    norm_num
  · intro a ha b hb
    rw [Measurement.interval, Set.mem_Icc] at ha hb
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    push_cast at ha hb
    rw [GHZFidelityWitness.halfAmplitude_norm_sq]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_w34_coherence_spans_matches_derived :
    (∀ cA ∈ qdPhotonicPointerCoherenceA.interval,
      ∀ cB ∈ qdPhotonicPointerCoherenceB.interval,
        9 / 1000 ≤ cB - cA ∧ cB - cA ≤ 29 / 1000) ∧
    (∀ a ∈ qdPhotonicBranchingFidelityA.interval,
      ∀ b ∈ qdPhotonicBranchingFidelityB.interval,
        ∀ cA ∈ qdPhotonicPointerCoherenceA.interval,
          ∀ cB ∈ qdPhotonicPointerCoherenceB.interval,
            159 / 1000 ≤ (a - cA) - (b - cB) ∧
            (a - cA) - (b - cB) ≤ 191 / 1000) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · intro cA hcA cB hcB
    rw [Measurement.interval, Set.mem_Icc] at hcA hcB
    simp only [qdPhotonicPointerCoherenceA] at hcA
    simp only [qdPhotonicPointerCoherenceB] at hcB
    push_cast at hcA hcB
    constructor <;> linarith [hcA.1, hcA.2, hcB.1, hcB.2]
  · intro a ha b hb cA hcA cB hcB
    rw [Measurement.interval, Set.mem_Icc] at ha hb hcA hcB
    simp only [qdPhotonicBranchingFidelityA] at ha
    simp only [qdPhotonicBranchingFidelityB] at hb
    simp only [qdPhotonicPointerCoherenceA] at hcA
    simp only [qdPhotonicPointerCoherenceB] at hcB
    push_cast at ha hb hcA hcB
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, hcA.1, hcA.2, hcB.1, hcB.2]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

example :
    QuantumDarwinism.redundancy QuantumDarwinism.broadcastQubitSetup (1 / 2) = 2 :=
  qd_w5_broadcast_redundancy_and_einselection_matches_derived.1

assert_pure_kernel qd_ghz_plateau_and_ceiling_matches_derived
assert_pure_kernel qd_settingA_schmidt_witness_matches_derived
assert_pure_kernel qd_w5_broadcast_redundancy_and_einselection_matches_derived
assert_pure_kernel qd_w5_branch_mixture_and_fidelity_separation_matches_derived
assert_pure_kernel qd_w4_objectivity_bound_and_strong_qd_witness_matches_derived
assert_pure_kernel qd_w4_unbalanced_and_nonorthogonal_schmidt_controls_matches_derived
assert_pure_kernel qd_w15_settingA_biseparable_excess_and_coherence_gap_matches_derived
assert_pure_kernel qd_w15_ghz_full_minus_plateau_and_nonorthogonal_control_matches_derived
assert_pure_kernel qd_w18_singleton_plateau_symmetry_and_settingB_biseparable_excess_matches_derived
assert_pure_kernel qd_w18_settingA_headroom_and_pointer_coherence_tight_enclosures_matches_derived
assert_pure_kernel qd_w22_broadcast_plateau_double_and_settingB_headroom_matches_derived
assert_pure_kernel qd_w22_fidelity_coherence_tradeoff_and_interval_sums_matches_derived
assert_pure_kernel qd_w26_second_fragment_discord_and_unbalanced_excess_matches_derived
assert_pure_kernel qd_w26_joint_headroom_sum_and_fidelity_coherence_difference_matches_derived
assert_pure_kernel qd_w30_singleton_plateau_mean_and_midpoint_biseparable_excess_matches_derived
assert_pure_kernel qd_w30_fidelity_plus_coherence_intervals_and_unbalanced_sum_matches_derived
assert_pure_kernel qd_w34_plateau_ceiling_matches_derived
assert_pure_kernel qd_w34_coherence_spans_matches_derived

theorem sbs_dephasingGap_mem_qdPhotonicPointerCoherenceA
    {ι a b c : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c] [DecidableEq c]
    (p : ProbDistribution ι)
    (ρ : MState (ι × (a × b × c)))
    (h : QuantumDarwinism.SpectrumBroadcastDiagonalCriterion.FixedPointerSBS3 p ρ) :
    QuantumDarwinism.SpectrumBroadcastPointerDephasing.dephasingGap ρ / Real.log 2 ∈
      qdPhotonicPointerCoherenceA.interval := by
  have hfix := QuantumDarwinism.SpectrumBroadcastPointerDephasing.sbs_fixed_by_dephase p ρ h
  have hzero : QuantumDarwinism.SpectrumBroadcastPointerDephasing.dephasingGap ρ = 0 :=
    (QuantumDarwinism.SpectrumBroadcastPointerDephasing.dephasingGap_zero_iff ρ).mpr hfix.symm
  rw [hzero, zero_div]
  simp only [Measurement.interval, qdPhotonicPointerCoherenceA, Set.mem_Icc]
  norm_num

private lemma coherent_binEntropy_bits_ge :
    (288 / 625 : ℝ) ≤ Real.binEntropy (9 / 25) / Real.log 2 := by
  have hlog_a : (16 / 25 : ℝ) ≤ Real.log ((9 / 25 : ℝ)⁻¹) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 25)
    rw [Real.log_inv]
    linarith
  have hlog_b : (9 / 25 : ℝ) ≤ Real.log ((16 / 25 : ℝ)⁻¹) := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16 / 25)
    rw [Real.log_inv]
    linarith
  have hbin_ge : (288 / 625 : ℝ) ≤ Real.binEntropy (9 / 25) := by
    rw [Real.binEntropy, show (1 : ℝ) - 9 / 25 = 16 / 25 by norm_num]
    nlinarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [le_div_iff₀ hlog2_pos]
  nlinarith

theorem coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceA :
    QuantumDarwinism.SpectrumBroadcastPointerDephasing.dephasingGap
        QuantumDarwinism.SpectrumBroadcastPointerDephasing.coherentDensity / Real.log 2 ∉
      qdPhotonicPointerCoherenceA.interval := by
  rw [QuantumDarwinism.SpectrumBroadcastPointerDephasing.coherent_gap]
  intro hmem
  have hhi := hmem.2
  simp only [qdPhotonicPointerCoherenceA] at hhi
  push_cast at hhi
  linarith [coherent_binEntropy_bits_ge]

theorem coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceB :
    QuantumDarwinism.SpectrumBroadcastPointerDephasing.dephasingGap
        QuantumDarwinism.SpectrumBroadcastPointerDephasing.coherentDensity / Real.log 2 ∉
      qdPhotonicPointerCoherenceB.interval := by
  rw [QuantumDarwinism.SpectrumBroadcastPointerDephasing.coherent_gap]
  intro hmem
  have hhi := hmem.2
  simp only [qdPhotonicPointerCoherenceB] at hhi
  push_cast at hhi
  linarith [coherent_binEntropy_bits_ge]

assert_pure_kernel qdPhotonicPointerCoherenceATest_consistent
assert_pure_kernel qdPhotonicPointerCoherenceBTest_consistent
assert_pure_kernel sbs_dephasingGap_mem_qdPhotonicPointerCoherenceA
assert_pure_kernel coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceA
assert_pure_kernel coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceB

end PhysProof

namespace PhysProof
assert_no_sorry qd_photonic_pointer_coherence_suppressed
assert_no_sorry qdPhotonicObjectivityTestA_consistent
assert_no_sorry qdPhotonicObjectivityTestB_consistent
assert_no_sorry qdPhotonicPointerCoherenceATest_consistent
assert_no_sorry qdPhotonicPointerCoherenceBTest_consistent
assert_no_sorry sbs_dephasingGap_mem_qdPhotonicPointerCoherenceA
assert_no_sorry coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceA
assert_no_sorry coherent_dephasingGap_bits_not_mem_qdPhotonicPointerCoherenceB
assert_no_sorry qd_photonic_falsifies_biseparability
assert_no_sorry ghz_model_plateau_ratio_one
assert_no_sorry ghz_model_ceiling_ratio_two
end PhysProof
