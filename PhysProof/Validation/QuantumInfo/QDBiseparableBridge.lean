import PhysProof.Physics.Quantum.BranchingStateCuts
import PhysProof.Validation.QuantumInfo.QDBranchingBBridge

/-! QD setting B — sharp all-cut biseparable ceiling — Computes a common fidelity ceiling for the actual six-qubit B target across all nontrivial physical cuts. -/

set_option linter.style.longLine false

open scoped BigOperators TensorProduct

namespace PhysProof.Validation.QDBiseparableBridge

open GHZBipartitionMap BranchingStateCuts QDBranchingBBridge

noncomputable def halfAngles (i : Fin 6) : ℝ :=
  if i = 4 then angle5 else if i = 5 then angle6 else Real.pi / 2

theorem system_overlap_zero : Real.cos (halfAngles 0) = 0 := by
  norm_num [halfAngles, Fin.ext_iff]

theorem local_overlap_bounds (i : Fin 6) :
    0 ≤ Real.cos (halfAngles i) ∧ Real.cos (halfAngles i) ≤ Real.cos angle5 := by
  have h5 := overlap5_domain
  have h6nonneg : 0 ≤ Real.cos angle6 := Real.cos_nonneg_of_mem_Icc (by
    unfold angle6
    constructor <;> linarith [Real.pi_pos])
  have h65 : Real.cos angle6 ≤ Real.cos angle5 := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi
    · unfold angle5
      positivity
    · unfold angle6
      linarith [Real.pi_pos]
    · unfold angle5 angle6
      linarith [Real.pi_pos]
  fin_cases i <;> norm_num [halfAngles, Fin.ext_iff] <;> first | exact h5.1 | exact ⟨h6nonneg, h65⟩

theorem rotatedProduct_halfAngles : rotatedProduct halfAngles =
    ((Real.cos angle5 : ℂ) * (Real.cos angle6 : ℂ)) •
      EuclideanSpace.basisFun (Fin 6 → Bool) ℂ (excitedAssignment false false) +
    ((Real.cos angle5 : ℂ) * (Real.sin angle6 : ℂ)) •
      EuclideanSpace.basisFun (Fin 6 → Bool) ℂ (excitedAssignment false true) +
    ((Real.sin angle5 : ℂ) * (Real.cos angle6 : ℂ)) •
      EuclideanSpace.basisFun (Fin 6 → Bool) ℂ (excitedAssignment true false) +
    ((Real.sin angle5 : ℂ) * (Real.sin angle6 : ℂ)) •
      EuclideanSpace.basisFun (Fin 6 → Bool) ℂ (excitedAssignment true true) := by
  classical
  ext z : 1
  simp only [rotatedProduct, productVector, EuclideanSpace.basisFun_apply,
    PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  simp only [Fin.prod_univ_succ]
  simp only [funext_iff, Fin.forall_fin_succ]
  norm_num [halfAngles, localRotation, excitedAssignment, Fin.ext_iff]
  by_cases h0 : z 0 = true <;> simp [h0]
  by_cases h1 : z 1 = true <;> simp [h1]
  by_cases h2 : z 2 = true <;> simp [h2]
  by_cases h3 : z 3 = true <;> simp [h3]
  cases z 4 <;> cases z 5 <;> simp

theorem branchingVector_eq_targetB : branchingVector halfAngles = targetB := by
  rw [branchingVector, rotatedProduct_halfAngles]
  simp only [zeroVector, targetB]
  module

theorem targetB_all_cut_product_bound (S : NontrivialCut 6)
    (x : LeftSpace S.val) (y : RightSpace S.val) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity targetB (cutProduct S.val x y) ≤ cutCeiling := by
  rw [← branchingVector_eq_targetB, ← cutCeiling_eq]
  exact all_cut_product_fidelity_le halfAngles 0 (Real.cos angle5) system_overlap_zero
    (fun i => (local_overlap_bounds i).1) (fun i => (local_overlap_bounds i).2)
    overlap5_domain.2 S x y hx hy

theorem targetB_biseparable_bound {J : Type*} [Fintype J]
    (cuts : J → NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, LeftSpace (cuts j).val) (y : ∀ j, RightSpace (cuts j).val)
    (hw : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity targetB weight
      (fun j => cutProduct (cuts j).val (x j) (y j)) ≤ cutCeiling := by
  rw [← branchingVector_eq_targetB, ← cutCeiling_eq]
  exact all_cut_mixture_fidelity_le halfAngles 0 (Real.cos angle5) system_overlap_zero
    (fun i => (local_overlap_bounds i).1) (fun i => (local_overlap_bounds i).2)
    overlap5_domain.2 cuts weight x y hw hsum hx hy

theorem all_cut_ceiling_attained :
    ∃ (S : NontrivialCut 6) (x : LeftSpace S.val) (y : RightSpace S.val),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      GHZFidelityWitness.pureFidelity targetB (cutProduct S.val x y) = cutCeiling := by
  exact ⟨⟨photon5Cut, photon5Cut_nontrivial⟩, productLeft, productRight 0,
    productLeft_norm, productRight_norm 0, attaining_product_fidelity⟩

theorem zero_product_fidelity :
    GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) = 1 / 2 := by
  have hz : inner ℂ (zeroVector (Fin 6)) (rotatedProduct halfAngles) = 0 := by
    rw [zero_rotated_inner]
    change (overlap halfAngles : ℂ) = 0
    rw [overlap_eq_zero halfAngles 0 system_overlap_zero]
    norm_num
  have hr : inner ℂ (rotatedProduct halfAngles) (zeroVector (Fin 6)) = 0 := by
    rw [← inner_conj_symm, hz]
    simp
  rw [← branchingVector_eq_targetB]
  simp only [GHZFidelityWitness.pureFidelity, branchingVector, inner_smul_left,
    inner_add_left, inner_self_eq_norm_sq_to_K, zeroVector_norm, hr]
  norm_num [norm_inv, norm_star, abs_of_nonneg (Real.sqrt_nonneg 2),
    inv_pow, Real.sq_sqrt]

def mixedCuts : Fin 2 → NontrivialCut 6 :=
  ![⟨photon5Cut, photon5Cut_nontrivial⟩, ⟨{0}, by exact ⟨by simp, ⟨1, by decide⟩⟩⟩]

noncomputable def mixedLeft : (i : Fin 2) → LeftSpace (mixedCuts i).val :=
  Fin.cases productLeft (Fin.cases (zeroVector _) (fun i => Fin.elim0 i))

noncomputable def mixedRight : (i : Fin 2) → RightSpace (mixedCuts i).val :=
  Fin.cases (productRight 0) (Fin.cases (zeroVector _) (fun i => Fin.elim0 i))

noncomputable def mixedState (i : Fin 2) : Register 6 :=
  cutProduct (mixedCuts i).val (mixedLeft i) (mixedRight i)

theorem mixedCuts_distinct : (mixedCuts 0).val ≠ (mixedCuts 1).val := by decide

theorem mixed_factors_normalized (i : Fin 2) : ‖mixedLeft i‖ = 1 ∧ ‖mixedRight i‖ = 1 := by
  fin_cases i
  · exact ⟨productLeft_norm, productRight_norm 0⟩
  · exact ⟨zeroVector_norm, zeroVector_norm⟩

theorem mixedState_zero : mixedState 0 = productState 0 := rfl

theorem mixedState_one : mixedState 1 = zeroVector (Fin 6) := by
  change cutProduct ({0} : Finset (Fin 6)) (zeroVector _) (zeroVector _) = _
  exact cutProduct_branch _ 0

theorem heterogeneous_mixture_control :
    (mixedCuts 0).val ≠ (mixedCuts 1).val ∧
    (∀ i, ‖mixedLeft i‖ = 1 ∧ ‖mixedRight i‖ = 1) ∧
    (∀ _i : Fin 2, (0 : ℝ) < 1 / 2) ∧ (∑ _i : Fin 2, (1 : ℝ) / 2) = 1 ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2)
      mixedState = (9 + Real.sqrt 5) / 16 ∧
    (9 + Real.sqrt 5) / 16 ∈ qdPhotonicBranchingFidelityB.interval := by
  refine ⟨mixedCuts_distinct, mixed_factors_normalized, by norm_num, by norm_num, ?_, ?_⟩
  · unfold GHZFidelityWitness.ensembleFidelity
    rw [Fin.sum_univ_two, mixedState_zero, mixedState_one, attaining_product_fidelity,
      zero_product_fidelity]
    unfold cutCeiling
    ring
  · norm_num [Measurement.interval, qdPhotonicBranchingFidelityB]
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    constructor <;> nlinarith [Real.sqrt_nonneg 5]

theorem targetB_not_product (S : NontrivialCut 6) :
    ¬ ∃ (x : LeftSpace S.val) (y : RightSpace S.val),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ targetB = cutProduct S.val x y := by
  rintro ⟨x, y, hx, hy, heq⟩
  have hb := targetB_all_cut_product_bound S x y hx hy
  rw [← heq, ideal_target_above_cut_ceiling.1] at hb
  exact (not_le_of_gt ideal_target_above_cut_ceiling.2) hb

theorem empty_rotated_branch :
    rotatedProduct (fun i : {i : Fin 6 // i ∈ (∅ : Finset (Fin 6))} => halfAngles i) =
      zeroVector {i : Fin 6 // i ∈ (∅ : Finset (Fin 6))} := by
  classical
  ext z : 1
  have hz : z = fun _ => false := by
    funext i
    exact False.elim (Finset.notMem_empty i.val i.property)
  subst z
  simp [rotatedProduct, productVector, zeroVector, EuclideanSpace.basisFun_apply]

theorem empty_cut_control :
    ∃ (x : LeftSpace (∅ : Finset (Fin 6))) (y : RightSpace (∅ : Finset (Fin 6))),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ targetB = cutProduct ∅ x y ∧
      GHZFidelityWitness.pureFidelity targetB (cutProduct ∅ x y) = 1 := by
  let x := zeroVector {i : Fin 6 // i ∈ (∅ : Finset (Fin 6))}
  let y := (Real.sqrt 2 : ℂ)⁻¹ •
    (zeroVector {i : Fin 6 // i ∉ (∅ : Finset (Fin 6))} +
      rotatedProduct (fun i : {i : Fin 6 // i ∉ (∅ : Finset (Fin 6))} => halfAngles i))
  have hc : cutIsometry ∅ targetB = x ⊗ₜ[ℂ] y := by
    rw [← branchingVector_eq_targetB, cut_branchingVector, empty_rotated_branch]
    simp [BranchingStateFidelity.branchTarget, x, y, TensorProduct.tmul_add,
      TensorProduct.tmul_smul]
  have hx : ‖x‖ = 1 := zeroVector_norm
  have hy : ‖y‖ = 1 := by
    have hn : ‖x ⊗ₜ[ℂ] y‖ = 1 := by rw [← hc]; simpa using targetB_norm
    simpa [TensorProduct.norm_tmul, hx] using hn
  have heq : targetB = cutProduct ∅ x y := by
    apply (cutIsometry ∅).injective
    simpa [cutProduct] using hc
  exact ⟨x, y, hx, hy, heq, by rw [← heq]; exact ideal_target_above_cut_ceiling.1⟩

example : ¬ (∅ : Finset (Fin 6)).Nonempty := by simp
example : ‖targetB‖ = 1 := targetB_norm
example : (mixedCuts 0).val ≠ (mixedCuts 1).val := mixedCuts_distinct

theorem qd_all_cut_ceiling_and_interval_matches_derived (f : ℝ)
    (hf : f ∈ qdPhotonicBranchingFidelityB.interval) :
    f < cutCeiling ∧
    ∃ (S : NontrivialCut 6) (x : LeftSpace S.val) (y : RightSpace S.val),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      GHZFidelityWitness.pureFidelity targetB (cutProduct S.val x y) = cutCeiling :=
  ⟨recorded_interval_below_product f hf, all_cut_ceiling_attained⟩

theorem qd_heterogeneous_cut_ensemble_matches_derived :
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState =
      (9 + Real.sqrt 5) / 16 ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState ∈
      qdPhotonicBranchingFidelityB.interval ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState <
      cutCeiling := by
  have hval := heterogeneous_mixture_control.2.2.2.2.1
  have hmem := heterogeneous_mixture_control.2.2.2.2.2
  refine ⟨hval, ?_, ?_⟩
  · rw [hval]
    exact hmem
  · rw [hval]
    exact recorded_interval_below_product _ hmem

theorem qd_bis_w7_branching_vector_and_zero_product_matches_derived :
    branchingVector halfAngles = targetB ∧
    Real.cos (halfAngles 0) = 0 ∧
    (∀ i : Fin 6, 0 ≤ Real.cos (halfAngles i) ∧ Real.cos (halfAngles i) ≤ Real.cos angle5) ∧
    GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) = 1 / 2 ∧
    GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) ∈
      TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB ∧
    (∀ f ∈ qdPhotonicBranchingFidelityB.interval,
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) < f ∧
      f < cutCeiling) := by
  refine ⟨branchingVector_eq_targetB, system_overlap_zero, local_overlap_bounds,
    zero_product_fidelity, ?_, ?_⟩
  · rw [zero_product_fidelity]
    change (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1
    rw [Set.mem_Icc]
    norm_num
  · intro f hf
    refine ⟨?_, recorded_interval_below_product f hf⟩
    rw [zero_product_fidelity]
    have hlo := hf.1
    norm_num [Measurement.interval, qdPhotonicBranchingFidelityB] at hlo
    linarith

theorem qd_bis_w7_nontrivial_vs_empty_cut_separation_matches_derived :
    (∀ S : NontrivialCut 6,
      ¬ ∃ (x : LeftSpace S.val) (y : RightSpace S.val),
        ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ targetB = cutProduct S.val x y) ∧
    (∀ (S : NontrivialCut 6) (x : LeftSpace S.val) (y : RightSpace S.val),
      ‖x‖ = 1 → ‖y‖ = 1 →
      GHZFidelityWitness.pureFidelity targetB (cutProduct S.val x y) ≤ cutCeiling) ∧
    (∃ (x : LeftSpace (∅ : Finset (Fin 6))) (y : RightSpace (∅ : Finset (Fin 6))),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ targetB = cutProduct ∅ x y ∧
      GHZFidelityWitness.pureFidelity targetB (cutProduct ∅ x y) = 1) ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState ∈
      TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨targetB_not_product, targetB_all_cut_product_bound, empty_cut_control, ?_,
    qdPhotonicObjectivityTestB_consistent⟩
  exact qdPhotonicObjectivityTestB_consistent
    qd_heterogeneous_cut_ensemble_matches_derived.2.1

theorem qd_bis_w4_global_branch_orthonormality_and_strong_angles_matches_derived :
    overlap halfAngles = 0 ∧
    Orthonormal ℂ ![zeroVector (Fin 6), rotatedProduct halfAngles] ∧
    Real.cos (halfAngles 0) = 0 ∧
    Real.cos (halfAngles 1) = 0 ∧
    Real.cos (halfAngles 2) = 0 ∧
    Real.cos (halfAngles 3) = 0 ∧
    (1 + Real.cos (halfAngles 4)) / 2 = cutCeiling ∧
    cutCeiling ∉ qdPhotonicBranchingFidelityB.interval ∧
    cutCeiling ∉ qdPhotonicBranchingFidelityA.interval := by
  have hov : overlap halfAngles = 0 := overlap_eq_zero halfAngles 0 system_overlap_zero
  refine ⟨hov, zero_rotated_orthonormal halfAngles hov, system_overlap_zero,
    by norm_num [halfAngles, Fin.ext_iff],
    by norm_num [halfAngles, Fin.ext_iff],
    by norm_num [halfAngles, Fin.ext_iff], ?_, ?_, ?_⟩
  · have h4 : halfAngles 4 = angle5 := by norm_num [halfAngles, Fin.ext_iff]
    rw [h4, cutCeiling_eq]
  · intro hmem
    exact (lt_irrefl cutCeiling) (recorded_interval_below_product cutCeiling hmem)
  · intro hmem
    have hhi := hmem.2
    norm_num [Measurement.interval, qdPhotonicBranchingFidelityA] at hhi
    unfold cutCeiling at hhi
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    nlinarith [Real.sqrt_nonneg 5]

theorem qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived :
    (mixedCuts 0).val ≠ (mixedCuts 1).val ∧
    GHZFidelityWitness.pureFidelity targetB (mixedState 0) = cutCeiling ∧
    GHZFidelityWitness.pureFidelity targetB (mixedState 1) = 1 / 2 ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState =
      (cutCeiling + 1 / 2) / 2 ∧
    (cutCeiling + 1 / 2) / 2 ∈ qdPhotonicBranchingFidelityB.interval ∧
    (cutCeiling + 1 / 2) / 2 <
      (qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty := by
  have hmid : (cutCeiling + 1 / 2) / 2 = (9 + Real.sqrt 5) / 16 := by
    unfold cutCeiling
    ring
  refine ⟨mixedCuts_distinct, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mixedState_zero]
    exact attaining_product_fidelity
  · rw [mixedState_one]
    exact zero_product_fidelity
  · rw [heterogeneous_mixture_control.2.2.2.2.1, hmid]
  · rw [hmid]
    exact heterogeneous_mixture_control.2.2.2.2.2
  · rw [hmid]
    have hhi := heterogeneous_mixture_control.2.2.2.2.2.2
    norm_num [Measurement.interval, qdPhotonicBranchingFidelityB] at hhi
    norm_num [qdPhotonicBranchingFidelityA]
    linarith

theorem qd_bis_w15_rotated_branch_norm_and_ceiling_midpoint_gap_matches_derived :
    ‖zeroVector (Fin 6)‖ = 1 ∧
    ‖rotatedProduct halfAngles‖ = 1 ∧
    inner ℂ (zeroVector (Fin 6)) (rotatedProduct halfAngles) = 0 ∧
    cutCeiling - (9 + Real.sqrt 5) / 16 = (1 + Real.sqrt 5) / 16 ∧
    (9 + Real.sqrt 5) / 16 - 1 / 2 = (1 + Real.sqrt 5) / 16 ∧
    cutCeiling ∈ Set.Icc (904 / 1000 : ℝ) (905 / 1000) ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) := by
  refine ⟨zeroVector_norm, rotatedProduct_norm halfAngles, ?_, ?_, ?_, ?_, ?_⟩
  · rw [zero_rotated_inner]
    change (overlap halfAngles : ℂ) = 0
    rw [overlap_eq_zero halfAngles 0 system_overlap_zero]
    norm_num
  · unfold cutCeiling
    ring
  · ring
  · rw [Set.mem_Icc]
    unfold cutCeiling
    have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
    constructor <;> nlinarith [Real.sqrt_nonneg 5]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_bis_w15_mixed_states_unit_and_pointer_coherence_matches_derived :
    ‖mixedState 0‖ = 1 ∧
    ‖mixedState 1‖ = 1 ∧
    GHZFidelityWitness.pureFidelity targetB (mixedState 0) -
      GHZFidelityWitness.pureFidelity targetB (mixedState 1) =
        (1 + Real.sqrt 5) / 8 ∧
    1 - cutCeiling = (3 - Real.sqrt 5) / 8 ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (14 / 1000 : ℝ) (26 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [mixedState_zero]
    exact productState_norm 0
  · rw [mixedState_one]
    exact zeroVector_norm
  · rw [mixedState_zero, attaining_product_fidelity, mixedState_one, zero_product_fidelity]
    unfold cutCeiling
    ring
  · unfold cutCeiling
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceB]

theorem qd_bis_w18_heterogeneous_ensemble_bounds_and_center_offset_matches_derived :
    (7 / 10 : ℝ) <
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState <
      (qdPhotonicBranchingFidelityB.value : ℝ) ∧
    (qdPhotonicBranchingFidelityB.value : ℝ) -
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 : ℝ) / 2) mixedState =
        (281 - 125 * Real.sqrt 5) / 2000 ∧
    GHZFidelityWitness.pureFidelity targetB (mixedState 0) +
      GHZFidelityWitness.pureFidelity targetB (mixedState 1) =
        (9 + Real.sqrt 5) / 8 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hval := heterogeneous_mixture_control.2.2.2.2.1
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hval]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [hval]
    norm_num [qdPhotonicBranchingFidelityB]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [hval]
    norm_num [qdPhotonicBranchingFidelityB]
    ring
  · rw [mixedState_zero, attaining_product_fidelity, mixedState_one, zero_product_fidelity]
    unfold cutCeiling
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_bis_w18_biseparable_ceiling_margin_and_setting_a_headroom_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, LeftSpace (cuts j).val)
    (y : ∀ j, RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity targetB weight
      (fun j => cutProduct (cuts j).val (x j) (y j)) ≤ cutCeiling ∧
    (3 - Real.sqrt 5) / 8 ≤
      1 - GHZFidelityWitness.ensembleFidelity targetB weight
        (fun j => cutProduct (cuts j).val (x j) (y j)) ∧
    cutCeiling - (qdPhotonicBranchingFidelityA.value : ℝ) =
      (125 * Real.sqrt 5 - 234) / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hle := targetB_biseparable_bound cuts weight x y hweight hsum hx hy
  refine ⟨hle, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · have hcomp : 1 - cutCeiling = (3 - Real.sqrt 5) / 8 := by
      unfold cutCeiling
      ring
    linarith [hle, hcomp]
  · unfold cutCeiling
    norm_num [qdPhotonicBranchingFidelityA]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_bis_w22_mixed_state_fidelity_span_and_midpoint_identity_matches_derived :
    GHZFidelityWitness.pureFidelity targetB (mixedState 0) -
      GHZFidelityWitness.pureFidelity targetB (mixedState 1) =
      (1 + Real.sqrt 5) / 8 ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState -
      GHZFidelityWitness.pureFidelity targetB (mixedState 1) =
      (1 + Real.sqrt 5) / 16 ∧
    cutCeiling -
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState =
      (1 + Real.sqrt 5) / 16 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hm0 := qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived.2.1
  have hm1 := qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived.2.2.1
  have hhet := qd_heterogeneous_cut_ensemble_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hm0, hm1]
    unfold cutCeiling
    ring
  · rw [hhet, hm1]
    ring
  · rw [hhet]
    unfold cutCeiling
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_bis_w22_all_cut_product_gap_and_zero_product_excess_matches_derived
    (S : NontrivialCut 6) (x : LeftSpace S.val) (y : RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    GHZFidelityWitness.pureFidelity targetB (cutProduct S.val x y) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) ≤
      (1 + Real.sqrt 5) / 8 ∧
    (qdPhotonicBranchingFidelityB.value : ℝ) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      203 / 1000 ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      359 / 1000 ∧
    qdPhotonicPointerCoherenceB.consistentWith (Set.Icc (14 / 1000 : ℝ) (26 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hcut := targetB_all_cut_product_bound S x y hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [zero_product_fidelity]
    have hceil : cutCeiling - 1 / 2 = (1 + Real.sqrt 5) / 8 := by
      unfold cutCeiling
      ring
    linarith [hcut, hceil]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityB]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicPointerCoherenceB]

theorem qd_bis_w26_mixed_state_unit_deficits_and_sum_matches_derived :
    1 - GHZFidelityWitness.pureFidelity targetB (mixedState 0) =
      (3 - Real.sqrt 5) / 8 ∧
    1 - GHZFidelityWitness.pureFidelity targetB (mixedState 1) = 1 / 2 ∧
    (1 - GHZFidelityWitness.pureFidelity targetB (mixedState 0)) +
      (1 - GHZFidelityWitness.pureFidelity targetB (mixedState 1)) =
      (7 - Real.sqrt 5) / 8 ∧
    1 - GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState =
      (7 - Real.sqrt 5) / 16 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hm0 := qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived.2.1
  have hm1 := qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived.2.2.1
  have hhet := qd_heterogeneous_cut_ensemble_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hm0]
    unfold cutCeiling
    ring
  · rw [hm1]
    ring
  · rw [hm0, hm1]
    unfold cutCeiling
    ring
  · rw [hhet]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_bis_w26_biseparable_ensemble_zero_product_excess_and_setting_a_gap_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, LeftSpace (cuts j).val)
    (y : ∀ j, RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    GHZFidelityWitness.ensembleFidelity targetB weight
      (fun j => cutProduct (cuts j).val (x j) (y j)) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) ≤
      (1 + Real.sqrt 5) / 8 ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) +
      (qdPhotonicBranchingFidelityB.value : ℝ)) / 2 -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      281 / 1000 ∧
    (qdPhotonicBranchingFidelityA.value : ℝ) -
      (qdPhotonicBranchingFidelityB.value : ℝ) =
      156 / 1000 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hle := targetB_biseparable_bound cuts weight x y hweight hsum hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [zero_product_fidelity]
    have hceil : cutCeiling - 1 / 2 = (1 + Real.sqrt 5) / 8 := by
      unfold cutCeiling
      ring
    linarith [hle, hceil]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
  · norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_bis_w30_heterogeneous_ensemble_vs_setting_a_and_midpoint_offsets_matches_derived :
    (qdPhotonicBranchingFidelityA.value : ℝ) -
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState =
      (593 - 125 * Real.sqrt 5) / 2000 ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) +
      (qdPhotonicBranchingFidelityB.value : ℝ)) / 2 -
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState =
      (437 - 125 * Real.sqrt 5) / 2000 ∧
    GHZFidelityWitness.pureFidelity targetB (mixedState 0) +
      GHZFidelityWitness.pureFidelity targetB (mixedState 1) =
      (9 + Real.sqrt 5) / 8 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hm0 := qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived.2.1
  have hm1 := qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived.2.2.1
  have hhet := qd_heterogeneous_cut_ensemble_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · rw [hhet]
    norm_num [qdPhotonicBranchingFidelityA]
    ring
  · rw [hhet]
    norm_num [qdPhotonicBranchingFidelityA, qdPhotonicBranchingFidelityB]
    ring
  · rw [hm0, hm1]
    unfold cutCeiling
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

theorem qd_bis_w30_all_cut_product_unit_deficit_and_zero_product_endpoint_excesses_matches_derived
    (S : NontrivialCut 6) (x : LeftSpace S.val) (y : RightSpace S.val)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    (3 - Real.sqrt 5) / 8 ≤
      1 - GHZFidelityWitness.pureFidelity targetB (cutProduct S.val x y) ∧
    ((qdPhotonicBranchingFidelityB.value : ℝ) - qdPhotonicBranchingFidelityB.uncertainty) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      199 / 1000 ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) - qdPhotonicBranchingFidelityA.uncertainty) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      357 / 1000 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hcut := targetB_all_cut_product_bound S x y hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · have hcomp : 1 - cutCeiling = (3 - Real.sqrt 5) / 8 := by
      unfold cutCeiling
      ring
    linarith [hcut, hcomp]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityB]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_bis_w34_het_b_gaps_matches_derived :
    ((qdPhotonicBranchingFidelityB.value : ℝ) - qdPhotonicBranchingFidelityB.uncertainty) -
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState =
      (273 - 125 * Real.sqrt 5) / 2000 ∧
    ((qdPhotonicBranchingFidelityB.value : ℝ) + qdPhotonicBranchingFidelityB.uncertainty) -
      GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState =
      (289 - 125 * Real.sqrt 5) / 2000 ∧
    GHZFidelityWitness.ensembleFidelity targetB (fun _ : Fin 2 => (1 / 2 : ℝ)) mixedState -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      (1 + Real.sqrt 5) / 16 ∧
    qdPhotonicBranchingFidelityB.consistentWith (Set.Icc (699 / 1000 : ℝ) (707 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestB) := by
  have hhet := qd_heterogeneous_cut_ensemble_matches_derived.1
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestB_consistent⟩
  · rw [hhet]
    norm_num [qdPhotonicBranchingFidelityB]
    ring
  · rw [hhet]
    norm_num [qdPhotonicBranchingFidelityB]
    ring
  · rw [hhet, zero_product_fidelity]
    ring
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityB]

theorem qd_bis_w34_zero_excess_matches_derived
    {J : Type*} [Fintype J]
    (cuts : J → NontrivialCut 6) (weight : J → ℝ)
    (x : ∀ j, LeftSpace (cuts j).val) (y : ∀ j, RightSpace (cuts j).val)
    (hweight : ∀ j, 0 ≤ weight j) (hsum : ∑ j, weight j = 1)
    (hx : ∀ j, ‖x j‖ = 1) (hy : ∀ j, ‖y j‖ = 1) :
    (3 - Real.sqrt 5) / 8 ≤
      1 - GHZFidelityWitness.ensembleFidelity targetB weight
        (fun j => cutProduct (cuts j).val (x j) (y j)) ∧
    ((qdPhotonicBranchingFidelityB.value : ℝ) + qdPhotonicBranchingFidelityB.uncertainty) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      207 / 1000 ∧
    ((qdPhotonicBranchingFidelityA.value : ℝ) + qdPhotonicBranchingFidelityA.uncertainty) -
      GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) =
      361 / 1000 ∧
    qdPhotonicBranchingFidelityA.consistentWith (Set.Icc (857 / 1000 : ℝ) (861 / 1000)) ∧
    TestablePrediction.isConsistent (alpha := QDPhotonicObjectivityTestA) := by
  have hle := targetB_biseparable_bound cuts weight x y hweight hsum hx hy
  refine ⟨?_, ?_, ?_, ?_, qdPhotonicObjectivityTestA_consistent⟩
  · have hcomp : 1 - cutCeiling = (3 - Real.sqrt 5) / 8 := by
      unfold cutCeiling
      ring
    linarith [hle, hcomp]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityB]
  · rw [zero_product_fidelity]
    norm_num [qdPhotonicBranchingFidelityA]
  · rw [Measurement.consistentWith_Icc_iff]
    norm_num [qdPhotonicBranchingFidelityA]

example :
    GHZFidelityWitness.pureFidelity targetB (zeroVector (Fin 6)) ∈
      TestablePrediction.theoreticalBound QDPhotonicObjectivityTestB :=
  qd_bis_w7_branching_vector_and_zero_product_matches_derived.2.2.2.2.1
assert_pure_kernel system_overlap_zero
assert_pure_kernel local_overlap_bounds
assert_pure_kernel rotatedProduct_halfAngles
assert_pure_kernel branchingVector_eq_targetB
assert_pure_kernel targetB_all_cut_product_bound
assert_pure_kernel targetB_biseparable_bound
assert_pure_kernel all_cut_ceiling_attained
assert_pure_kernel zero_product_fidelity
assert_pure_kernel mixed_factors_normalized
assert_pure_kernel mixedState_one
assert_pure_kernel heterogeneous_mixture_control
assert_pure_kernel targetB_not_product
assert_pure_kernel empty_rotated_branch
assert_pure_kernel empty_cut_control
assert_pure_kernel qd_all_cut_ceiling_and_interval_matches_derived
assert_pure_kernel qd_heterogeneous_cut_ensemble_matches_derived
assert_pure_kernel qd_bis_w7_branching_vector_and_zero_product_matches_derived
assert_pure_kernel qd_bis_w7_nontrivial_vs_empty_cut_separation_matches_derived
assert_pure_kernel qd_bis_w4_global_branch_orthonormality_and_strong_angles_matches_derived
assert_pure_kernel qd_bis_w4_mixed_cut_component_fidelities_and_midpoint_matches_derived
assert_pure_kernel qd_bis_w15_rotated_branch_norm_and_ceiling_midpoint_gap_matches_derived
assert_pure_kernel qd_bis_w15_mixed_states_unit_and_pointer_coherence_matches_derived
assert_pure_kernel qd_bis_w18_heterogeneous_ensemble_bounds_and_center_offset_matches_derived
assert_pure_kernel qd_bis_w18_biseparable_ceiling_margin_and_setting_a_headroom_matches_derived
assert_pure_kernel qd_bis_w22_mixed_state_fidelity_span_and_midpoint_identity_matches_derived
assert_pure_kernel qd_bis_w22_all_cut_product_gap_and_zero_product_excess_matches_derived
assert_pure_kernel qd_bis_w26_mixed_state_unit_deficits_and_sum_matches_derived
assert_pure_kernel qd_bis_w26_biseparable_ensemble_zero_product_excess_and_setting_a_gap_matches_derived
assert_pure_kernel qd_bis_w30_heterogeneous_ensemble_vs_setting_a_and_midpoint_offsets_matches_derived
assert_pure_kernel qd_bis_w30_all_cut_product_unit_deficit_and_zero_product_endpoint_excesses_matches_derived
assert_pure_kernel qd_bis_w34_het_b_gaps_matches_derived
assert_pure_kernel qd_bis_w34_zero_excess_matches_derived

end PhysProof.Validation.QDBiseparableBridge
