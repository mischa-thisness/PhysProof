import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPerfectRecords

/-! Nondisturbing quantum record readout — Actual CP readout branches and a CPTP channel preserve orthogonal quantum records. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder
open HermitianMat

namespace PhysProof.QuantumDarwinism.FiniteQuantumRecordNondisturbance
open FiniteQuantumPerfectRecords FiniteQuantumRecordDiscrimination

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

theorem selectedProjection_mul_complement (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0) (i : ι) :
    (selectedProjection a ρ i).mat * (1 - ∑ j, selectedProjection a ρ j).mat = 0 := by
  have hs : (selectedProjection a ρ i).mat * (∑ j, selectedProjection a ρ j).mat =
      (selectedProjection a ρ i).mat := by
    rw [mat_finset_sum, Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · exact (selectedProjection_isStarProjection a ρ i).isIdempotentElem
    · intro j _ hji
      exact selectedProjection_mul_zero a ρ horth i j hji.symm
    · simp
  rw [mat_sub, mat_one, mul_sub, mul_one, hs, sub_self]

theorem selectedPOVM_projective (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0) (i : ι) :
    IsStarProjection ((selectedPOVM i0 a ρ horth).mats i).mat := by
  have hp := selectedProjection_isStarProjection a ρ i
  have hs := sum_isStarProjection (selectedProjection a ρ)
    (selectedProjection_isStarProjection a ρ) (selectedProjection_mul_zero a ρ horth)
    Finset.univ
  change IsStarProjection (selectedProjection a ρ i +
    if i = i0 then 1 - ∑ j, selectedProjection a ρ j else 0).mat
  split_ifs
  · rw [mat_add]
    apply hp.add
    · simpa only [mat_sub, mat_one, mat_finset_sum] using hs.one_sub
    · exact selectedProjection_mul_complement a ρ horth i
  · simpa using hp

theorem selectedPOVM_orthogonal (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (j k : ι) (hjk : j ≠ k) :
    ((selectedPOVM i0 a ρ horth).mats j).mat *
      ((selectedPOVM i0 a ρ horth).mats k).mat = 0 := by
  have hz := selectedProjection_mul_zero a ρ horth j k hjk
  have hPR := selectedProjection_mul_complement a ρ horth j
  have hRP := (mul_zero_swap _ _).mp (selectedProjection_mul_complement a ρ horth k)
  change (selectedProjection a ρ j +
    if j = i0 then 1 - ∑ i, selectedProjection a ρ i else 0).mat *
    (selectedProjection a ρ k +
    if k = i0 then 1 - ∑ i, selectedProjection a ρ i else 0).mat = 0
  by_cases hj : j = i0 <;> by_cases hk : k = i0
  · exact (hjk (hj.trans hk.symm)).elim
  · simp only [if_pos hj, if_neg hk, add_zero, mat_add, add_mul, hz, hRP, add_zero]
  · simp only [if_neg hj, if_pos hk, add_zero, mat_add, mul_add, hz, hPR, add_zero]
  · simp only [if_neg hj, if_neg hk, add_zero, hz]

def effectBranch (Λ : POVM ι d) (j : ι) : CPMap d d ℂ where
  toLinearMap := MatrixMap.conj (Λ.mats j).mat
  cp := MatrixMap.conj_isCompletelyPositive _

omit [DecidableEq ι] in
theorem effectBranch_map (Λ : POVM ι d) (j : ι) (X : Matrix d d ℂ) :
    (effectBranch Λ j).map X = (Λ.mats j).mat * X * (Λ.mats j).mat := by
  change (Λ.mats j).mat * X * (Λ.mats j).matᴴ = _
  rw [conjTranspose_mat]

omit [DecidableEq ι] in
theorem projective_kraus_normalized (Λ : POVM ι d)
    (hp : ∀ j, IsStarProjection (Λ.mats j).mat) :
    ∑ j, (Λ.mats j).matᴴ * (Λ.mats j).mat = 1 := by
  simp_rw [conjTranspose_mat]
  calc
    _ = ∑ j, (Λ.mats j).mat := Finset.sum_congr rfl fun j _ => (hp j).isIdempotentElem
    _ = 1 := by rw [← mat_finset_sum, Λ.normalized, mat_one]

def ludersChannel (Λ : POVM ι d) (hp : ∀ j, IsStarProjection (Λ.mats j).mat) :
    CPTPMap d d :=
  CPTPMap.of_kraus_CPTPMap (fun j => (Λ.mats j).mat) (projective_kraus_normalized Λ hp)

omit [DecidableEq ι] in
theorem ludersChannel_map (Λ : POVM ι d)
    (hp : ∀ j, IsStarProjection (Λ.mats j).mat) (X : Matrix d d ℂ) :
    (ludersChannel Λ hp).map X = ∑ j, (effectBranch Λ j).map X := by
  change (MatrixMap.of_kraus (fun j => (Λ.mats j).mat) (fun j => (Λ.mats j).mat)) X = _
  simp [MatrixMap.of_kraus, effectBranch_map, conjTranspose_mat]

omit [DecidableEq ι] in
theorem effectBranch_trace (Λ : POVM ι d)
    (hp : ∀ j, IsStarProjection (Λ.mats j).mat) (j : ι) (σ : MState d) :
    ((effectBranch Λ j).map σ.m).trace.re = (Λ.measure σ j : ℝ) := by
  rw [effectBranch_map, Matrix.trace_mul_cycle]
  rw [(hp j).isIdempotentElem]
  change ((Λ.mats j).mat * σ.m).trace.re = ⟪Λ.mats j, σ.M⟫
  exact (inner_eq_re_trace (Λ.mats j) σ.M).symm

omit [DecidableEq ι] in
theorem effectBranch_trace_bounds (Λ : POVM ι d)
    (hp : ∀ j, IsStarProjection (Λ.mats j).mat) (j : ι) (σ : MState d) :
    0 ≤ ((effectBranch Λ j).map σ.m).trace.re ∧
      ((effectBranch Λ j).map σ.m).trace.re ≤ 1 := by
  rw [effectBranch_trace Λ hp]
  exact (Λ.measure σ j).2

theorem selectedComplement_mul_state (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (i : ι) (hi : i ∈ a) : (1 - ∑ j, selectedProjection a ρ j).mat * (ρ i).m = 0 := by
  rw [mat_sub, mat_one, sub_mul, one_mul, mat_finset_sum, Finset.sum_mul]
  simp_rw [selectedProjection_mul_state a ρ horth i hi]
  simp

theorem selectedPOVM_mul_state (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (i : ι) (hi : i ∈ a) (j : ι) :
    ((selectedPOVM i0 a ρ horth).mats j).mat * (ρ i).m =
      if j = i then (ρ i).m else 0 := by
  change (selectedProjection a ρ j +
    if j = i0 then 1 - ∑ k, selectedProjection a ρ k else 0).mat * (ρ i).m = _
  rw [mat_add, add_mul, selectedProjection_mul_state a ρ horth i hi j]
  by_cases hj0 : j = i0
  · rw [if_pos hj0, selectedComplement_mul_state a ρ horth i hi, add_zero]
  · rw [if_neg hj0, mat_zero, zero_mul, add_zero]

theorem selectedBranch_record (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (i : ι) (hi : i ∈ a) (j : ι) :
    (effectBranch (selectedPOVM i0 a ρ horth) j).map (ρ i).m =
      if j = i then (ρ i).m else 0 := by
  rw [effectBranch_map, selectedPOVM_mul_state i0 a ρ horth i hi j]
  by_cases hji : j = i
  · subst j
    simp only [ite_true]
    have h : ((selectedPOVM i0 a ρ horth).mats i).mat * (ρ i).m = (ρ i).m := by
      simpa using selectedPOVM_mul_state i0 a ρ horth i hi i
    simpa only [Matrix.conjTranspose_mul, conjTranspose_mat, MState.m,
      Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose h
  · simp [hji]

theorem selectedChannel_record (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (i : ι) (hi : i ∈ a) :
    ludersChannel (selectedPOVM i0 a ρ horth) (selectedPOVM_projective i0 a ρ horth)
      (ρ i) = ρ i := by
  apply MState.ext_m
  rw [CPTPMap.mat_coe_eq_apply_mat, ludersChannel_map]
  simp_rw [selectedBranch_record i0 a ρ horth i hi]
  simp

theorem selectedPOVM_Born (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (i : ι) (hi : i ∈ a) (j : ι) :
    ((selectedPOVM i0 a ρ horth).measure (ρ i) j : ℝ) = if j = i then 1 else 0 := by
  rw [← effectBranch_trace _ (selectedPOVM_projective i0 a ρ horth)]
  rw [selectedBranch_record i0 a ρ horth i hi j]
  split_ifs <;> simp

def mixedReadout : POVM (Fin 3) (Fin 3 × Fin 2) :=
  selectedPOVM 0 Finset.univ blockRecord (fun i _ j _ hij => blockRecord_orthogonal i j hij)

theorem mixedReadout_projective (j : Fin 3) : IsStarProjection (mixedReadout.mats j).mat :=
  selectedPOVM_projective 0 Finset.univ blockRecord _ j

def mixedChannel : CPTPMap (Fin 3 × Fin 2) (Fin 3 × Fin 2) :=
  ludersChannel mixedReadout mixedReadout_projective

theorem three_mixed_nondisturbance_control (i : Fin 3) :
    mixedChannel (blockRecord i) = blockRecord i ∧
    (mixedReadout.measure (blockRecord i) i : ℝ) = 1 ∧
    (∀ j, (effectBranch mixedReadout j).map (blockRecord i).m =
      if j = i then (blockRecord i).m else 0) ∧
    (blockRecord i).m * (blockRecord i).m ≠ (blockRecord i).m := by
  refine ⟨?_, ?_, ?_, blockRecord_mixed i⟩
  · exact selectedChannel_record 0 Finset.univ blockRecord _ i (Finset.mem_univ i)
  · exact selectedPOVM_perfect 0 Finset.univ blockRecord _ i (Finset.mem_univ i)
  · intro j
    exact selectedBranch_record 0 Finset.univ blockRecord _ i (Finset.mem_univ i) j

theorem inactive_selected_orthogonal :
    ∀ i ∈ ({0, 1} : Finset (Fin 3)), ∀ j ∈ ({0, 1} : Finset (Fin 3)),
      i ≠ j → (inactiveRecords i).m * (inactiveRecords j).m = 0 := by
  have h01 : basisZero.m * basisOne.m = 0 :=
    (binaryPerfect_iff_mul_zero _ _).mp ⟨basisPOVM, orthogonal_control.1,
      orthogonal_control.2.1⟩
  have h10 : basisOne.m * basisZero.m = 0 := (mul_zero_swap _ _).mp h01
  intro i hi j hj hij
  fin_cases i <;> fin_cases j <;> simp_all [inactiveRecords]

def inactiveReadout : POVM (Fin 3) (Fin 2) :=
  selectedPOVM 2 {0, 1} inactiveRecords inactive_selected_orthogonal

theorem inactiveReadout_projective (j : Fin 3) :
    IsStarProjection (inactiveReadout.mats j).mat :=
  selectedPOVM_projective 2 {0, 1} inactiveRecords inactive_selected_orthogonal j

def inactiveChannel : CPTPMap (Fin 2) (Fin 2) :=
  ludersChannel inactiveReadout inactiveReadout_projective

theorem inactive_overlap_control :
    weightedSuccess inactivePrior inactiveRecords inactiveReadout = 1 ∧
    (∀ i ∈ ({0, 1} : Finset (Fin 3)), inactiveChannel (inactiveRecords i) = inactiveRecords i) ∧
    inactiveChannel (inactiveRecords 2) = inactiveRecords 2 ∧
    (inactiveReadout.measure (inactiveRecords 2) 0 : ℝ) = 1 ∧
    (inactiveReadout.measure (inactiveRecords 2) 2 : ℝ) = 0 ∧
    (inactiveRecords 0).m * (inactiveRecords 2).m ≠ 0 := by
  have hc (i : Fin 3) (hi : i ∈ ({0, 1} : Finset (Fin 3))) :
      inactiveChannel (inactiveRecords i) = inactiveRecords i :=
    selectedChannel_record 2 {0, 1} inactiveRecords inactive_selected_orthogonal i hi
  have hb (j : Fin 3) : (inactiveReadout.measure (inactiveRecords 0) j : ℝ) =
      if j = 0 then 1 else 0 :=
    selectedPOVM_Born 2 {0, 1} inactiveRecords inactive_selected_orthogonal 0 (by simp) j
  refine ⟨?_, hc, hc 0 (by simp), ?_, ?_, basisZero_mul_self_ne_zero⟩
  · apply (weightedSuccess_eq_one_iff _ _ _).mpr
    intro i hi
    have hi2 : i ≠ 2 := by rintro rfl; exact hi rfl
    apply selectedPOVM_perfect 2 {0, 1} inactiveRecords inactive_selected_orthogonal i
    fin_cases i <;> simp_all
  · rw [show inactiveRecords 2 = inactiveRecords 0 from rfl]; simpa using hb 0
  · rw [show inactiveRecords 2 = inactiveRecords 0 from rfl]; simpa using hb 2

theorem basisReadout_projective (j : Fin 2) : IsStarProjection (basisPOVM.mats j).mat := by
  constructor
  · change (basisPOVM.mats j).mat * (basisPOVM.mats j).mat = (basisPOVM.mats j).mat
    ext k l
    fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [basisPOVM, effectPOVM, HermitianMat.diagonal_mat, HermitianMat.mat_one,
        HermitianMat.mat_sub, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
        -HermitianMat.mat_apply]
  · exact (basisPOVM.mats j).H

def basisChannel : CPTPMap (Fin 2) (Fin 2) := ludersChannel basisPOVM basisReadout_projective

theorem basisChannel_xState (r : Prob) : basisChannel (xState r) = zState 0 := by
  apply MState.ext_m
  rw [CPTPMap.mat_coe_eq_apply_mat]
  change (ludersChannel basisPOVM basisReadout_projective).map (xState r).m = _
  rw [ludersChannel_map]
  simp_rw [effectBranch_map]
  rw [xState_matrix, zState_matrix]
  ext k l
  fin_cases k <;> fin_cases l <;>
    norm_num [basisPOVM, effectPOVM, HermitianMat.diagonal_mat, HermitianMat.mat_one,
      HermitianMat.mat_sub, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply,
      -HermitianMat.mat_apply]

theorem overlapping_active_control :
    (¬ ∃ Λ : POVM (Fin 3) (Fin 2),
      ∀ i, (Λ.measure (nonorthogonalRecords i) i : ℝ) = 1) ∧
    basisChannel (xState ⟨1 / 2, by norm_num⟩) ≠ xState ⟨1 / 2, by norm_num⟩ := by
  refine ⟨nonorthogonal_records_obstruction, ?_⟩
  rw [basisChannel_xState]
  intro h
  have he := congrArg (fun σ : MState (Fin 2) => (σ.m 0 1).re) h
  rw [zState_matrix, xState_matrix] at he
  norm_num at he

def cqState (w : ProbDistribution ι) (ρ : ι → MState d) : MState (ι × d) where
  M := ∑ i, (w i : ℝ) • ((MState.ofClassical (ProbDistribution.constant i)).prod (ρ i)).M
  nonneg := Finset.sum_nonneg fun i _ => smul_nonneg (w i).2.1 (MState.prod _ _).nonneg
  tr := by
    have ht (s : Finset ι) :
        (∑ i ∈ s, (w i : ℝ) •
          ((MState.ofClassical (ProbDistribution.constant i)).prod (ρ i)).M).trace =
        ∑ i ∈ s, (w i : ℝ) := by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih => simp [Finset.sum_insert hi, ih]
    exact (ht Finset.univ).trans w.normalized

def localReadout (Λ : POVM ι d) (hp : ∀ j, IsStarProjection (Λ.mats j).mat) :
    CPTPMap (ι × d) (ι × d) := CPTPMap.prod (CPTPMap.id (dIn := ι)) (ludersChannel Λ hp)

open scoped Kronecker in
theorem localReadout_record_product (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (i : ι) (hi : i ∈ a) (τ : MState ι) :
    (localReadout (selectedPOVM i0 a ρ horth) (selectedPOVM_projective i0 a ρ horth)).map
      (τ.prod (ρ i)).m = (τ.prod (ρ i)).m := by
  change (MatrixMap.kron (CPTPMap.id (dIn := ι)).map
    (ludersChannel (selectedPOVM i0 a ρ horth) (selectedPOVM_projective i0 a ρ horth)).map)
    (τ.m ⊗ₖ (ρ i).m) = τ.m ⊗ₖ (ρ i).m
  rw [MatrixMap.kron_map_of_kron_state]
  have h := congrArg MState.m (selectedChannel_record i0 a ρ horth i hi)
  rw [CPTPMap.mat_coe_eq_apply_mat] at h
  rw [h]
  rfl

theorem cqState_nondisturbance (i0 : ι) (a : Finset ι) (ρ : ι → MState d)
    (horth : ∀ i ∈ a, ∀ j ∈ a, i ≠ j → (ρ i).m * (ρ j).m = 0)
    (w : ProbDistribution ι) (hw : ∀ i, w i ≠ 0 → i ∈ a) :
    localReadout (selectedPOVM i0 a ρ horth) (selectedPOVM_projective i0 a ρ horth)
      (cqState w ρ) = cqState w ρ := by
  apply MState.ext_m
  rw [CPTPMap.mat_coe_eq_apply_mat]
  change (localReadout _ _).map
    (∑ i, (w i : ℝ) • ((MState.ofClassical (ProbDistribution.constant i)).prod (ρ i)).M).mat =
      (∑ i, (w i : ℝ) • ((MState.ofClassical (ProbDistribution.constant i)).prod (ρ i)).M).mat
  rw [mat_finset_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mat_smul, LinearMap.map_smul_of_tower]
  by_cases hi : w i = 0
  · simp [hi]
  · exact congrArg (fun X : Matrix (ι × d) (ι × d) ℂ => (w i : ℝ) • X)
      (localReadout_record_product i0 a ρ horth i (hw i hi)
        (MState.ofClassical (ProbDistribution.constant i)))

theorem mixed_cq_control :
    localReadout mixedReadout mixedReadout_projective
      (cqState ProbDistribution.uniform blockRecord) =
    cqState ProbDistribution.uniform blockRecord := by
  exact cqState_nondisturbance 0 Finset.univ blockRecord _ _ (fun i _ => Finset.mem_univ i)

theorem inactive_cq_control :
    localReadout inactiveReadout inactiveReadout_projective
      (cqState inactivePrior inactiveRecords) = cqState inactivePrior inactiveRecords := by
  apply cqState_nondisturbance 2 {0, 1} inactiveRecords inactive_selected_orthogonal
  intro i hi
  have hi2 : i ≠ 2 := by rintro rfl; exact hi rfl
  fin_cases i <;> simp_all

assert_pure_kernel MatrixMap.conj_isCompletelyPositive
assert_pure_kernel MatrixMap.of_kraus_isCompletelyPositive
assert_pure_kernel CPTPMap.of_kraus_CPTPMap
assert_pure_kernel selectedProjection_mul_complement
assert_pure_kernel selectedPOVM_projective
assert_pure_kernel selectedPOVM_orthogonal
assert_pure_kernel effectBranch
assert_pure_kernel effectBranch_map
assert_pure_kernel projective_kraus_normalized
assert_pure_kernel ludersChannel
assert_pure_kernel ludersChannel_map
assert_pure_kernel effectBranch_trace
assert_pure_kernel effectBranch_trace_bounds
assert_pure_kernel selectedComplement_mul_state
assert_pure_kernel selectedPOVM_mul_state
assert_pure_kernel selectedBranch_record
assert_pure_kernel selectedChannel_record
assert_pure_kernel selectedPOVM_Born
assert_pure_kernel mixedReadout
assert_pure_kernel mixedChannel
assert_pure_kernel three_mixed_nondisturbance_control
assert_pure_kernel inactiveReadout
assert_pure_kernel inactiveChannel
assert_pure_kernel inactive_overlap_control
assert_pure_kernel basisReadout_projective
assert_pure_kernel basisChannel
assert_pure_kernel basisChannel_xState
assert_pure_kernel overlapping_active_control

assert_pure_kernel CPTPMap.prod
assert_pure_kernel cqState
assert_pure_kernel localReadout
assert_pure_kernel localReadout_record_product
assert_pure_kernel cqState_nondisturbance
assert_pure_kernel mixed_cq_control
assert_pure_kernel inactive_cq_control

end PhysProof.QuantumDarwinism.FiniteQuantumRecordNondisturbance
