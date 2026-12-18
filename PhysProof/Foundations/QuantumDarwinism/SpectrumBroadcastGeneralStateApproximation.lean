import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastIsometricApproximation

/-! Spectrum Broadcast General State Approximation — The full input density matrix, including its off-diagonal pointer blocks, is embedded by the same three local isometries used for all conditional labels. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker

namespace PhysProof.QuantumDarwinism.SpectrumBroadcastGeneralStateApproximation
open HermitianMat SpectrumBroadcastIsometricApproximation
open FiniteQuantumPOVMInformation FiniteQuantumPOVMOrthogonalization FiniteQuantumPOVMDecoding
open SpectrumBroadcastQuantumApproximation SpectrumBroadcastQuantumCriterion
open SpectrumBroadcastPointerDephasing SpectrumBroadcastConditionalIndependence
open FiniteQuantumRecordDiscrimination FiniteQuantumPerfectRecords
open FiniteQuantumRecordNondisturbance (cqState)
open SpectrumBroadcastDiagonalCriterion (totalCorrelation FixedPointerSBS3)

variable {ι d e : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e]

def pointerEmbedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) : MState (ι × e) :=
  embedState ((1 : Matrix ι ι ℂ) ⊗ₖ V) (tensor_isometry 1 V (by simp) hV) ρ

theorem pointerEmbedding_block (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) (s t : ι) (x y : e) :
    (pointerEmbedding V hV ρ).m (s,x) (t,y) =
      (V * ρ.m.submatrix (Prod.mk s) (Prod.mk t) * Vᴴ) x y := by
  simp only [pointerEmbedding,embedState_matrix,Matrix.mul_apply,Fintype.sum_prod_type,
    Matrix.conjTranspose_apply,Matrix.kroneckerMap_apply,Matrix.one_apply,
    Matrix.submatrix_apply]
  simp [apply_ite]

theorem principalBlock_embedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) (i : ι) :
    principalBlock (pointerEmbedding V hV ρ) i = (principalBlock ρ i).conj V := by
  apply HermitianMat.ext
  ext x y
  exact pointerEmbedding_block V hV ρ i i x y

theorem pointerPrior_embedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) : pointerPrior (pointerEmbedding V hV ρ) = pointerPrior ρ := by
  ext i
  change (pointerPrior (pointerEmbedding V hV ρ) i : ℝ) = (pointerPrior ρ i : ℝ)
  rw [← principalBlock_trace,principalBlock_embedding,← principalBlock_trace]
  rw [trace_eq_re_trace,trace_eq_re_trace,conj_apply_mat,Matrix.trace_mul_cycle,hV,
    Matrix.one_mul]

theorem pointerConditional_embedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) (i : ι) :
    pointerConditional (pointerEmbedding V hV ρ) i =
      embedState V hV (pointerConditional ρ i) := by
  unfold pointerConditional
  simp only [pointerPrior_embedding]
  split_ifs with hi
  · apply MState.ext_m
    change ((pointerPrior ρ i : ℝ)⁻¹ • principalBlock (pointerEmbedding V hV ρ) i).mat = _
    rw [principalBlock_embedding]
    change (pointerPrior ρ i : ℝ)⁻¹ • (V * (principalBlock ρ i).mat * Vᴴ) =
      V * ((pointerPrior ρ i : ℝ)⁻¹ • (principalBlock ρ i).mat) * Vᴴ
    rw [Matrix.mul_smul,Matrix.smul_mul]
  · exact embedState_tensor_traceLeft 1 V (by simp) hV ρ

theorem pointerDephase_embedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) :
    pointerDephase (pointerEmbedding V hV ρ) = pointerEmbedding V hV (pointerDephase ρ) := by
  calc
    _ = cqState (pointerPrior (pointerEmbedding V hV ρ))
        (pointerConditional (pointerEmbedding V hV ρ)) := pointerDephase_eq_cq _
    _ = cqState (pointerPrior ρ) (fun i => embedState V hV (pointerConditional ρ i)) := by
      rw [pointerPrior_embedding]
      congr 1
      funext i
      exact pointerConditional_embedding V hV ρ i
    _ = pointerEmbedding V hV (cqState (pointerPrior ρ) (pointerConditional ρ)) :=
      (embedState_cq V hV _ _).symm
    _ = _ := congrArg (pointerEmbedding V hV) (pointerDephase_eq_cq ρ).symm

theorem dephasingGap_embedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) : dephasingGap (pointerEmbedding V hV ρ) = dephasingGap ρ := by
  rw [dephasingGap,pointerDephase_embedding]
  simp only [pointerEmbedding,embedState_entropy,dephasingGap]

theorem dephasingDistance_embedding (V : Matrix e d ℂ) (hV : Vᴴ * V = 1)
    (ρ : MState (ι × d)) :
    TrDistance (pointerEmbedding V hV ρ) (pointerDephase (pointerEmbedding V hV ρ)) =
      TrDistance ρ (pointerDephase ρ) := by
  rw [pointerDephase_embedding]
  exact traceDistance_embedState _ _ _ _

theorem pointerConditional_cq_active (p : ProbDistribution ι) (τ : ι → MState d)
    (i : ι) (hi : p i ≠ 0) : pointerConditional (cqState p τ) i = τ i := by
  unfold pointerConditional
  simp only [pointerPrior_cq,dif_pos hi]
  apply MState.ext_m
  change ((p i : ℝ)⁻¹ • principalBlock (cqState p τ) i).mat = _
  rw [principalBlock_cq,smul_smul,inv_mul_cancel₀ (Prob.zero_lt_coe hi).ne',one_smul]

assert_pure_kernel pointerEmbedding
assert_pure_kernel pointerEmbedding_block
assert_pure_kernel principalBlock_embedding
assert_pure_kernel pointerPrior_embedding
assert_pure_kernel pointerConditional_embedding
assert_pure_kernel pointerDephase_embedding
assert_pure_kernel dephasingGap_embedding
assert_pure_kernel dephasingDistance_embedding
assert_pure_kernel pointerConditional_cq_active

variable {a b c X Y Z : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype c] [DecidableEq c] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]

omit [Fintype ι] [Fintype a] [Fintype b] [Fintype c] in
local instance threeSpaceDecidableEq :
    DecidableEq ((ι × (a × ι)) × (ι × (b × ι)) × (ι × (c × ι))) := inferInstance

omit [Fintype ι] [Fintype a] [Fintype b] [Fintype c] in
local instance cqThreeSpaceDecidableEq :
    DecidableEq (ι × ((ι × (a × ι)) × (ι × (b × ι)) × (ι × (c × ι)))) := inferInstance

def decodedJointEmbedding (p : ProbDistribution ι) (τ : ι → MState (a × b × c))
    (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c) (ρ : MState (ι × (a × b × c))) :=
  pointerEmbedding (threeDilation
    (mapLabelPOVM p (fun i => (τ i).traceRight) ΛA)
    (mapLabelPOVM p (fun i => (τ i).traceLeft.traceRight) ΛB)
    (mapLabelPOVM p (fun i => (τ i).traceLeft.traceLeft) ΛC))
    (threeDilation_isometry _ _ _) ρ

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem decodedJointEmbedding_distance (p : ProbDistribution ι)
    (τ : ι → MState (a × b × c)) (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c)
    (ρ σ : MState (ι × (a × b × c))) :
    TrDistance (decodedJointEmbedding p τ ΛA ΛB ΛC ρ)
      (decodedJointEmbedding p τ ΛA ΛB ΛC σ) = TrDistance ρ σ :=
  traceDistance_embedState _ (tensor_isometry 1 _ (by simp)
    (threeDilation_isometry _ _ _)) _ _

omit [DecidableEq X] [DecidableEq Y] [DecidableEq Z] in
theorem decodedJointEmbedding_cq (p : ProbDistribution ι) (τ : ι → MState (a × b × c))
    (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c) :
    decodedJointEmbedding p τ ΛA ΛB ΛC (cqState p τ) =
      cqState p (decodedEnsemble p τ ΛA ΛB ΛC) :=
  threeEmbedding_cq _ _ _ _ _

theorem arbitrary_isometricSBS_distance (ρ : MState (ι × (a × b × c)))
    (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c) :
    let p := pointerPrior ρ
    let τ := pointerConditional ρ
    FixedPointerSBS3 p (decodedReference p τ ΛA ΛB ΛC) ∧
      TrDistance (decodedJointEmbedding p τ ΛA ΛB ΛC ρ)
        (decodedReference p τ ΛA ΛB ΛC) ≤
      TrDistance ρ (pointerDephase ρ) + Real.sqrt (quantumConditionalCorrelation p τ) +
        Real.sqrt (measurementDeficit p τ ΛA ΛB ΛC) := by
  dsimp only
  let p := pointerPrior ρ
  let τ := pointerConditional ρ
  have h := decoded_approximation p τ ΛA ΛB ΛC
  refine ⟨h.1,?_⟩
  have hd : decodedJointEmbedding p τ ΛA ΛB ΛC (pointerDephase ρ) =
      cqState p (decodedEnsemble p τ ΛA ΛB ΛC) := by
    rw [pointerDephase_eq_cq]
    exact decodedJointEmbedding_cq _ _ _ _ _
  have ht := state_traceDistance_triangle (decodedJointEmbedding p τ ΛA ΛB ΛC ρ)
    (decodedJointEmbedding p τ ΛA ΛB ΛC (pointerDephase ρ))
    (decodedReference p τ ΛA ΛB ΛC)
  rw [decodedJointEmbedding_distance,hd] at ht
  exact ht.trans (by linarith [h.2])

theorem arbitrary_isometricSBS_approximation (ρ : MState (ι × (a × b × c)))
    (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c) :
    let p := pointerPrior ρ
    let τ := pointerConditional ρ
    FixedPointerSBS3 p (decodedReference p τ ΛA ΛB ΛC) ∧
      TrDistance (decodedJointEmbedding p τ ΛA ΛB ΛC ρ)
        (decodedReference p τ ΛA ΛB ΛC) ≤
      Real.sqrt (dephasingGap ρ) + Real.sqrt (quantumConditionalCorrelation p τ) +
        Real.sqrt (measurementDeficit p τ ΛA ΛB ΛC) := by
  obtain ⟨hs,ht⟩ := arbitrary_isometricSBS_distance ρ ΛA ΛB ΛC
  exact ⟨hs,ht.trans (add_le_add (add_le_add (traceDistance_dephase_le ρ) (le_refl _)) (le_refl _))⟩

theorem locally_fixed_isometricSBS_approximation (ρ : MState (ι × (a × b × c)))
    (hf : LocalPointerFixed ρ) (ΛA : POVM X a) (ΛB : POVM Y b) (ΛC : POVM Z c) :
    let p := pointerPrior ρ
    let τ := pointerConditional ρ
    FixedPointerSBS3 p (decodedReference p τ ΛA ΛB ΛC) ∧
      TrDistance (decodedJointEmbedding p τ ΛA ΛB ΛC ρ)
        (decodedReference p τ ΛA ΛB ΛC) ≤
      Real.sqrt (2 * conditionalTotalCorrelation ρ) +
        Real.sqrt (measurementDeficit p τ ΛA ΛB ΛC) := by
  obtain ⟨hs,ht⟩ := arbitrary_isometricSBS_approximation ρ ΛA ΛB ΛC
  refine ⟨hs,ht.trans (add_le_add ?_ (le_refl _))⟩
  rw [conditionalTotalCorrelation_of_local_fixed ρ hf]
  have hg := dephasingGap_nonneg ρ
  have hc := quantumConditionalCorrelation_nonneg (pointerPrior ρ) (pointerConditional ρ)
  have hgs := Real.sq_sqrt hg
  have hcs := Real.sq_sqrt hc
  have hsum := Real.sq_sqrt (show 0 ≤ 2 *
    (quantumConditionalCorrelation (pointerPrior ρ) (pointerConditional ρ) +
      dephasingGap ρ) by positivity)
  have hdiff := sq_nonneg (Real.sqrt (dephasingGap ρ) -
    Real.sqrt (quantumConditionalCorrelation (pointerPrior ρ) (pointerConditional ρ)))
  nlinarith [Real.sqrt_nonneg (dephasingGap ρ),
    Real.sqrt_nonneg (quantumConditionalCorrelation (pointerPrior ρ) (pointerConditional ρ)),
    Real.sqrt_nonneg (2 * (quantumConditionalCorrelation (pointerPrior ρ)
      (pointerConditional ρ) + dephasingGap ρ))]

assert_pure_kernel threeSpaceDecidableEq
assert_pure_kernel cqThreeSpaceDecidableEq
assert_pure_kernel decodedJointEmbedding
assert_pure_kernel decodedJointEmbedding_distance
assert_pure_kernel decodedJointEmbedding_cq
assert_pure_kernel arbitrary_isometricSBS_distance
assert_pure_kernel arbitrary_isometricSBS_approximation
assert_pure_kernel locally_fixed_isometricSBS_approximation

open FiniteQuantumHolevoSaturation
open SpectrumBroadcastDiagonalCriterion (fairWeights)

theorem pointerConditional_cq_positive (p : ProbDistribution ι) (τ : ι → MState d)
    (hp : ∀ i, p i ≠ 0) : pointerConditional (cqState p τ) = τ :=
  funext (fun i => pointerConditional_cq_active p τ i (hp i))

theorem canonical_correlation_cq (p : ProbDistribution ι) (τ : ι → MState (a × b × c)) :
    quantumConditionalCorrelation (pointerPrior (cqState p τ))
      (pointerConditional (cqState p τ)) = quantumConditionalCorrelation p τ := by
  rw [← conditionalTotalCorrelation_dephase (cqState p τ),pointerDephase_cq,
    conditionalTotalCorrelation_cq]

theorem coherent_conditionals : pointerConditional coherentDensity = coherentRecords := by
  funext i
  apply MState.ext_m
  ext x y
  have hp : (coherentPrior i : ℂ) ≠ 0 := by
    fin_cases i <;> norm_num [coherentPrior,ProbDistribution.coin]
  have hb := congrArg
    (fun σ : MState (Fin 2 × (Fin 2 × Fin 2 × Fin 2)) => σ.m (i,x) (i,y))
    coherent_dephase
  simp only [pointerDephase_apply,quantum_cq_blocks,ite_true] at hb
  have hc := conditional_weighted_apply coherentDensity i x y
  rw [coherent_prior] at hc
  exact mul_left_cancel₀ hp (hc.trans hb)

theorem coherent_measurement_deficit :
    measurementDeficit coherentPrior coherentRecords
      coordinatePOVM coordinatePOVM coordinatePOVM = 0 := by
  have hm : measuredInformation coherentPrior basisRecord coordinatePOVM = Hₛ coherentPrior := by
    unfold measuredInformation readoutState
    simp only [basisRecord,coordinatePOVM_measure]
    exact (cq_mutualInfo_eq_pointerEntropy_iff coherentPrior basisRecord).mpr
      (fun i j hij _ _ => basisRecord_orthogonal i j hij)
  simp only [measurementDeficit,coherentRecords,MState.traceRight_prod_eq,
    MState.traceLeft_prod_eq,hm,sub_self,zero_add]

theorem coherent_full_state_control :
    quantumConditionalCorrelation coherentPrior coherentRecords = 0 ∧
    measurementDeficit coherentPrior coherentRecords
      coordinatePOVM coordinatePOVM coordinatePOVM = 0 ∧
    0 < dephasingGap coherentDensity ∧
    0 < TrDistance
      (decodedJointEmbedding coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM coherentDensity)
      (decodedReference coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM) ∧
    TrDistance
      (decodedJointEmbedding coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM coherentDensity)
      (decodedReference coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM) =
        TrDistance coherentDensity (pointerDephase coherentDensity) ∧
    TrDistance
      (decodedJointEmbedding coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM coherentDensity)
      (decodedReference coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM) ≤ Real.sqrt (Real.binEntropy (9/25)) ∧
    Real.sqrt (Real.binEntropy (9/25)) < 1 := by
  have hC := coherent_control.2.2.2.2.2.1
  have hr : decodedJointEmbedding coherentPrior coherentRecords
      coordinatePOVM coordinatePOVM coordinatePOVM (pointerDephase coherentDensity) =
      decodedReference coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM := by
    rw [coherent_dephase,decodedJointEmbedding_cq]
    exact decoded_zero_cost _ _ _ _ _ hC coherent_measurement_deficit
  have hd : TrDistance
      (decodedJointEmbedding coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM coherentDensity)
      (decodedReference coherentPrior coherentRecords
        coordinatePOVM coordinatePOVM coordinatePOVM) =
        TrDistance coherentDensity (pointerDephase coherentDensity) := by
    rw [← hr,decodedJointEmbedding_distance]
  refine ⟨hC,coherent_measurement_deficit,coherent_control.1,?_,hd,?_,?_⟩
  · rw [hd]; exact coherent_control.2.2.1
  · rw [hd,← coherent_gap]; exact coherent_control.2.2.2.1
  · rw [← coherent_gap]; exact coherent_control.2.1

theorem coherent_original_correlation_control :
    LocalPointerFixed coherentDensity ∧
    conditionalTotalCorrelation coherentDensity = Real.binEntropy (9/25) ∧
    FixedPointerSBS3 (pointerPrior coherentDensity)
      (decodedReference (pointerPrior coherentDensity) (pointerConditional coherentDensity)
        coordinatePOVM coordinatePOVM coordinatePOVM) := by
  exact ⟨coherent_local_fixed,
    by simpa [coherentPrior,Hₛ_coin] using coherent_conditionalTotalCorrelation,
    (locally_fixed_isometricSBS_approximation coherentDensity coherent_local_fixed
      coordinatePOVM coordinatePOVM coordinatePOVM).1⟩

open SpectrumBroadcastIndependenceBoundary in
theorem parity_full_state_control :
    dephasingGap (cqState fairWeights conditionalState) = 0 ∧
    measurementDeficit fairWeights conditionalState recordPOVM recordPOVM recordPOVM = 0 ∧
    quantumConditionalCorrelation fairWeights conditionalState = (1/2 : ℝ)*Real.log 2 ∧
    0 < TrDistance (decodedJointEmbedding fairWeights conditionalState
      recordPOVM recordPOVM recordPOVM (cqState fairWeights conditionalState))
      (decodedReference fairWeights conditionalState recordPOVM recordPOVM recordPOVM) := by
  rw [decodedJointEmbedding_cq]
  exact ⟨(dephasingGap_zero_iff _).mpr (pointerDephase_cq _ _).symm,parity_isometric_control⟩

theorem noisy_full_state_control (t : Prob) (ht : 0 < (t : ℝ)) (ht1 : (t : ℝ) < 1) :
    dephasingGap (cqState fairWeights (noisyTriple t)) = 0 ∧
    quantumConditionalCorrelation fairWeights (noisyTriple t) = 0 ∧
    measurementDeficit fairWeights (noisyTriple t)
      coordinatePOVM coordinatePOVM coordinatePOVM = 3*Real.binEntropy (t : ℝ) ∧
    (∀ i, (noisyBinary t i).M.supportProj = 1) ∧
    0 < measurementDeficit fairWeights (noisyTriple t)
      coordinatePOVM coordinatePOVM coordinatePOVM ∧
    TrDistance (decodedJointEmbedding fairWeights (noisyTriple t)
      coordinatePOVM coordinatePOVM coordinatePOVM (cqState fairWeights (noisyTriple t)))
      (decodedReference fairWeights (noisyTriple t)
        coordinatePOVM coordinatePOVM coordinatePOVM) ≤ Real.sqrt (3*Real.binEntropy (t : ℝ)) := by
  rw [decodedJointEmbedding_cq]
  have h := noisyTriple_control t ht ht1
  exact ⟨(dephasingGap_zero_iff _).mpr (pointerDephase_cq _ _).symm,
    noisyTriple_correlation t,noisyTriple_deficit t,h.1,h.2.1,h.2.2.2⟩

theorem noisy_full_state_distance_tendsto :
    Filter.Tendsto (fun t : Prob =>
      TrDistance (decodedJointEmbedding fairWeights (noisyTriple t)
        coordinatePOVM coordinatePOVM coordinatePOVM (cqState fairWeights (noisyTriple t)))
        (decodedReference fairWeights (noisyTriple t) coordinatePOVM coordinatePOVM coordinatePOVM))
      (nhds 0) (nhds 0) := by
  simpa only [decodedJointEmbedding_cq] using noisyTriple_distance_tendsto

theorem mixed_full_state_control :
    (∀ i, (blockRecord i).m*(blockRecord i).m ≠ (blockRecord i).m) ∧
    ∃ Λ : POVM (Fin 3) (Fin 3 × Fin 2),
      decodedJointEmbedding (ProbDistribution.uniform : ProbDistribution (Fin 3))
        mixedTriple Λ Λ Λ (cqState ProbDistribution.uniform mixedTriple) =
        decodedReference ProbDistribution.uniform mixedTriple Λ Λ Λ := by
  simpa only [decodedJointEmbedding_cq] using mixed_isometric_control

assert_pure_kernel pointerConditional_cq_positive
assert_pure_kernel canonical_correlation_cq
assert_pure_kernel coherent_conditionals
assert_pure_kernel coherent_measurement_deficit
assert_pure_kernel coherent_full_state_control
assert_pure_kernel coherent_original_correlation_control
assert_pure_kernel parity_full_state_control
assert_pure_kernel noisy_full_state_control
assert_pure_kernel noisy_full_state_distance_tendsto
assert_pure_kernel mixed_full_state_control

theorem inactive_canonical_conditionals :
    pointerConditional (cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks) =
      fun _ => inactiveQuantumBlocks 0 := by
  have hm : (cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks).traceLeft =
      inactiveQuantumBlocks 0 := by
    apply MState.ext_m
    ext x y
    change (ensembleMean (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks).m x y = _
    rw [ensembleMean_apply]
    simp [Fin.sum_univ_two,ProbDistribution.constant]
  funext i
  fin_cases i
  · exact pointerConditional_cq_active _ _ _ (by rw [ProbDistribution.constant_eq]; simp)
  · simpa [pointerConditional,pointerPrior_cq,ProbDistribution.constant_eq] using hm

theorem inactive_canonical_distinct :
    pointerConditional (cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks) 1 ≠
      inactiveQuantumBlocks 1 := by
  rw [inactive_canonical_conditionals]
  intro he
  have hzero : totalCorrelation (inactiveQuantumBlocks 0) = 0 := by
    simp [inactiveQuantumBlocks,totalCorrelation_product]
  have hpos := inactive_entanglement_saturation_control.2.2.1
  rw [← he,hzero] at hpos
  exact (lt_irrefl 0) hpos

theorem inactive_fallback_embedding (V : Matrix e (Fin 2 × Fin 2 × Fin 2) ℂ)
    (hV : Vᴴ * V = 1) :
    pointerConditional (pointerEmbedding V hV
      (cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks)) 1 =
      embedState V hV (inactiveQuantumBlocks 0) := by
  rw [pointerConditional_embedding,inactive_canonical_conditionals]

theorem inactive_full_state_control :
    let ρ := cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks
    let p := pointerPrior ρ
    let τ := pointerConditional ρ
    FixedPointerSBS3 p (decodedReference p τ coordinatePOVM coordinatePOVM coordinatePOVM) ∧
      decodedJointEmbedding p τ coordinatePOVM coordinatePOVM coordinatePOVM ρ =
        decodedReference p τ coordinatePOVM coordinatePOVM coordinatePOVM := by
  dsimp only
  let ρ := cqState (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks
  have hg : dephasingGap ρ = 0 :=
    (dephasingGap_zero_iff _).mpr (pointerDephase_cq _ _).symm
  have hc : quantumConditionalCorrelation (pointerPrior ρ) (pointerConditional ρ) = 0 :=
    (canonical_correlation_cq _ _).trans inactive_entanglement_saturation_control.2.1
  have hd : measurementDeficit (pointerPrior ρ) (pointerConditional ρ)
      coordinatePOVM coordinatePOVM coordinatePOVM = 0 := by
    change measurementDeficit (pointerPrior (cqState _ _)) _ _ _ _ = 0
    rw [pointerPrior_cq]
    simp only [measurementDeficit,Hₛ_constant_eq_zero,deterministic_prior_control,sub_self,zero_add]
  obtain ⟨hs,ht⟩ := arbitrary_isometricSBS_approximation ρ
    coordinatePOVM coordinatePOVM coordinatePOVM
  refine ⟨hs,(_root_.traceDistance_eq_zero_iff _ _).mp (le_antisymm ?_ ?_)⟩
  · simpa only [hg,hc,hd,Real.sqrt_zero,zero_add] using ht
  · exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) (Matrix.traceNorm_nonneg _)

assert_pure_kernel inactive_canonical_conditionals
assert_pure_kernel inactive_canonical_distinct
assert_pure_kernel inactive_fallback_embedding
assert_pure_kernel inactive_full_state_control
assert_pure_kernel FiniteQuantumPOVMOrthogonalization.original_dimension_boundary

end PhysProof.QuantumDarwinism.SpectrumBroadcastGeneralStateApproximation
end
