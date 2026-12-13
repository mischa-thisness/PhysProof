import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumHolevoSaturation

/-! Actual pointer dephasing and SBS — Actual projective dephasing, zero-safe conditional states, and quantum entropy control. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder
open HermitianMat

namespace PhysProof.QuantumDarwinism.SpectrumBroadcastPointerDephasing
open FiniteQuantumRecordDiscrimination FiniteQuantumRecordNondisturbance
open SpectrumBroadcastQuantumCriterion SpectrumBroadcastQuantumApproximation
open FiniteQuantumHolevoSaturation SpectrumBroadcastDiagonalCriterion

variable {ι d : Type*} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

def pointerProjection (i : ι) : HermitianMat (ι × d) ℂ :=
  diagonal ℂ (fun z => if z.1 = i then 1 else 0)

theorem pointer_left_apply (i s t : ι) (x y : d) (X : Matrix (ι × d) (ι × d) ℂ) :
    ((pointerProjection (d := d) i).mat * X) (s,x) (t,y) =
      if s = i then X (s,x) (t,y) else 0 := by
  by_cases h : s = i <;> simp [pointerProjection, diagonal_mat, Matrix.diagonal_mul, h]

theorem pointer_right_apply (i s t : ι) (x y : d) (X : Matrix (ι × d) (ι × d) ℂ) :
    (X * (pointerProjection (d := d) i).mat) (s,x) (t,y) =
      if t = i then X (s,x) (t,y) else 0 := by
  by_cases h : t = i <;> simp [pointerProjection, diagonal_mat, Matrix.mul_diagonal, h]

theorem pointer_projective (i : ι) : IsStarProjection (pointerProjection (d := d) i).mat := by
  constructor
  · ext ⟨s,x⟩ ⟨t,y⟩
    rw [pointer_left_apply]
    by_cases hs : s = i
    · simp [hs]
    · rw [if_neg hs]
      change 0 = (Matrix.diagonal
        (fun z : ι × d => ((if z.1 = i then 1 else 0 : ℝ) : ℂ))) (s,x) (t,y)
      simp [Matrix.diagonal_apply, hs]
  · exact (pointerProjection (d := d) i).H

omit [Fintype d] in
theorem pointer_sum : ∑ i : ι, pointerProjection (d := d) i = 1 := by
  have hsum : ∀ s : Finset ι,
      (∑ i ∈ s, pointerProjection (d := d) i).mat =
        ∑ i ∈ s, (pointerProjection (d := d) i).mat := fun s => by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((pointerProjection (d := d) a).mat + ·) ih
  apply HermitianMat.ext
  rw [hsum]
  ext ⟨s,x⟩ ⟨t,y⟩
  simp [pointerProjection, HermitianMat.diagonal, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.one_apply]

def pointerPOVM : POVM ι (ι × d) where
  mats := pointerProjection
  nonneg i := by
    apply zero_le_iff.mpr
    apply Matrix.PosSemidef.diagonal
    intro z
    by_cases h : z.1 = i <;> simp [h]
  normalized := pointer_sum

def pointerDephasingChannel : CPTPMap (ι × d) (ι × d) :=
  ludersChannel pointerPOVM (show ∀ j, IsStarProjection (pointerPOVM.mats j).mat from pointer_projective)

def pointerDephase (ρ : MState (ι × d)) : MState (ι × d) :=
  (pointerDephasingChannel (ι := ι) (d := d)) ρ

def pointerPrior (ρ : MState (ι × d)) : ProbDistribution ι := pointerPOVM.measure ρ

theorem pointerDephase_matrix (ρ : MState (ι × d)) :
    (pointerDephase ρ).m = ∑ i : ι, (pointerProjection (d := d) i).mat * ρ.m *
      (pointerProjection (d := d) i).mat := by
  change ((pointerDephasingChannel (ι := ι) (d := d)) ρ).m = _
  rw [CPTPMap.mat_coe_eq_apply_mat, pointerDephasingChannel, ludersChannel_map]
  simp only [effectBranch_map, pointerPOVM]

theorem pointerDephase_apply (ρ : MState (ι × d)) (s t : ι) (x y : d) :
    (pointerDephase ρ).m (s,x) (t,y) = if s = t then ρ.m (s,x) (t,y) else 0 := by
  rw [pointerDephase_matrix]
  simp only [Matrix.sum_apply, pointer_right_apply, pointer_left_apply]
  by_cases h : s = t
  · subst t
    simp
  · simp [h]

def principalBlock (ρ : MState (ι × d)) (i : ι) : HermitianMat d ℂ :=
  ⟨ρ.m.submatrix (fun x => (i,x)) (fun x => (i,x)), ρ.Hermitian.submatrix _⟩

theorem principalBlock_nonneg (ρ : MState (ι × d)) (i : ι) :
    0 ≤ principalBlock ρ i := zero_le_iff.mpr (ρ.psd.submatrix _)

theorem principalBlock_trace (ρ : MState (ι × d)) (i : ι) :
    (principalBlock ρ i).trace = (pointerPrior ρ i : ℝ) := by
  change (principalBlock ρ i).trace = ⟪pointerProjection i, ρ.M⟫
  rw [trace_eq_re_trace, inner_eq_re_trace]
  congr 1
  change (∑ x, ρ.m (i,x) (i,x)) =
    ∑ z : ι × d, ((pointerProjection (d := d) i).mat * ρ.m) z z
  simp_rw [Fintype.sum_prod_type, pointer_left_apply]
  simp

theorem principalBlock_zero (ρ : MState (ι × d)) (i : ι) (hi : pointerPrior ρ i = 0) :
    principalBlock ρ i = 0 := by
  apply le_antisymm _ (principalBlock_nonneg ρ i)
  simpa [principalBlock_trace, hi] using le_trace_smul_one (principalBlock_nonneg ρ i)

def pointerConditional (ρ : MState (ι × d)) (i : ι) : MState d :=
  if hi : pointerPrior ρ i ≠ 0 then
    { M := (pointerPrior ρ i : ℝ)⁻¹ • principalBlock ρ i
      nonneg := smul_nonneg (inv_nonneg.mpr (pointerPrior ρ i).2.1) (principalBlock_nonneg ρ i)
      tr := by rw [trace_smul, principalBlock_trace, inv_mul_cancel₀ (Prob.zero_lt_coe hi).ne'] }
  else ρ.traceLeft

theorem conditional_weighted (ρ : MState (ι × d)) (i : ι) :
    (pointerPrior ρ i : ℝ) • (pointerConditional ρ i).M = principalBlock ρ i := by
  unfold pointerConditional
  split_ifs with hi
  · simp only [smul_smul, mul_inv_cancel₀ (Prob.zero_lt_coe hi).ne', one_smul]
  · have hz := not_ne_iff.mp hi
    simp [hz, principalBlock_zero ρ i hz]

theorem conditional_weighted_apply (ρ : MState (ι × d)) (i : ι) (x y : d) :
    (pointerPrior ρ i : ℂ) * (pointerConditional ρ i).m x y = ρ.m (i,x) (i,y) := by
  have h := congrArg (fun A : HermitianMat d ℂ => A.mat x y) (conditional_weighted ρ i)
  change ((pointerPrior ρ i : ℝ) • (pointerConditional ρ i).m) x y = ρ.m (i,x) (i,y) at h
  simpa only [Matrix.smul_apply, Complex.real_smul] using h

theorem pointerDephase_eq_cq (ρ : MState (ι × d)) :
    pointerDephase ρ = cqState (pointerPrior ρ) (pointerConditional ρ) := by
  apply MState.ext_m
  ext ⟨s,x⟩ ⟨t,y⟩
  rw [pointerDephase_apply, quantum_cq_blocks]
  split_ifs with h
  · subst t
    exact (conditional_weighted_apply ρ s x y).symm
  · rfl

theorem pointerDephase_cq (p : ProbDistribution ι) (τ : ι → MState d) :
    pointerDephase (cqState p τ) = cqState p τ := by
  apply MState.ext_m
  ext ⟨s,x⟩ ⟨t,y⟩
  rw [pointerDephase_apply, quantum_cq_blocks]
  split_ifs <;> rfl

theorem pointerDephase_idempotent (ρ : MState (ι × d)) :
    pointerDephase (pointerDephase ρ) = pointerDephase ρ := by
  rw [pointerDephase_eq_cq ρ, pointerDephase_cq]

theorem principalBlock_cq (p : ProbDistribution ι) (τ : ι → MState d) (i : ι) :
    principalBlock (FiniteQuantumRecordNondisturbance.cqState p τ) i = (p i : ℝ) • (τ i).M := by
  apply HermitianMat.ext
  ext x y
  change (FiniteQuantumRecordNondisturbance.cqState p τ).m (i,x) (i,y) = _
  rw [quantum_cq_blocks, if_pos rfl]
  change (p i : ℂ) * (τ i).m x y = (p i : ℝ) • (τ i).m x y
  simp [Complex.real_smul]

theorem pointerPrior_cq (p : ProbDistribution ι) (τ : ι → MState d) :
    pointerPrior (FiniteQuantumRecordNondisturbance.cqState p τ) = p := by
  ext i
  change (pointerPrior (FiniteQuantumRecordNondisturbance.cqState p τ) i : ℝ) = (p i : ℝ)
  rw [← principalBlock_trace, principalBlock_cq, trace_smul, (τ i).tr, mul_one]

theorem inactive_fallback_irrelevant (ρ : MState (ι × d)) (i : ι)
    (hi : pointerPrior ρ i = 0) (σ : MState d) :
    (pointerPrior ρ i : ℝ) • σ.M = principalBlock ρ i := by
  simp [hi, principalBlock_zero ρ i hi]

theorem pointerDephase_conj (ρ : MState (ι × d)) :
    (pointerDephase ρ).M = ∑ i : ι, ρ.M.conj (pointerProjection (d := d) i).mat := by
  apply HermitianMat.ext
  rw [mat_finset_sum]
  simpa only [MState.mat_M, conj_apply_mat, conjTranspose_mat] using pointerDephase_matrix ρ

theorem pointerDephase_kernel_le (ρ : MState (ι × d)) :
    (pointerDephase ρ).M.ker ≤ ρ.M.ker := by
  intro v hv
  rw [pointerDephase_conj, mem_ker_iff_mulVec_zero, mat_finset_sum] at hv
  have hvsum : ∑ i : ι, (pointerProjection (d := d) i).mat *ᵥ v.ofLp = v.ofLp := by
    rw [← Matrix.sum_mulVec, ← mat_finset_sum, pointer_sum, mat_one, Matrix.one_mulVec]
  have hterm : ∀ i : ι, ρ.m *ᵥ ((pointerProjection (d := d) i).mat *ᵥ v.ofLp) = 0 := by
    have hdot : ∑ i : ι, (star v.ofLp ⬝ᵥ
        ((ρ.M.conj (pointerProjection (d := d) i).mat).mat *ᵥ v.ofLp)).re = 0 := by
      have h0 : star v.ofLp ⬝ᵥ ((∑ i : ι, (ρ.M.conj (pointerProjection (d := d) i).mat).mat) *ᵥ v.ofLp) = 0 := by
        rw [hv, dotProduct_zero]
      rw [Matrix.sum_mulVec, dotProduct_sum] at h0
      simpa only [Complex.re_sum, Complex.zero_re] using congrArg Complex.re h0
    have hnn : ∀ i ∈ (Finset.univ : Finset ι),
        0 ≤ (star v.ofLp ⬝ᵥ ((ρ.M.conj (pointerProjection (d := d) i).mat).mat *ᵥ v.ofLp)).re := fun i _ =>
      (Complex.le_def.mp
        ((Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (zero_le_iff.mp (conj_nonneg (pointerProjection (d := d) i).mat ρ.nonneg))).2 v.ofLp)).1
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hdot
    intro i
    have hi_re : (star v.ofLp ⬝ᵥ ((ρ.M.conj (pointerProjection (d := d) i).mat).mat *ᵥ v.ofLp)).re = 0 :=
      hzero i (Finset.mem_univ i)
    have hi_im : (star v.ofLp ⬝ᵥ ((ρ.M.conj (pointerProjection (d := d) i).mat).mat *ᵥ v.ofLp)).im = 0 := by
      have hpos :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp
          (zero_le_iff.mp (conj_nonneg (pointerProjection (d := d) i).mat ρ.nonneg))).2 v.ofLp
      exact (Complex.le_def.mp hpos).2.symm
    have hi : star ((pointerProjection (d := d) i).mat *ᵥ v.ofLp) ⬝ᵥ
        (ρ.m *ᵥ ((pointerProjection (d := d) i).mat *ᵥ v.ofLp)) = 0 := by
      have hcomplex : star v.ofLp ⬝ᵥ ((ρ.M.conj (pointerProjection (d := d) i).mat).mat *ᵥ v.ofLp) = 0 :=
        Complex.ext hi_re hi_im
      simpa only [conj_apply_mat, conjTranspose_mat, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_vecMul, Matrix.mulVec_mulVec, Matrix.mul_assoc] using hcomplex
    have hpsd_sq : ρ.M.sqrt.mat *ᵥ ((pointerProjection (d := d) i).mat *ᵥ v.ofLp) = 0 := by
      have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := by
        simpa [sq] using congrArg HermitianMat.mat (sqrt_sq ρ.nonneg)
      set w := (pointerProjection (d := d) i).mat *ᵥ v.ofLp
      have hnorm : star (ρ.M.sqrt.mat *ᵥ w) ⬝ᵥ (ρ.M.sqrt.mat *ᵥ w) = 0 := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          ρ.M.sqrt.H.eq, hsq, ← Matrix.dotProduct_mulVec]
        exact hi
      ext k
      have hsum0 : ∑ j : ι × d, ‖(ρ.M.sqrt.mat *ᵥ w) j‖ ^ 2 = 0 := by
        have hre := congrArg Complex.re hnorm
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def, Complex.conj_mul',
          ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re] at hre
        exact hre
      have hk0 : ‖(ρ.M.sqrt.mat *ᵥ w) k‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hsum0 k (Finset.mem_univ k)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hk0)
    have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := by
      simpa [sq] using congrArg HermitianMat.mat (sqrt_sq ρ.nonneg)
    rw [← hsq, ← Matrix.mulVec_mulVec, hpsd_sq, Matrix.mulVec_zero]
  rw [mem_ker_iff_mulVec_zero, ← hvsum, Matrix.mulVec_sum]
  exact Finset.sum_eq_zero fun i _ => hterm i

theorem pointer_commutes (ρ : MState (ι × d)) (i : ι) :
    Commute (pointerProjection (d := d) i).mat (pointerDephase ρ).m := by
  apply Matrix.ext
  intro ⟨s,x⟩ ⟨t,y⟩
  rw [pointer_left_apply, pointer_right_apply, pointerDephase_apply]
  by_cases hst : s = t
  · subst t; rfl
  · simp [hst]

theorem inner_dephase_of_commute (ρ : MState (ι × d)) (B : HermitianMat (ι × d) ℂ)
    (hB : ∀ i : ι, Commute (pointerProjection (d := d) i).mat B.mat) :
    ⟪(pointerDephase ρ).M,B⟫ = ⟪ρ.M,B⟫ := by
  have hfix : ∑ i : ι, (pointerProjection (d := d) i).mat * B.mat *
      (pointerProjection (d := d) i).mat = B.mat := by
    calc
      _ = ∑ i : ι, B.mat * (pointerProjection (d := d) i).mat := by
        apply Finset.sum_congr rfl
        intro i _
        rw [(hB i).eq, mul_assoc, (pointer_projective i).isIdempotentElem]
      _ = B.mat := by rw [← Finset.mul_sum, ← mat_finset_sum, pointer_sum, mat_one, mul_one]
  rw [inner_eq_re_trace, inner_eq_re_trace]
  congr 1
  change ((pointerDephase ρ).m * B.mat).trace = (ρ.m * B.mat).trace
  rw [pointerDephase_matrix, Finset.sum_mul, Matrix.trace_sum]
  calc
    _ = ∑ i : ι, (ρ.m * ((pointerProjection (d := d) i).mat * B.mat *
        (pointerProjection (d := d) i).mat)).trace := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm
        (pointerProjection (d := d) i).mat (ρ.m * (pointerProjection (d := d) i).mat * B.mat)
    _ = _ := by rw [← Matrix.trace_sum, ← Finset.mul_sum, hfix]

theorem inner_cfc_dephase (ρ : MState (ι × d)) (f : ℝ → ℝ) :
    ⟪ρ.M,(pointerDephase ρ).M.cfc f⟫ =
      ⟪(pointerDephase ρ).M,(pointerDephase ρ).M.cfc f⟫ := by
  symm
  apply inner_dephase_of_commute
  intro i
  set A := (pointerDephase ρ).M
  set P := (pointerProjection (d := d) i).mat
  set U := A.H.eigenvectorUnitary.val
  set Q := Uᴴ * P * U
  have hU1 : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp A.H.eigenvectorUnitary.property
  have hU2 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp A.H.eigenvectorUnitary.property
  have hAeq : A.mat = U * Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) * Uᴴ := by
    have h := HermitianMat.cfc_mat_eq A id
    rwa [HermitianMat.cfc_id] at h
  have hcomm : P * A.mat = A.mat * P := pointer_commutes ρ i
  have hQcomm : Q * Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) =
      Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) * Q := by
    calc Q * Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ))
        = Uᴴ * (P * (U * Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) * Uᴴ)) * U := by
          simp only [Q, Matrix.mul_assoc, hU1, Matrix.mul_one]
      _ = Uᴴ * ((U * Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) * Uᴴ) * P) * U := by
          rw [← hAeq, hcomm, hAeq]
      _ = Matrix.diagonal (fun k => (A.H.eigenvalues k : ℂ)) * Q := by
          simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ U, hU1, Matrix.one_mul]
  have hQcomm_f : Q * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) =
      Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Q := by
    ext j k
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases hjk : A.H.eigenvalues j = A.H.eigenvalues k
    · rw [hjk, mul_comm]
    · have hentry := congrFun (congrFun hQcomm j) k
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
      have hsub : ((A.H.eigenvalues k : ℂ) - (A.H.eigenvalues j : ℂ)) * Q j k = 0 := by
        linear_combination hentry
      rcases mul_eq_zero.mp hsub with h0 | h0
      · exact absurd (Complex.ofReal_injective (sub_eq_zero.mp h0)).symm hjk
      · simp [h0]
  change P * (A.cfc f).mat = (A.cfc f).mat * P
  rw [HermitianMat.cfc_mat_eq A f]
  calc P * (U * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Uᴴ)
      = U * (Q * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ))) * Uᴴ := by
        simp only [Q, Matrix.mul_assoc, ← Matrix.mul_assoc U Uᴴ, hU2, Matrix.one_mul]
    _ = U * (Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Q) * Uᴴ := by
        rw [hQcomm_f]
    _ = U * Matrix.diagonal (fun k => (f (A.H.eigenvalues k) : ℂ)) * Uᴴ * P := by
        simp only [Q, Matrix.mul_assoc, hU2, Matrix.mul_one]

def dephasingGap (ρ : MState (ι × d)) : ℝ := Sᵥₙ (pointerDephase ρ) - Sᵥₙ ρ

theorem dephasing_relative_inner (ρ : MState (ι × d)) :
    ⟪ρ.M,ρ.M.log-(pointerDephase ρ).M.log⟫ = dephasingGap ρ := by
  rw [HermitianMat.inner_sub_left, show (pointerDephase ρ).M.log =
    (pointerDephase ρ).M.cfc Real.log from rfl, inner_cfc_dephase]
  simp only [dephasingGap, Sᵥₙ_eq_neg_trace_log]
  rw [HermitianMat.inner_comm ρ.M.log ρ.M,
    HermitianMat.inner_comm (pointerDephase ρ).M.log (pointerDephase ρ).M]
  change ⟪ρ.M,ρ.M.log⟫ - ⟪(pointerDephase ρ).M,(pointerDephase ρ).M.log⟫ = _
  ring

theorem dephasingGap_nonneg (ρ : MState (ι × d)) : 0 ≤ dephasingGap ρ := by
  rw [← dephasing_relative_inner]
  exact SpectrumBroadcastQuantumCriterion.relative_inner_nonneg _ _ (pointerDephase_kernel_le ρ)

theorem dephasing_umegaki (ρ : MState (ι × d)) :
    umegakiEntropy ρ (pointerDephase ρ) = ENNReal.ofReal (dephasingGap ρ) := by
  simp only [umegakiEntropy, if_pos (pointerDephase_kernel_le ρ), dephasing_relative_inner]

theorem dephasingGap_zero_iff (ρ : MState (ι × d)) :
    dephasingGap ρ = 0 ↔ ρ = pointerDephase ρ := by
  rw [← dephasing_relative_inner]
  exact SpectrumBroadcastQuantumCriterion.relative_inner_eq_zero_iff _ _ (pointerDephase_kernel_le ρ)

theorem traceDistance_dephase_le (ρ : MState (ι × d)) :
    TrDistance ρ (pointerDephase ρ) ≤ Real.sqrt (dephasingGap ρ) := by
  have h := traceDistance_sq_le_relative_inner ρ (pointerDephase ρ) (pointerDephase_kernel_le ρ)
  rw [dephasing_relative_inner] at h
  have hs := Real.sq_sqrt (dephasingGap_nonneg ρ)
  nlinarith [Real.sqrt_nonneg (dephasingGap ρ)]

theorem state_traceDistance_triangle (ρ σ τ : MState d) :
    TrDistance ρ τ ≤ TrDistance ρ σ + TrDistance σ τ := by
  let E := projLE 0 (ρ.M-τ.M)
  have h1 := effect_inner_le_posPart (ρ.M-σ.M) E (projLE_nonneg _ _) (projLE_le_one _ _)
  have h2 := effect_inner_le_posPart (σ.M-τ.M) E (projLE_nonneg _ _) (projLE_le_one _ _)
  rw [difference_posPart_trace] at h1 h2
  have he : ⟪E,ρ.M-τ.M⟫ = TrDistance ρ τ :=
    (spectral_effect_attains _).trans (difference_posPart_trace ρ τ)
  have hd : ρ.M-τ.M = (ρ.M-σ.M)+(σ.M-τ.M) := by abel
  rw [hd, HermitianMat.inner_add_right] at he
  linarith

variable {a b c : Type*} [Fintype a] [Fintype b] [Fintype c]
  [DecidableEq a] [DecidableEq b] [DecidableEq c]

theorem sbs_fixed_by_dephase (p : ProbDistribution ι) (ρ : MState (ι × (a × b × c)))
    (h : FixedPointerSBS3 p ρ) : pointerDephase ρ = ρ := by
  obtain ⟨A,B,C,_,hblocks⟩ := h
  apply MState.ext_m
  ext ⟨s,x⟩ ⟨t,y⟩
  rw [pointerDephase_apply, hblocks]
  split_ifs <;> rfl

theorem arbitrary_state_sbs_iff (ρ : MState (ι × (a × b × c))) :
    FixedPointerSBS3 (pointerPrior ρ) ρ ↔
      dephasingGap ρ = 0 ∧ LocalInformationSaturation (pointerPrior ρ) (pointerConditional ρ) ∧
      quantumConditionalCorrelation (pointerPrior ρ) (pointerConditional ρ) = 0 := by
  constructor
  · intro h
    have he := sbs_fixed_by_dephase _ _ h
    refine ⟨(dephasingGap_zero_iff ρ).mpr he.symm,?_⟩
    apply (quantum_sbs_iff_local_saturation _ _).mp
    rwa [← pointerDephase_eq_cq, he]
  · rintro ⟨hg,hlocal,hC⟩
    have h := (quantum_sbs_iff_local_saturation _ _).mpr ⟨hlocal,hC⟩
    rwa [← pointerDephase_eq_cq, ← (dephasingGap_zero_iff ρ).mp hg] at h

theorem arbitrary_state_sbs_approximation (ρ : MState (ι × (a × b × c)))
    (h : LocalInformationSaturation (pointerPrior ρ) (pointerConditional ρ)) :
    FixedPointerSBS3 (pointerPrior ρ)
        (quantumProductReference (pointerPrior ρ) (pointerConditional ρ)) ∧
      TrDistance ρ (quantumProductReference (pointerPrior ρ) (pointerConditional ρ)) ≤
        Real.sqrt (dephasingGap ρ) +
          Real.sqrt (quantumConditionalCorrelation (pointerPrior ρ) (pointerConditional ρ)) := by
  obtain ⟨href,herr⟩ := saturation_quantum_approximation _ _ h
  rw [← pointerDephase_eq_cq] at herr
  exact ⟨href, (state_traceDistance_triangle ρ (pointerDephase ρ) _).trans
    (add_le_add (traceDistance_dephase_le ρ) herr)⟩

def coherentPrior : ProbDistribution (Fin 2) :=
  ProbDistribution.coin ⟨9/25, by constructor <;> norm_num⟩

def coherentKet : Ket (Fin 2 × (Fin 2 × Fin 2 × Fin 2)) where
  vec z := if z.1 = z.2.1 ∧ z.1 = z.2.2.1 ∧ z.1 = z.2.2.2 then
    if z.1 = 0 then (3/5 : ℂ) else 4/5 else 0
  normalized' := by
    norm_num [Fintype.sum_prod_type, Fin.sum_univ_two, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_div, Complex.normSq_ofReal]

def coherentDensity := MState.pure coherentKet

def basisRecord (i : Fin 2) := MState.ofClassical (ProbDistribution.constant i)

def coherentRecords (i : Fin 2) :=
  (basisRecord i).prod ((basisRecord i).prod (basisRecord i))

theorem coherentDensity_apply (s t : Fin 2) (x y : Fin 2 × Fin 2 × Fin 2) :
    coherentDensity.m (s,x) (t,y) =
      if (s=x.1 ∧ s=x.2.1 ∧ s=x.2.2) ∧ (t=y.1 ∧ t=y.2.1 ∧ t=y.2.2) then
        (if s=0 then (3/5 : ℂ) else 4/5) * (if t=0 then (3/5 : ℂ) else 4/5) else 0 := by
  simp only [coherentDensity, MState.pure_apply, coherentKet, Ket.apply]
  by_cases hx : s=x.1 ∧ s=x.2.1 ∧ s=x.2.2
  · by_cases hy : t=y.1 ∧ t=y.2.1 ∧ t=y.2.2
    · have hxy : (s=x.1 ∧ s=x.2.1 ∧ s=x.2.2) ∧ (t=y.1 ∧ t=y.2.1 ∧ t=y.2.2) := ⟨hx,hy⟩
      rw [if_pos hx, if_pos hy, if_pos hxy]
      split_ifs <;> norm_num [map_ofNat]
    · rw [if_pos hx, if_neg hy, if_neg (by tauto : ¬ ((s=x.1 ∧ s=x.2.1 ∧ s=x.2.2) ∧
        (t=y.1 ∧ t=y.2.1 ∧ t=y.2.2)))]
      simp
  · rw [if_neg hx, if_neg (by tauto : ¬ ((s=x.1 ∧ s=x.2.1 ∧ s=x.2.2) ∧
        (t=y.1 ∧ t=y.2.1 ∧ t=y.2.2)))]
    simp

set_option maxHeartbeats 800000 in
theorem coherent_dephase : pointerDephase coherentDensity =
    FiniteQuantumRecordNondisturbance.cqState coherentPrior coherentRecords := by
  apply MState.ext_m
  ext ⟨s,x₁,x₂,x₃⟩ ⟨t,y₁,y₂,y₃⟩
  rw [pointerDephase_apply, coherentDensity_apply, quantum_cq_blocks]
  simp only [coherentRecords, SpectrumBroadcastIndependenceBoundary.prod_apply,
    basisRecord, SpectrumBroadcastIndependenceBoundary.classical_apply]
  fin_cases s <;> fin_cases t <;> fin_cases x₁ <;> fin_cases x₂ <;> fin_cases x₃ <;>
    fin_cases y₁ <;> fin_cases y₂ <;> fin_cases y₃ <;>
    norm_num [coherentPrior, ProbDistribution.coin, ProbDistribution.constant]

theorem coherent_prior : pointerPrior coherentDensity = coherentPrior := by
  have h : pointerPrior (pointerDephase coherentDensity) = pointerPrior coherentDensity := by
    rw [pointerDephase_eq_cq, pointerPrior_cq]
  rw [coherent_dephase, pointerPrior_cq] at h
  exact h.symm

theorem basisRecord_pure (i : Fin 2) : basisRecord i = MState.pure (Ket.basis i) := by
  apply MState.ext_m
  ext x y
  simp only [basisRecord, SpectrumBroadcastIndependenceBoundary.classical_apply,
    MState.pure_apply, Ket.basis, Ket.apply]
  fin_cases i <;> fin_cases x <;> fin_cases y <;> norm_num [ProbDistribution.constant]

theorem coherentRecords_entropy (i : Fin 2) : Sᵥₙ (coherentRecords i) = 0 := by
  simp only [coherentRecords, basisRecord_pure, ← MState.pure_prod_pure, Sᵥₙ_of_pure_zero]

theorem coherent_gap : dephasingGap coherentDensity = Real.binEntropy (9/25) := by
  rw [dephasingGap, coherent_dephase, cq_entropy]
  simp [coherentDensity, Sᵥₙ_of_pure_zero, coherentRecords_entropy, coherentPrior, Hₛ_coin]

theorem coherent_commutator :
    (coherentDensity.m * (pointerDephase coherentDensity).m -
      (pointerDephase coherentDensity).m * coherentDensity.m) (0,0,0,0) (1,1,1,1) =
        (84/625 : ℂ) := by
  simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [pointerDephase_apply, coherentDensity_apply]
  norm_num [Fin.sum_univ_two]

theorem basisRecord_orthogonal (i j : Fin 2) (h : i ≠ j) :
    (basisRecord i).m * (basisRecord j).m = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Fin.sum_univ_two, basisRecord,
    SpectrumBroadcastIndependenceBoundary.classical_apply, Matrix.zero_apply]
  fin_cases i <;> fin_cases j <;> fin_cases x <;> fin_cases y <;>
    simp_all [ProbDistribution.constant]

theorem coherent_dephase_sbs : FixedPointerSBS3 coherentPrior (pointerDephase coherentDensity) := by
  rw [coherent_dephase]
  refine ⟨basisRecord,basisRecord,basisRecord,?_,?_⟩
  · intro i j _ _ hij
    exact ⟨basisRecord_orthogonal i j hij,basisRecord_orthogonal i j hij,
      basisRecord_orthogonal i j hij⟩
  · exact (quantum_cq_product_blocks_iff _ _ _ _ _).mpr (fun _ _ => rfl)

theorem coherent_control :
    0 < dephasingGap coherentDensity ∧
    Real.sqrt (dephasingGap coherentDensity) < 1 ∧
    0 < TrDistance coherentDensity (pointerDephase coherentDensity) ∧
    TrDistance coherentDensity (pointerDephase coherentDensity) ≤
      Real.sqrt (dephasingGap coherentDensity) ∧
    LocalInformationSaturation coherentPrior coherentRecords ∧
    quantumConditionalCorrelation coherentPrior coherentRecords = 0 ∧
    ¬ FixedPointerSBS3 coherentPrior coherentDensity := by
  have hg : 0 < dephasingGap coherentDensity := by
    rw [coherent_gap]
    exact Real.binEntropy_pos (by norm_num) (by norm_num)
  have hl : dephasingGap coherentDensity < 1 := by
    rw [coherent_gap]
    have hb := Real.binEntropy_lt_log_two.mpr (by norm_num : (9/25 : ℝ) ≠ 2⁻¹)
    have hn := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have he : coherentDensity ≠ pointerDephase coherentDensity := by
    intro h
    exact hg.ne' ((dephasingGap_zero_iff _).mpr h)
  have ht : 0 < TrDistance coherentDensity (pointerDephase coherentDensity) :=
    lt_of_le_of_ne (mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _))
      (Ne.symm (mt (_root_.traceDistance_eq_zero_iff _ _).mp he))
  have hc := (quantum_sbs_iff_local_saturation _ _).mp
    (coherent_dephase ▸ coherent_dephase_sbs)
  refine ⟨hg,?_,ht,traceDistance_dephase_le _,hc.1,hc.2,?_⟩
  · nlinarith [Real.sq_sqrt (le_of_lt hg), Real.sqrt_nonneg (dephasingGap coherentDensity)]
  · intro h
    exact he (sbs_fixed_by_dephase _ _ h).symm

open SpectrumBroadcastIndependenceBoundary in
theorem parity_control :
    dephasingGap (FiniteQuantumRecordNondisturbance.cqState fairWeights conditionalState) = 0 ∧
    LocalInformationSaturation fairWeights conditionalState ∧
    0 < quantumConditionalCorrelation fairWeights conditionalState ∧
    ¬ FixedPointerSBS3 fairWeights
      (FiniteQuantumRecordNondisturbance.cqState fairWeights conditionalState) := by
  exact ⟨(dephasingGap_zero_iff _).mpr (pointerDephase_cq _ _).symm,
    parity_saturation_without_sbs.1,parity_saturation_without_sbs.2.2.1,
    parity_saturation_without_sbs.2.2.2.2⟩

theorem mixed_control :
    dephasingGap (FiniteQuantumRecordNondisturbance.cqState
      (ProbDistribution.uniform : ProbDistribution (Fin 3)) mixedTriple) = 0 ∧
    FixedPointerSBS3 (ProbDistribution.uniform : ProbDistribution (Fin 3))
      (FiniteQuantumRecordNondisturbance.cqState ProbDistribution.uniform mixedTriple) ∧
    ∀ i, (FiniteQuantumPerfectRecords.blockRecord i).m *
      (FiniteQuantumPerfectRecords.blockRecord i).m ≠
        (FiniteQuantumPerfectRecords.blockRecord i).m :=
  ⟨(dephasingGap_zero_iff _).mpr (pointerDephase_cq _ _).symm,
    three_mixed_sbs_control.1,FiniteQuantumPerfectRecords.blockRecord_mixed⟩

theorem inactive_control :
    principalBlock (FiniteQuantumRecordNondisturbance.cqState
      (ProbDistribution.constant (0 : Fin 2)) inactiveQuantumBlocks) 1 = 0 ∧
    0 < totalCorrelation (inactiveQuantumBlocks 1) ∧
    (inactiveQuantumBlocks 0).traceRight.m * (inactiveQuantumBlocks 1).traceRight.m ≠ 0 := by
  refine ⟨?_,inactive_entanglement_saturation_control.2.2⟩
  apply principalBlock_zero
  rw [pointerPrior_cq]
  apply Prob.ext
  simp [ProbDistribution.constant, ProbDistribution.mk'_coe]

assert_pure_kernel pointerProjection
assert_pure_kernel pointer_left_apply
assert_pure_kernel pointer_right_apply
assert_pure_kernel pointer_projective
assert_pure_kernel pointer_sum
assert_pure_kernel pointerPOVM
assert_pure_kernel pointerDephasingChannel
assert_pure_kernel pointerDephase
assert_pure_kernel pointerPrior
assert_pure_kernel pointerDephase_matrix
assert_pure_kernel pointerDephase_apply
assert_pure_kernel principalBlock
assert_pure_kernel principalBlock_nonneg
assert_pure_kernel principalBlock_trace
assert_pure_kernel principalBlock_zero
assert_pure_kernel pointerConditional
assert_pure_kernel conditional_weighted
assert_pure_kernel conditional_weighted_apply
assert_pure_kernel pointerDephase_eq_cq
assert_pure_kernel pointerDephase_cq
assert_pure_kernel pointerDephase_idempotent
assert_pure_kernel principalBlock_cq
assert_pure_kernel pointerPrior_cq
assert_pure_kernel inactive_fallback_irrelevant
assert_pure_kernel pointerDephase_conj
assert_pure_kernel pointerDephase_kernel_le
assert_pure_kernel pointer_commutes
assert_pure_kernel inner_dephase_of_commute
assert_pure_kernel inner_cfc_dephase
assert_pure_kernel dephasingGap
assert_pure_kernel dephasing_relative_inner
assert_pure_kernel dephasingGap_nonneg
assert_pure_kernel dephasing_umegaki
assert_pure_kernel dephasingGap_zero_iff
assert_pure_kernel traceDistance_dephase_le
assert_pure_kernel state_traceDistance_triangle
assert_pure_kernel sbs_fixed_by_dephase
assert_pure_kernel arbitrary_state_sbs_iff
assert_pure_kernel arbitrary_state_sbs_approximation
assert_pure_kernel coherentPrior
assert_pure_kernel coherentKet
assert_pure_kernel coherentDensity
assert_pure_kernel basisRecord
assert_pure_kernel coherentRecords
assert_pure_kernel coherentDensity_apply
assert_pure_kernel coherent_dephase
assert_pure_kernel coherent_prior
assert_pure_kernel basisRecord_pure
assert_pure_kernel coherentRecords_entropy
assert_pure_kernel coherent_gap
assert_pure_kernel coherent_commutator
assert_pure_kernel basisRecord_orthogonal
assert_pure_kernel coherent_dephase_sbs
assert_pure_kernel coherent_control
assert_pure_kernel parity_control
assert_pure_kernel mixed_control
assert_pure_kernel inactive_control

end PhysProof.QuantumDarwinism.SpectrumBroadcastPointerDephasing
