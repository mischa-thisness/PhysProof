import PhysProof.Foundations.QuantumDarwinism.FiniteQuantumPOVMInformation
import PhysProof.Foundations.QuantumDarwinism.SpectrumBroadcastInformationLoss

/-! Decoherence from an Environment Record — In finite dimension, a measurement on the environment that finds the pointer value with error ε bounds the off-diagonal entries of the system by √(p_i p_j) · 2√(ε(1-ε)); the bound is attained. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker
open HermitianMat

namespace PhysProof.QuantumDarwinism.EnvironmentRecordDecoherence
open SpectrumBroadcastPointerDephasing SpectrumBroadcastInformationLoss
open FiniteQuantumPOVMInformation

universe u

variable {ι d a b : Type u} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  [Fintype d] [DecidableEq d] [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

def pointerBlock (ρ : MState (ι × d)) (i j : ι) : Matrix d d ℂ :=
  ρ.m.submatrix (fun x => (i, x)) (fun y => (j, y))

omit [Fintype ι] [DecidableEq ι] in
theorem norm_entry_le_sqrt_mul_sqrt {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (i j : ι) :
    ‖M i j‖ ≤ √(M i i).re * √(M j j).re := by
  have hdet := (hM.submatrix ![i, j]).det_nonneg
  have hji : M j i = star (M i j) := (hM.isHermitian.apply j i).symm
  have hi : 0 ≤ M i i := hM.diag_nonneg
  have hj : 0 ≤ M j j := hM.diag_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hji,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq] at hdet
  have hre := (Complex.le_def.mp hdet).1
  have hii := (Complex.le_def.mp hi).2
  have hjj := (Complex.le_def.mp hj).2
  simp only [Complex.zero_im] at hii hjj
  simp only [Complex.zero_re, Complex.sub_re, Complex.mul_re, ← hii, ← hjj, mul_zero,
    sub_zero, Complex.ofReal_re] at hre
  rw [← Real.sqrt_mul (Complex.le_def.mp hi).1]
  exact Real.le_sqrt_of_sq_le (sub_nonneg.mp hre)

theorem norm_trace_pointerBlock_le (ρ : MState (ι × d)) {X : HermitianMat d ℂ} (hX : 0 ≤ X)
    (i j : ι) :
    ‖(X.mat * pointerBlock ρ i j).trace‖ ≤
      √⟪X, principalBlock ρ i⟫ * √⟪X, principalBlock ρ j⟫ := by
  let R := X.sqrt.mat
  let C : Matrix (ι × d) (ι × d) ℂ := (1 : Matrix ι ι ℂ) ⊗ₖ R
  have hR : Rᴴ * R = X.mat := by
    rw [show Rᴴ = R from X.sqrt.conjTranspose_mat]
    simpa [R, HermitianMat.mat_pow, sq] using congrArg HermitianMat.mat (sqrt_sq hX)
  have hentry : ∀ s t : ι, (ρ.M.conj C).traceRight.mat s t =
      (X.mat * pointerBlock ρ s t).trace := by
    intro s t
    have h : ∀ e : d, (C * ρ.m * Cᴴ) (s, e) (t, e) = (R * pointerBlock ρ s t * Rᴴ) e e := by
      intro e
      simp [C, pointerBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
        Matrix.kroneckerMap_apply, Finset.sum_ite_irrel, Finset.sum_mul]
    change (∑ e, (C * ρ.m * Cᴴ) (s, e) (t, e)) = _
    simp_rw [h]
    change (R * pointerBlock ρ s t * Rᴴ).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR]
  have hpsd := zero_le_iff.mp (traceRight_nonneg (conj_nonneg C ρ.nonneg))
  have h := norm_entry_le_sqrt_mul_sqrt hpsd i j
  rw [hentry, hentry, hentry] at h
  exact h

theorem inner_principalBlock (ρ : MState (ι × d)) (Λ : POVM κ d) (i : ι) (k : κ) :
    ⟪Λ.mats k, principalBlock ρ i⟫ =
      (pointerPrior ρ i : ℝ) * (Λ.measure (pointerConditional ρ i) k : ℝ) := by
  rw [← conditional_weighted, HermitianMat.inner_smul_right]
  rfl

theorem norm_reduced_le_outcome_overlap (ρ : MState (ι × d)) (Λ : POVM κ d) (i j : ι) :
    ‖ρ.traceRight.m i j‖ ≤ √((pointerPrior ρ i : ℝ) * (pointerPrior ρ j : ℝ)) *
      ∑ k, √((Λ.measure (pointerConditional ρ i) k : ℝ) *
        (Λ.measure (pointerConditional ρ j) k : ℝ)) := by
  have hsum : ρ.traceRight.m i j = ∑ k, ((Λ.mats k).mat * pointerBlock ρ i j).trace := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, ← HermitianMat.mat_finset_sum, Λ.normalized,
      HermitianMat.mat_one, Matrix.one_mul]
    rfl
  rw [hsum, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  refine (norm_trace_pointerBlock_le ρ (Λ.nonneg k) i j).trans_eq ?_
  have hi := (pointerPrior ρ i).2.1
  have hj := (pointerPrior ρ j).2.1
  have hqi := (Λ.measure (pointerConditional ρ i) k).2.1
  rw [inner_principalBlock, inner_principalBlock, ← Real.sqrt_mul (mul_nonneg hi hqi),
    ← Real.sqrt_mul (mul_nonneg hi hj)]
  congr 1
  ring

theorem outcome_overlap_le (q r : ProbDistribution ι) {i j : ι} (hij : i ≠ j) {s t : ℝ}
    (hst : s + t ≤ 1) (hq : 1 - s ≤ q i) (hr : 1 - t ≤ r j) :
    ∑ k, √((q k : ℝ) * (r k : ℝ)) ≤ √(s * (1 - t)) + √(t * (1 - s)) := by
  have hq0 : ∀ k, 0 ≤ (q k : ℝ) := fun k => (q k).2.1
  have hr0 : ∀ k, 0 ≤ (r k : ℝ) := fun k => (r k).2.1
  have hq1 : (q i : ℝ) ≤ 1 := (q i).2.2
  have hr1 : (r j : ℝ) ≤ 1 := (r j).2.2
  have hqs : (q i : ℝ) + ∑ k ∈ Finset.univ.erase i, (q k : ℝ) = 1 := by
    rw [Finset.add_sum_erase _ (fun k => (q k : ℝ)) (Finset.mem_univ i)]
    exact q.normalized'
  have hrs : (r i : ℝ) + ∑ k ∈ Finset.univ.erase i, (r k : ℝ) = 1 := by
    rw [Finset.add_sum_erase _ (fun k => (r k : ℝ)) (Finset.mem_univ i)]
    exact r.normalized'
  have hrj : (r j : ℝ) ≤ ∑ k ∈ Finset.univ.erase i, (r k : ℝ) :=
    Finset.single_le_sum (fun k _ => hr0 k) (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ.erase i) hq0 hr0
  rw [eq_sub_of_add_eq' hqs, eq_sub_of_add_eq' hrs] at hcs
  set x : ℝ := 1 - ((q i : Prob) : ℝ) with hx
  set y : ℝ := ((r i : Prob) : ℝ) with hy
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := hr0 i
  have hxs : x ≤ s := by linarith
  have hyt : y ≤ t := by linarith
  have hs0 : 0 ≤ s := hx0.trans hxs
  have ht0 : 0 ≤ t := hy0.trans hyt
  have hbin : ∑ k, √((q k : ℝ) * (r k : ℝ)) ≤ √(1 - x) * √y + √x * √(1 - y) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp_rw [Real.sqrt_mul (hq0 _)]
    rw [show 1 - x = q i by ring]
    linarith
  refine hbin.trans ?_
  rw [Real.sqrt_mul hs0, Real.sqrt_mul ht0]
  have e1 := Real.sq_sqrt hx0
  have e2 := Real.sq_sqrt hy0
  have e3 := Real.sq_sqrt (show 0 ≤ 1 - x by linarith)
  have e4 := Real.sq_sqrt (show 0 ≤ 1 - y by linarith)
  have f1 := Real.sq_sqrt hs0
  have f2 := Real.sq_sqrt ht0
  have f3 := Real.sq_sqrt (show 0 ≤ 1 - s by linarith)
  have f4 := Real.sq_sqrt (show 0 ≤ 1 - t by linarith)
  have hprod : √(1 - s) * √(1 - t) ≤ √(1 - x) * √(1 - y) :=
    mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have herr : √x * √y ≤ √s * √t :=
    mul_le_mul (Real.sqrt_le_sqrt hxs) (Real.sqrt_le_sqrt hyt)
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hpos : √s * √t ≤ √(1 - s) * √(1 - t) := by
    rw [mul_comm √(1 - s)]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsq : (√(1 - s) * √(1 - t) - √s * √t) ^ 2 ≤ (√(1 - x) * √(1 - y) - √x * √y) ^ 2 :=
    pow_le_pow_left₀ (sub_nonneg.mpr hpos) (by linarith) 2
  have hl : (√(1 - x) * √y + √x * √(1 - y)) ^ 2 =
      1 - (√(1 - x) * √(1 - y) - √x * √y) ^ 2 := by
    linear_combination (√y ^ 2 + √(1 - y) ^ 2) * (e3 + e1) + (e2 + e4)
  have hr : (√s * √(1 - t) + √t * √(1 - s)) ^ 2 =
      1 - (√(1 - s) * √(1 - t) - √s * √t) ^ 2 := by
    linear_combination (√t ^ 2 + √(1 - t) ^ 2) * (f3 + f1) + (f2 + f4)
  exact le_of_sq_le_sq (by rw [hl, hr]; linarith) (by positivity)

theorem norm_reduced_le_of_record_errors (ρ : MState (ι × d)) (Λ : POVM ι d) {i j : ι}
    (hij : i ≠ j) {s t : ℝ} (hst : s + t ≤ 1)
    (hi : pointerPrior ρ i ≠ 0 → 1 - s ≤ Λ.measure (pointerConditional ρ i) i)
    (hj : pointerPrior ρ j ≠ 0 → 1 - t ≤ Λ.measure (pointerConditional ρ j) j) :
    ‖ρ.traceRight.m i j‖ ≤ √((pointerPrior ρ i : ℝ) * (pointerPrior ρ j : ℝ)) *
      (√(s * (1 - t)) + √(t * (1 - s))) := by
  have h := norm_reduced_le_outcome_overlap ρ Λ i j
  by_cases hpi : pointerPrior ρ i = 0
  · simpa [hpi] using h
  by_cases hpj : pointerPrior ρ j = 0
  · simpa [hpj] using h
  exact h.trans (mul_le_mul_of_nonneg_left (outcome_overlap_le _ _ hij hst (hi hpi) (hj hpj))
    (Real.sqrt_nonneg _))

theorem norm_reduced_le_of_record_error (ρ : MState (ι × d)) (Λ : POVM ι d) {i j : ι}
    (hij : i ≠ j) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hi : pointerPrior ρ i ≠ 0 → 1 - ε ≤ Λ.measure (pointerConditional ρ i) i)
    (hj : pointerPrior ρ j ≠ 0 → 1 - ε ≤ Λ.measure (pointerConditional ρ j) j) :
    ‖ρ.traceRight.m i j‖ ≤ √((pointerPrior ρ i : ℝ) * (pointerPrior ρ j : ℝ)) *
      (2 * √(ε * (1 - ε))) := by
  rw [two_mul]
  exact norm_reduced_le_of_record_errors ρ Λ hij (by linarith) hi hj

theorem reduced_entry_eq_zero_of_record (ρ : MState (ι × d)) (Λ : POVM ι d) {i j : ι}
    (hij : i ≠ j)
    (hi : pointerPrior ρ i ≠ 0 → (Λ.measure (pointerConditional ρ i) i : ℝ) = 1)
    (hj : pointerPrior ρ j ≠ 0 → (Λ.measure (pointerConditional ρ j) j : ℝ) = 1) :
    ρ.traceRight.m i j = 0 := by
  have h := norm_reduced_le_of_record_error ρ Λ hij (ε := 0) (by norm_num)
    (fun h => by rw [hi h, sub_zero]) (fun h => by rw [hj h, sub_zero])
  exact norm_le_zero_iff.mp (by simpa using h)

theorem reduced_eq_classical_of_record (ρ : MState (ι × d)) (Λ : POVM ι d)
    (h : ∀ i, pointerPrior ρ i ≠ 0 → (Λ.measure (pointerConditional ρ i) i : ℝ) = 1) :
    ρ.traceRight = MState.ofClassical (pointerPrior ρ) := by
  apply MState.ext_m
  ext i j
  rw [SpectrumBroadcastIndependenceBoundary.classical_apply]
  split_ifs with hij
  · subst j
    exact pointerPrior_diagonal ρ i
  · exact reduced_entry_eq_zero_of_record ρ Λ hij (h i) (h j)

theorem dephase_traceRight_of_record (ρ : MState (ι × d)) (Λ : POVM ι d)
    (h : ∀ i, pointerPrior ρ i ≠ 0 → (Λ.measure (pointerConditional ρ i) i : ℝ) = 1) :
    (pointerDephase ρ).traceRight = ρ.traceRight := by
  rw [dephase_traceRight, reduced_eq_classical_of_record ρ Λ h]

theorem pointerPrior_fragment (ρ : MState (ι × (a × b))) :
    pointerPrior ρ.assoc'.traceRight = pointerPrior ρ := by
  apply ProbDistribution.ext
  intro i
  apply Prob.ext
  apply Complex.ofReal_injective
  rw [← pointerPrior_diagonal, ← pointerPrior_diagonal, MState.traceRight_right_assoc']

theorem pointerConditional_fragment (ρ : MState (ι × (a × b))) {i : ι}
    (hi : pointerPrior ρ i ≠ 0) :
    pointerConditional ρ.assoc'.traceRight i = (pointerConditional ρ i).traceRight := by
  apply MState.ext_m
  ext x y
  have hp : (pointerPrior ρ i : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Prob.zero_lt_coe hi).ne'
  apply mul_left_cancel₀ hp
  have h := conditional_weighted_apply ρ.assoc'.traceRight i x y
  rw [pointerPrior_fragment] at h
  rw [h]
  change (∑ z, ρ.m (i, (x, z)) (i, (y, z))) =
    (pointerPrior ρ i : ℂ) * ∑ z, (pointerConditional ρ i).m (x, z) (y, z)
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => (conditional_weighted_apply ρ i (x, z) (y, z)).symm

theorem reduced_eq_classical_of_fragment_record (ρ : MState (ι × (a × b))) (Λ : POVM ι a)
    (h : ∀ i, pointerPrior ρ i ≠ 0 →
      (Λ.measure (pointerConditional ρ i).traceRight i : ℝ) = 1) :
    ρ.traceRight = MState.ofClassical (pointerPrior ρ) := by
  rw [← MState.traceRight_right_assoc', ← pointerPrior_fragment]
  refine reduced_eq_classical_of_record _ Λ fun i hi => ?_
  rw [pointerPrior_fragment] at hi
  rw [pointerConditional_fragment ρ hi]
  exact h i hi

theorem product_entry_eq_zero_of_record (σ : MState ι) (τ : MState d) (Λ : POVM ι d) {i j : ι}
    (hij : i ≠ j)
    (hi : pointerPrior (σ.prod τ) i ≠ 0 →
      (Λ.measure (pointerConditional (σ.prod τ) i) i : ℝ) = 1)
    (hj : pointerPrior (σ.prod τ) j ≠ 0 →
      (Λ.measure (pointerConditional (σ.prod τ) j) j : ℝ) = 1) :
    σ.m i j = 0 := by
  simpa using reduced_entry_eq_zero_of_record (σ.prod τ) Λ hij hi hj

theorem inner_coordinatePOVM (k : d) (A : HermitianMat d ℂ) :
    ⟪(coordinatePOVM : POVM d d).mats k, A⟫ = (A.mat k k).re := by
  rw [inner_eq_re_trace]
  congr 1
  simp [coordinatePOVM, coordinateRecord, MState.ofClassical, HermitianMat.diagonal_mat,
    Matrix.trace, Matrix.diagonal_mul, ProbDistribution.constant_eq, apply_ite]

def noisyRecordKet (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : Ket (Fin 2 × Fin 2) where
  vec z := if z.1 = z.2 then (√((1 - ε) / 2) : ℂ) else (√(ε / 2) : ℂ)
  normalized' := by
    have e1 := Real.sq_sqrt (show 0 ≤ (1 - ε) / 2 by linarith)
    have e2 := Real.sq_sqrt (show 0 ≤ ε / 2 by linarith)
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, zero_ne_one, one_ne_zero, ite_true,
      ite_false, Complex.norm_real, Real.norm_eq_abs, sq_abs, e1, e2]
    ring

def noisyRecordState (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) : MState (Fin 2 × Fin 2) :=
  MState.pure (noisyRecordKet ε h0 h1)

theorem noisyRecordState_apply (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s t x y : Fin 2) :
    (noisyRecordState ε h0 h1).m (s, x) (t, y) =
      (((if s = x then √((1 - ε) / 2) else √(ε / 2)) *
        (if t = y then √((1 - ε) / 2) else √(ε / 2)) : ℝ) : ℂ) := by
  simp only [noisyRecordState, MState.pure_apply, noisyRecordKet, Ket.apply]
  split_ifs <;> simp

theorem noisyRecordState_prior (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 2) :
    (pointerPrior (noisyRecordState ε h0 h1) i : ℝ) = 1 / 2 := by
  have e1 := Real.mul_self_sqrt (show 0 ≤ (1 - ε) / 2 by linarith)
  have e2 := Real.mul_self_sqrt (show 0 ≤ ε / 2 by linarith)
  apply Complex.ofReal_injective
  rw [← pointerPrior_diagonal]
  change (∑ x, (noisyRecordState ε h0 h1).m (i, x) (i, x)) = _
  simp_rw [noisyRecordState_apply, ← Complex.ofReal_sum]
  congr 1
  fin_cases i <;>
    simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, zero_ne_one, one_ne_zero, ite_true,
      ite_false, e1, e2] <;> ring

theorem noisyRecordState_success (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (i : Fin 2) :
    ((coordinatePOVM : POVM (Fin 2) (Fin 2)).measure
      (pointerConditional (noisyRecordState ε h0 h1) i) i : ℝ) = 1 - ε := by
  have e1 := Real.mul_self_sqrt (show 0 ≤ (1 - ε) / 2 by linarith)
  have h := inner_principalBlock (noisyRecordState ε h0 h1) coordinatePOVM i i
  rw [noisyRecordState_prior, inner_coordinatePOVM] at h
  change ((noisyRecordState ε h0 h1).m (i, i) (i, i)).re = _ at h
  rw [noisyRecordState_apply, Complex.ofReal_re, ite_eq_left rfl, e1] at h
  linarith

theorem noisyRecordState_coherence (ε : ℝ) (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    (noisyRecordState ε h0 h1).traceRight.m 0 1 = (√(ε * (1 - ε)) : ℂ) := by
  change (∑ x, (noisyRecordState ε h0 h1).m (0, x) (1, x)) = _
  have h : √((1 - ε) / 2) * √(ε / 2) = √(ε * (1 - ε)) / 2 := by
    rw [← Real.sqrt_mul (by linarith), show (1 - ε) / 2 * (ε / 2) = ε * (1 - ε) / 2 ^ 2 by ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by norm_num)]
  simp_rw [noisyRecordState_apply, ← Complex.ofReal_sum]
  congr 1
  simp only [Fin.sum_univ_two, zero_ne_one, one_ne_zero, ite_true, ite_false]
  linarith

theorem record_error_bound_attained (ε : ℝ) (h0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) :
    ∃ (ρ : MState (Fin 2 × Fin 2)) (Λ : POVM (Fin 2) (Fin 2)),
      (∀ i, (Λ.measure (pointerConditional ρ i) i : ℝ) = 1 - ε) ∧
      ‖ρ.traceRight.m 0 1‖ = √((pointerPrior ρ 0 : ℝ) * (pointerPrior ρ 1 : ℝ)) *
        (2 * √(ε * (1 - ε))) := by
  have h1 : ε ≤ 1 := by linarith
  refine ⟨noisyRecordState ε h0 h1, coordinatePOVM, noisyRecordState_success ε h0 h1, ?_⟩
  rw [noisyRecordState_coherence, noisyRecordState_prior, noisyRecordState_prior, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul_self (by norm_num)]
  ring

theorem perfect_record_control :
    (∀ i, ((coordinatePOVM : POVM (Fin 2) (Fin 2)).measure
      (pointerConditional (noisyRecordState 0 le_rfl zero_le_one) i) i : ℝ) = 1) ∧
    (noisyRecordState 0 le_rfl zero_le_one).m (0, 0) (1, 1) = 1 / 2 ∧
    (noisyRecordState 0 le_rfl zero_le_one).traceRight.m 0 1 = 0 := by
  have hs : ∀ i, ((coordinatePOVM : POVM (Fin 2) (Fin 2)).measure
      (pointerConditional (noisyRecordState 0 le_rfl zero_le_one) i) i : ℝ) = 1 := fun i => by
    rw [noisyRecordState_success, sub_zero]
  refine ⟨hs, ?_, reduced_entry_eq_zero_of_record _ coordinatePOVM zero_ne_one
    (fun _ => hs 0) (fun _ => hs 1)⟩
  rw [noisyRecordState_apply, ite_eq_left rfl, ite_eq_left rfl, Real.mul_self_sqrt (by norm_num)]
  norm_num

theorem product_no_record_control :
    coherentProduct.traceRight.m 0 1 = 12 / 25 ∧
    (∀ i, pointerPrior coherentProduct i ≠ 0) ∧
    ¬ ∃ Λ : POVM (Fin 2) (Fin 2),
      ∀ i, (Λ.measure (pointerConditional coherentProduct i) i : ℝ) = 1 := by
  have hc : coherentProduct.traceRight.m 0 1 = 12 / 25 := by
    rw [coherentProduct, MState.traceRight_prod_eq, MState.pure_apply]
    norm_num [coherentPointerKet, Ket.apply, map_ofNat]
  refine ⟨hc, fun i hi => ?_, ?_⟩
  · have h := pointerPrior_diagonal coherentProduct i
    rw [hi, coherentProduct, MState.traceRight_prod_eq, MState.pure_apply] at h
    fin_cases i <;> norm_num [coherentPointerKet, Ket.apply, map_ofNat] at h
  · rintro ⟨Λ, hΛ⟩
    have h := reduced_entry_eq_zero_of_record coherentProduct Λ zero_ne_one
      (fun _ => hΛ 0) (fun _ => hΛ 1)
    rw [hc] at h
    norm_num at h

assert_pure_kernel norm_trace_pointerBlock_le
assert_pure_kernel norm_reduced_le_outcome_overlap
assert_pure_kernel outcome_overlap_le
assert_pure_kernel norm_reduced_le_of_record_errors
assert_pure_kernel norm_reduced_le_of_record_error
assert_pure_kernel reduced_entry_eq_zero_of_record
assert_pure_kernel reduced_eq_classical_of_record
assert_pure_kernel dephase_traceRight_of_record
assert_pure_kernel reduced_eq_classical_of_fragment_record
assert_pure_kernel product_entry_eq_zero_of_record
assert_pure_kernel record_error_bound_attained
assert_pure_kernel perfect_record_control
assert_pure_kernel product_no_record_control

end PhysProof.QuantumDarwinism.EnvironmentRecordDecoherence
