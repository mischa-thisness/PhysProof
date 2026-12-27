import PhysProof.Foundations.QuantumDarwinism.EnvironmentRecordDecoherence

/-! Decoherence from Many Record Copies — N conditionally independent records, each wrong with probability ≤ ε ≤ 1/2, bound coherence by √(p_i p_j)(2√(ε(1-ε)))^N, attained. Dependent records may give only the N = 1 bound. -/

noncomputable section
open scoped BigOperators RealInnerProductSpace Matrix ComplexOrder MatrixOrder Kronecker
open HermitianMat

namespace PhysProof.QuantumDarwinism.RecordCopiesDecoherence
open EnvironmentRecordDecoherence SpectrumBroadcastPointerDephasing SpectrumBroadcastInformationLoss
open FiniteQuantumPOVMInformation

universe u

variable {ι d : Type u} [Fintype ι] [DecidableEq ι] [Fintype d] [DecidableEq d]

def coherenceCeiling (ρ : MState (ι × d)) (i j : ι) : ℝ :=
  √((pointerPrior ρ i : ℝ) * (pointerPrior ρ j : ℝ))

def recordOverlap (q r : ProbDistribution ι) : ℝ := ∑ y, √((q y : ℝ) * (r y : ℝ))

def noisyOverlap (ε : ℝ) : ℝ := 2 * √(ε * (1 - ε))

def IndependentRecords {N : ℕ} (ρ : MState (ι × d)) (Λ : POVM (Fin N → ι) d) (i : ι)
    (q : Fin N → ProbDistribution ι) : Prop :=
  ∀ x, (Λ.measure (pointerConditional ρ i) x : ℝ) = ∏ k, (q k (x k) : ℝ)

theorem norm_reduced_le_prod_overlap {N : ℕ} (ρ : MState (ι × d)) (Λ : POVM (Fin N → ι) d)
    {i j : ι} {q r : Fin N → ProbDistribution ι} (hq : IndependentRecords ρ Λ i q)
    (hr : IndependentRecords ρ Λ j r) :
    ‖ρ.traceRight.m i j‖ ≤ coherenceCeiling ρ i j *
      ∏ k, recordOverlap (q k) (r k) := by
  refine (norm_reduced_le_outcome_overlap ρ Λ i j).trans_eq ?_
  rw [coherenceCeiling]
  congr 1
  simp only [recordOverlap]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hq x, hr x, ← Finset.prod_mul_distrib, Real.sqrt_prod _
    (fun k _ => mul_nonneg (q k (x k)).2.1 (r k (x k)).2.1)]

theorem norm_reduced_le_of_independent_records {N : ℕ} (ρ : MState (ι × d))
    (Λ : POVM (Fin N → ι) d) {i j : ι} (hij : i ≠ j) {q r : Fin N → ProbDistribution ι}
    (hq : IndependentRecords ρ Λ i q) (hr : IndependentRecords ρ Λ j r) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hqi : ∀ k, 1 - ε ≤ q k i) (hrj : ∀ k, 1 - ε ≤ r k j) :
    ‖ρ.traceRight.m i j‖ ≤ coherenceCeiling ρ i j *
      noisyOverlap ε ^ N := by
  refine (norm_reduced_le_prod_overlap ρ Λ hq hr).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (Finset.prod_le_prod₀ (fun k _ => Finset.sum_nonneg fun y _ => Real.sqrt_nonneg _)
    (fun k _ => ?_)).trans_eq (by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  have h := outcome_overlap_le (q k) (r k) hij (by linarith : ε + ε ≤ 1) (hqi k) (hrj k)
  rwa [← two_mul] at h

theorem noisyOverlap_nonneg (ε : ℝ) : 0 ≤ noisyOverlap ε :=
  mul_nonneg zero_le_two (Real.sqrt_nonneg _)

theorem noisyOverlap_le_exp {ε : ℝ} (h1 : ε ≤ 1) :
    noisyOverlap ε ≤ Real.exp (-(2 * (1 / 2 - ε) ^ 2)) := by
  unfold noisyOverlap
  rcases le_total 0 ε with h0 | h0
  · have h2 : 4 * (ε * (1 - ε)) ≤ Real.exp (-(4 * (1 / 2 - ε) ^ 2)) := by
      have := Real.add_one_le_exp (-(4 * (1 / 2 - ε) ^ 2))
      nlinarith
    have h3 : noisyOverlap ε ^ 2 ≤ Real.exp (-(2 * (1 / 2 - ε) ^ 2)) ^ 2 := by
      rw [noisyOverlap, mul_pow, Real.sq_sqrt (mul_nonneg h0 (by linarith)), ← Real.exp_natCast_mul]
      refine le_trans (le_of_eq (by ring)) (h2.trans_eq (by congr 1; push_cast; ring))
    exact le_of_sq_le_sq h3 (Real.exp_pos _).le
  · rw [Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h0 (by linarith)), mul_zero]
    exact (Real.exp_pos _).le

theorem norm_reduced_le_exp_of_independent_records {N : ℕ} (ρ : MState (ι × d))
    (Λ : POVM (Fin N → ι) d) {i j : ι} (hij : i ≠ j) {q r : Fin N → ProbDistribution ι}
    (hq : IndependentRecords ρ Λ i q) (hr : IndependentRecords ρ Λ j r) {ε : ℝ}
    (hε : ε ≤ 1 / 2) (hqi : ∀ k, 1 - ε ≤ q k i) (hrj : ∀ k, 1 - ε ≤ r k j) :
    ‖ρ.traceRight.m i j‖ ≤ coherenceCeiling ρ i j *
      Real.exp (-(2 * (1 / 2 - ε) ^ 2 * N)) := by
  refine (norm_reduced_le_of_independent_records ρ Λ hij hq hr hε hqi hrj).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  refine (pow_le_pow_left₀ (noisyOverlap_nonneg ε) (noisyOverlap_le_exp (by linarith)) N).trans_eq ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

theorem copies_le_of_coherence {N : ℕ} (ρ : MState (ι × d)) (Λ : POVM (Fin N → ι) d) {i j : ι}
    (hij : i ≠ j) {q r : Fin N → ProbDistribution ι} (hq : IndependentRecords ρ Λ i q)
    (hr : IndependentRecords ρ Λ j r) {ε C : ℝ} (hε : ε < 1 / 2) (hqi : ∀ k, 1 - ε ≤ q k i)
    (hrj : ∀ k, 1 - ε ≤ r k j) (hC : 0 < C)
    (hp : 0 < (pointerPrior ρ i : ℝ) * (pointerPrior ρ j : ℝ))
    (hcoh : C * coherenceCeiling ρ i j ≤ ‖ρ.traceRight.m i j‖) :
    N ≤ Real.log (1 / C) / (2 * (1 / 2 - ε) ^ 2) := by
  have h := hcoh.trans (norm_reduced_le_exp_of_independent_records ρ Λ hij hq hr hε.le hqi hrj)
  rw [mul_comm] at h
  have h1 := le_of_mul_le_mul_left h (Real.sqrt_pos.mpr hp)
  have h2 := (Real.log_le_iff_le_exp hC).mpr h1
  have h3 : 0 < 1 / 2 - ε := by linarith
  rw [le_div_iff₀ (by positivity), one_div C, Real.log_inv]
  linarith

section Examples

variable {X : Type} [Fintype X] [DecidableEq X]

def recordKet (f : Fin 2 → X → ℝ) (hf : ∀ s, ∑ x, f s x ^ 2 = 1) : Ket (Fin 2 × X) where
  vec z := ((√(1 / 2) * f z.1 z.2 : ℝ) : ℂ)
  normalized' := by
    simp only [Fintype.sum_prod_type, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
      ← Finset.mul_sum, hf, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num), Fin.sum_univ_two]
    norm_num

theorem half_mul (u v : ℝ) : √(1 / 2) * u * (√(1 / 2) * v) = 1 / 2 * (u * v) := by
  have h := Real.mul_self_sqrt (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  linear_combination (u * v) * h

theorem recordState_apply (f : Fin 2 → X → ℝ) (hf : ∀ s, ∑ x, f s x ^ 2 = 1) (s t : Fin 2) (x y : X) :
    (MState.pure (recordKet f hf)).m (s, x) (t, y) = ((1 / 2 * (f s x * f t y) : ℝ) : ℂ) := by
  rw [MState.pure_apply, ← half_mul]
  change ((√(1 / 2) * f s x : ℝ) : ℂ) * star ((√(1 / 2) * f t y : ℝ) : ℂ) = _
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]

theorem recordState_reduced (f : Fin 2 → X → ℝ) (hf : ∀ s, ∑ x, f s x ^ 2 = 1) (s t : Fin 2) :
    (MState.pure (recordKet f hf)).traceRight.m s t = ((1 / 2 * ∑ x, f s x * f t x : ℝ) : ℂ) := by
  change (∑ x, (MState.pure (recordKet f hf)).m (s, x) (t, x)) = _
  simp_rw [recordState_apply, ← Complex.ofReal_sum, ← Finset.mul_sum]

theorem recordState_prior (f : Fin 2 → X → ℝ) (hf : ∀ s, ∑ x, f s x ^ 2 = 1) (s : Fin 2) :
    (pointerPrior (MState.pure (recordKet f hf)) s : ℝ) = 1 / 2 := by
  apply Complex.ofReal_injective
  rw [← pointerPrior_diagonal, recordState_reduced]
  simp_rw [← sq, hf, mul_one]

theorem recordState_measure (f : Fin 2 → X → ℝ) (hf : ∀ s, ∑ x, f s x ^ 2 = 1) (s : Fin 2) (x : X) :
    ((coordinatePOVM : POVM X X).measure
      (pointerConditional (MState.pure (recordKet f hf)) s) x : ℝ) = f s x ^ 2 := by
  have h := inner_principalBlock (MState.pure (recordKet f hf)) coordinatePOVM s x
  rw [recordState_prior, inner_coordinatePOVM] at h
  change ((MState.pure (recordKet f hf)).m (s, x) (s, x)).re = _ at h
  rw [recordState_apply, Complex.ofReal_re] at h
  linarith

def noisyAmplitude (ε : ℝ) (s y : Fin 2) : ℝ := if y = s then √(1 - ε) else √ε

theorem noisyAmplitude_sq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s y : Fin 2) :
    noisyAmplitude ε s y ^ 2 = if y = s then 1 - ε else ε := by
  unfold noisyAmplitude
  split_ifs
  · exact Real.sq_sqrt (by linarith)
  · exact Real.sq_sqrt h0

theorem sum_noisyAmplitude_sq {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : Fin 2) :
    ∑ y, noisyAmplitude ε s y ^ 2 = 1 := by
  simp_rw [noisyAmplitude_sq h0 h1]
  fin_cases s <;> simp

theorem sum_noisyAmplitude_mul {ε : ℝ} (h0 : 0 ≤ ε) :
    ∑ y, noisyAmplitude ε 0 y * noisyAmplitude ε 1 y = noisyOverlap ε := by
  rw [noisyOverlap, Real.sqrt_mul h0]
  simp [noisyAmplitude, Fin.sum_univ_two]
  ring

def independentAmplitude (N : ℕ) (ε : ℝ) (s : Fin 2) (x : Fin N → Fin 2) : ℝ :=
  ∏ k, noisyAmplitude ε s (x k)

theorem sum_independentAmplitude_sq (N : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : Fin 2) :
    ∑ x, independentAmplitude N ε s x ^ 2 = 1 := by
  simp_rw [independentAmplitude, ← Finset.prod_pow]
  have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
    fun _ y => noisyAmplitude ε s y ^ 2
  simp only [Fintype.piFinset_univ] at h
  rw [← h]
  simp [sum_noisyAmplitude_sq h0 h1]

def noisyDistribution {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : Fin 2) : ProbDistribution (Fin 2) :=
  ProbDistribution.mk' (fun y => noisyAmplitude ε s y ^ 2) (fun _ => sq_nonneg _)
    (sum_noisyAmplitude_sq h0 h1 s)

theorem independentRecords_copies (N : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : Fin 2) :
    IndependentRecords
      (MState.pure (recordKet (independentAmplitude N ε) (sum_independentAmplitude_sq N h0 h1)))
      coordinatePOVM s fun _ => noisyDistribution h0 h1 s := by
  intro x
  rw [recordState_measure, independentAmplitude, ← Finset.prod_pow]
  rfl

theorem independent_copies_attain (N : ℕ) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ (ρ : MState (Fin 2 × (Fin N → Fin 2))) (Λ : POVM (Fin N → Fin 2) (Fin N → Fin 2))
      (q : Fin 2 → Fin N → ProbDistribution (Fin 2)),
      (∀ s, (pointerPrior ρ s : ℝ) = 1 / 2) ∧ (∀ s, IndependentRecords ρ Λ s (q s)) ∧
      (∀ s k, (q s k s : ℝ) = 1 - ε) ∧
      ‖ρ.traceRight.m 0 1‖ = coherenceCeiling ρ 0 1 *
        noisyOverlap ε ^ N := by
  refine ⟨MState.pure (recordKet (independentAmplitude N ε) (sum_independentAmplitude_sq N h0 h1)),
    coordinatePOVM, fun s _ => noisyDistribution h0 h1 s, recordState_prior _ _,
    independentRecords_copies N h0 h1, ?_, ?_⟩
  · intro s k
    change noisyAmplitude ε s s ^ 2 = _
    simp [noisyAmplitude_sq h0 h1]
  · have hprod : ∑ x, independentAmplitude N ε 0 x * independentAmplitude N ε 1 x =
        noisyOverlap ε ^ N := by
      simp_rw [independentAmplitude, ← Finset.prod_mul_distrib]
      have h := Finset.prod_univ_sum (fun _ : Fin N => (Finset.univ : Finset (Fin 2)))
        fun _ y => noisyAmplitude ε 0 y * noisyAmplitude ε 1 y
      simp only [Fintype.piFinset_univ] at h
      rw [← h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, sum_noisyAmplitude_mul h0]
    rw [recordState_reduced, hprod, coherenceCeiling, recordState_prior, recordState_prior, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (pow_nonneg (noisyOverlap_nonneg ε) N)), Real.sqrt_mul_self (by norm_num)]

def repeatedAmplitude (N : ℕ) (ε : ℝ) (s : Fin 2) (x : Fin N → Fin 2) : ℝ :=
  ∑ y, if x = (fun _ => y) then noisyAmplitude ε s y else 0

theorem repeatedAmplitude_const {N : ℕ} (hN : 0 < N) (ε : ℝ) (s y : Fin 2) :
    repeatedAmplitude N ε s (fun _ => y) = noisyAmplitude ε s y := by
  rw [repeatedAmplitude, Finset.sum_eq_single y]
  · simp
  · intro z _ hz
    rw [ite_eq_right]
    intro h
    exact hz (congrFun h ⟨0, hN⟩).symm
  · simp

theorem repeatedAmplitude_of_not_const {N : ℕ} (ε : ℝ) (s : Fin 2) {x : Fin N → Fin 2}
    (hx : ∀ y, x ≠ fun _ => y) : repeatedAmplitude N ε s x = 0 := by
  simp [repeatedAmplitude, hx]

theorem sum_over_repeated {N : ℕ} (hN : 0 < N) (F : (Fin N → Fin 2) → ℝ)
    (hF : ∀ x, (∀ y, x ≠ fun _ => y) → F x = 0) : ∑ x, F x = ∑ y : Fin 2, F fun _ => y := by
  have hinj : Function.Injective fun (y : Fin 2) (_ : Fin N) => y :=
    fun y z h => congrFun h ⟨0, hN⟩
  exact (Fintype.sum_of_injective _ hinj _ F (fun x hx => hF x fun y h => hx ⟨y, h.symm⟩)
    fun _ => rfl).symm

theorem repeated_copies_do_not_add {N : ℕ} (hN : 0 < N) {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    ∃ (ρ : MState (Fin 2 × (Fin N → Fin 2))) (Λ : POVM (Fin N → Fin 2) (Fin N → Fin 2)),
      (∀ s, (pointerPrior ρ s : ℝ) = 1 / 2) ∧
      (∀ s x, (∀ y, x ≠ fun _ => y) → (Λ.measure (pointerConditional ρ s) x : ℝ) = 0) ∧
      (∀ s k, ∑ x with x k = s, (Λ.measure (pointerConditional ρ s) x : ℝ) = 1 - ε) ∧
      ‖ρ.traceRight.m 0 1‖ = coherenceCeiling ρ 0 1 *
        noisyOverlap ε := by
  have hf : ∀ s, ∑ x, repeatedAmplitude N ε s x ^ 2 = 1 := by
    intro s
    rw [sum_over_repeated hN _ fun x hx => by rw [repeatedAmplitude_of_not_const ε s hx]; simp]
    simp_rw [repeatedAmplitude_const hN]
    exact sum_noisyAmplitude_sq h0 h1 s
  refine ⟨MState.pure (recordKet (repeatedAmplitude N ε) hf), coordinatePOVM, recordState_prior _ _,
    fun s x hx => ?_, ?_, ?_⟩
  · rw [recordState_measure, repeatedAmplitude_of_not_const ε s hx]
    simp
  · intro s k
    simp_rw [recordState_measure]
    rw [Finset.sum_filter, sum_over_repeated hN _ fun x hx => by
      rw [repeatedAmplitude_of_not_const ε s hx]; simp]
    simp_rw [repeatedAmplitude_const hN, noisyAmplitude_sq h0 h1]
    fin_cases s <;> simp
  · rw [recordState_reduced, sum_over_repeated hN _ fun x hx => by
      rw [repeatedAmplitude_of_not_const ε 0 hx, zero_mul]]
    simp_rw [repeatedAmplitude_const hN]
    rw [sum_noisyAmplitude_mul h0, coherenceCeiling, recordState_prior, recordState_prior, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (by norm_num) (noisyOverlap_nonneg ε)), Real.sqrt_mul_self (by norm_num)]

end Examples

assert_pure_kernel norm_reduced_le_prod_overlap
assert_pure_kernel norm_reduced_le_of_independent_records
assert_pure_kernel norm_reduced_le_exp_of_independent_records
assert_pure_kernel copies_le_of_coherence
assert_pure_kernel independentRecords_copies
assert_pure_kernel independent_copies_attain
assert_pure_kernel repeated_copies_do_not_add

end PhysProof.QuantumDarwinism.RecordCopiesDecoherence
