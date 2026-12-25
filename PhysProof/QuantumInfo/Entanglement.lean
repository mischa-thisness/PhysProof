import PhysProof.QuantumInfo.SSA

/-! Quantum Entanglement — Separability and pure-state entanglement criteria. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

namespace MState

section Hetero

variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

def IsSeparable (ρ : MState (a × b)) : Prop :=
  ∃ (S : Finset (MState a × MState b)) (w : ProbDistribution S),
    ρ.M = ∑ s : S, (w s : ℝ) • (s.val.1.prod s.val.2).M

theorem IsSeparable_prod (ρ : MState a) (σ : MState b) : (ρ.prod σ).IsSeparable := by
  classical
  let S : Finset (MState a × MState b) := {(ρ, σ)}
  let s₀ : S := ⟨(ρ, σ), Finset.mem_singleton_self _⟩
  refine ⟨S, ProbDistribution.constant s₀, ?_⟩
  have hsum : ∑ s : S, ((ProbDistribution.constant s₀ s : ℝ) • (s.val.1.prod s.val.2).M) =
      (s₀.val.1.prod s₀.val.2).M := by
    have h1 : ∀ s : S, ((ProbDistribution.constant s₀ s : ℝ) • (s.val.1.prod s.val.2).M) =
        if s = s₀ then (s₀.val.1.prod s₀.val.2).M else 0 := fun s => by
      by_cases h : s = s₀
      · subst h; rw [ProbDistribution.constant_eq]; simp
      · rw [ProbDistribution.constant_eq]; simp [h, Ne.symm h]
    simp_rw [h1]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
  rw [hsum]

private theorem inner_pure_le_one {d : Type*} [Fintype d] [DecidableEq d]
    (ψ : Ket d) (τ : MState d) :
    ⟪(pure ψ).M, τ.M⟫ ≤ 1 := by
  have hcs : ⟪(pure ψ).M, τ.M⟫ ≤ ‖(pure ψ).M‖ * ‖τ.M‖ := real_inner_le_norm _ _
  have h1 : ‖(pure ψ).M‖ = 1 := by
    have hsq : ‖(pure ψ).M‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact (pure_iff_purity_one (pure ψ)).mp ⟨ψ, rfl⟩
    nlinarith [norm_nonneg (pure ψ).M]
  have h2 : ‖τ.M‖ ≤ 1 := by
    have hsq : ‖τ.M‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq]
      exact τ.purity_le_one
    nlinarith [norm_nonneg τ.M]
  nlinarith

private theorem eq_pure_of_inner_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    (ψ : Ket d) (τ : MState d) (h : ⟪(pure ψ).M, τ.M⟫ = 1) :
    τ = pure ψ := by
  have h1 : ‖(pure ψ).M‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (pure_iff_purity_one (pure ψ)).mp ⟨ψ, rfl⟩
  have h2 : ‖τ.M‖ ^ 2 ≤ 1 := by
    rw [← real_inner_self_eq_norm_sq]
    exact τ.purity_le_one
  have hdiff : ‖(pure ψ).M - τ.M‖ ^ 2 ≤ 0 := by
    rw [norm_sub_sq_real, h]
    linarith
  have hnorm0 : ‖(pure ψ).M - τ.M‖ = 0 := by nlinarith [norm_nonneg ((pure ψ).M - τ.M)]
  have heq : (pure ψ).M = τ.M := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  exact MState.ext heq.symm

private theorem purity_prod (ρ : MState a) (σ : MState b) :
    (ρ.prod σ).purity = ρ.purity * σ.purity := by
  change (ρ.m ⊗ₖ σ.m * (ρ.m ⊗ₖ σ.m)).trace.re = (ρ.m * ρ.m).trace.re * (σ.m * σ.m).trace.re
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]
  have hρ : (ρ.m * ρ.m).trace = (((ρ.m * ρ.m).trace.re : ℝ) : ℂ) := by
    have hH : (ρ.m * ρ.m).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, ρ.Hermitian.eq]
    exact (HermitianMat.trace_eq_trace_complex ⟨ρ.m * ρ.m, hH⟩).symm
  have hσ : (σ.m * σ.m).trace = (((σ.m * σ.m).trace.re : ℝ) : ℂ) := by
    have hH : (σ.m * σ.m).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, σ.Hermitian.eq]
    exact (HermitianMat.trace_eq_trace_complex ⟨σ.m * σ.m, hH⟩).symm
  rw [hρ, hσ, ← Complex.ofReal_mul]
  simp only [Complex.ofReal_re]

private theorem ket_eq_phase_smul_of_pure_eq {d : Type*} [Fintype d] [DecidableEq d]
    {ψ φ : Ket d} (h : pure ψ = pure φ) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i : d, ψ i = c * φ i := by
  have hex : ∃ k : d, φ k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h0 : ∑ k : d, ‖φ k‖ ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by simp [hall k]
    have hnorm : ∑ k : d, ‖φ k‖ ^ 2 = 1 := φ.normalized'
    rw [hnorm] at h0
    norm_num at h0
  obtain ⟨k, hk⟩ := hex
  have hkk : ψ k * star (ψ k) = φ k * star (φ k) := by
    have h1 := congrFun₂ (congrArg MState.m h) k k
    exact h1
  have hnorm_eq : ‖ψ k‖ = ‖φ k‖ := by
    have hre := congrArg Complex.re hkk
    simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hre
    nlinarith [norm_nonneg (ψ k), norm_nonneg (φ k)]
  have hψk : ψ k ≠ 0 := by
    intro hz; rw [hz, norm_zero] at hnorm_eq; exact hk (norm_eq_zero.mp hnorm_eq.symm)
  let c : ℂ := ψ k / φ k
  refine ⟨c, ?_, fun i => ?_⟩
  · simp only [c, norm_div, hnorm_eq, div_self (norm_ne_zero_iff.mpr hk)]
  · have hik : ψ i * star (ψ k) = φ i * star (φ k) := by
      have h1 := congrFun₂ (congrArg MState.m h) i k
      exact h1
    have hstar_ne : star (ψ k) ≠ 0 := star_ne_zero.mpr hψk
    have hmul : ψ i * star (ψ k) = (c * φ i) * star (ψ k) := by
      rw [hik]
      have h2 : c * star (ψ k) = star (φ k) := by
        simp only [c]
        have h3 : (ψ k / φ k) * star (ψ k) = (ψ k * star (ψ k)) / φ k := by ring
        rw [h3, hkk, mul_div_cancel_left₀ _ hk]
      calc φ i * star (φ k)
        _ = φ i * (c * star (ψ k)) := by rw [h2]
        _ = c * φ i * star (ψ k) := by ring
    exact mul_right_cancel₀ hstar_ne hmul

theorem pure_separable_iff_IsProd (ψ : Ket (a × b)) :
    (pure ψ).IsSeparable ↔ ψ.IsProd := by
  constructor
  · rintro ⟨S, w, hsep⟩
    have hw1 : ∑ s : S, (w s : ℝ) = 1 := w.normalized
    have h1 : 1 = ∑ s : S, (w s : ℝ) * ⟪(pure ψ).M, (s.val.1.prod s.val.2).M⟫ := by
      have hp : ⟪(pure ψ).M, (pure ψ).M⟫ = 1 := (pure_iff_purity_one (pure ψ)).mp ⟨ψ, rfl⟩
      have hlin : ∀ (t : Finset S) (f : S → HermitianMat (a × b) ℂ),
          ⟪(pure ψ).M, ∑ s ∈ t, f s⟫ = ∑ s ∈ t, ⟪(pure ψ).M, f s⟫ := by
        intro t f
        classical
        induction t using Finset.induction_on with
        | empty => simp
        | insert x s' hx ih =>
          rw [Finset.sum_insert hx, Finset.sum_insert hx, HermitianMat.inner_add_right, ih]
      rw [← hp]
      nth_rw 2 [hsep]
      rw [hlin]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [HermitianMat.inner_smul_right]
    have hex : ∃ s₀ : S, 0 < (w s₀ : ℝ) := by
      by_contra hall
      push Not at hall
      have h0 : ∑ s : S, (w s : ℝ) = 0 :=
        Finset.sum_eq_zero fun s _ => le_antisymm (hall s) (w s).2.1
      rw [hw1] at h0
      norm_num at h0
    obtain ⟨s₀, hs₀⟩ := hex
    have hdiff0 : ∑ s : S, (w s : ℝ) * (1 - ⟪(pure ψ).M, (s.val.1.prod s.val.2).M⟫) = 0 := by
      have hsplit : ∑ s : S, (w s : ℝ) * (1 - ⟪(pure ψ).M, (s.val.1.prod s.val.2).M⟫) =
          (∑ s : S, (w s : ℝ)) - ∑ s : S, (w s : ℝ) * ⟪(pure ψ).M, (s.val.1.prod s.val.2).M⟫ := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
      rw [hsplit, hw1, ← h1, sub_self]
    have hterm_nn : ∀ s : S, 0 ≤ (w s : ℝ) * (1 - ⟪(pure ψ).M, (s.val.1.prod s.val.2).M⟫) := fun s =>
      mul_nonneg (w s).2.1 (sub_nonneg.mpr (inner_pure_le_one ψ _))
    have hs0_zero := (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hterm_nn s).mp hdiff0 s₀ (Finset.mem_univ s₀)
    have hinner1 : ⟪(pure ψ).M, (s₀.val.1.prod s₀.val.2).M⟫ = 1 := by
      have h0 := (mul_eq_zero.mp hs0_zero).resolve_left hs₀.ne'
      linarith
    have hprod_eq : s₀.val.1.prod s₀.val.2 = pure ψ := eq_pure_of_inner_eq_one ψ _ hinner1
    have hpur1 : s₀.val.1.purity * s₀.val.2.purity = 1 := by
      rw [← purity_prod, hprod_eq]
      exact (pure_iff_purity_one (pure ψ)).mp ⟨ψ, rfl⟩
    have hp1_nn : 0 ≤ s₀.val.1.purity := by
      change 0 ≤ ⟪s₀.val.1.M, s₀.val.1.M⟫
      exact real_inner_self_nonneg
    have hp2_nn : 0 ≤ s₀.val.2.purity := by
      change 0 ≤ ⟪s₀.val.2.M, s₀.val.2.M⟫
      exact real_inner_self_nonneg
    have hp1 : s₀.val.1.purity = 1 := by
      nlinarith [s₀.val.1.purity_le_one, s₀.val.2.purity_le_one]
    have hp2 : s₀.val.2.purity = 1 := by
      nlinarith [s₀.val.1.purity_le_one, s₀.val.2.purity_le_one]
    obtain ⟨ξ, hξ⟩ := (pure_iff_purity_one s₀.val.1).mpr hp1
    obtain ⟨φ, hφ⟩ := (pure_iff_purity_one s₀.val.2).mpr hp2
    have hpure_prod : pure ψ = pure (ξ.prod φ) := by
      rw [← hprod_eq, hξ, hφ, pure_prod_pure]
    obtain ⟨c, hc, hce⟩ := ket_eq_phase_smul_of_pure_eq hpure_prod
    let ξ' : Ket a :=
      ⟨fun i => c * ξ i, by
        have ht : ∀ i : a, ‖c * ξ i‖ ^ 2 = ‖ξ i‖ ^ 2 := fun i => by
          rw [norm_mul, hc, one_mul]
        simp_rw [ht]
        exact ξ.normalized'⟩
    refine ⟨ξ', φ, ?_⟩
    apply Ket.ext
    intro ⟨i, j⟩
    change ψ (i, j) = (c * ξ i) * φ j
    rw [hce (i, j)]
    change c * (ξ i * φ j) = (c * ξ i) * φ j
    ring
  · rintro ⟨ξ, φ, rfl⟩
    rw [pure_prod_pure]
    exact IsSeparable_prod (pure ξ) (pure φ)

theorem pure_separable_iff_traceLeft_pure_het (ψ : Ket (a × b)) :
    (pure ψ).IsSeparable ↔ ∃ φ : Ket b, pure φ = (pure ψ).traceLeft := by
  rw [pure_separable_iff_IsProd]
  constructor
  · rintro ⟨ξ, φ, rfl⟩
    refine ⟨φ, ?_⟩
    rw [pure_prod_pure, traceLeft_prod_eq]
  · rintro ⟨φ, hφ⟩
    let ξ : a → ℂ := fun i => ∑ j : b, star (φ j) * ψ (i, j)
    have hξ_norm : ∑ i : a, ‖ξ i‖ ^ 2 = 1 := by
      have hsq : ∀ i : a, ((‖ξ i‖ ^ 2 : ℝ) : ℂ) =
          ∑ j : b, ∑ k : b, star (φ j) * (ψ (i, j) * star (ψ (i, k))) * φ k := fun i => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
        simp only [ξ, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have htot : ((∑ i : a, ‖ξ i‖ ^ 2 : ℝ) : ℂ) = 1 := by
        rw [Complex.ofReal_sum]
        simp_rw [hsq]
        rw [Finset.sum_comm]
        have hswap : (∑ j : b, ∑ i : a, ∑ k : b, star (φ j) * (ψ (i, j) * star (ψ (i, k))) * φ k) =
            ∑ j : b, ∑ k : b, star (φ j) * ((pure ψ).traceLeft.m j k) * φ k := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [MState.traceLeft_M, MState.m, HermitianMat.traceLeft_mat, Matrix.traceLeft_apply,
            MState.pure_apply, Finset.mul_sum, Finset.sum_mul]
        rw [hswap, ← hφ]
        simp only [MState.pure_apply]
        have hfact : (∑ j : b, ∑ k : b, star (φ j) * (φ j * star (φ k)) * φ k) =
            (∑ j : b, ((‖φ j‖ ^ 2 : ℝ) : ℂ)) * (∑ k : b, ((‖φ k‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hj : star (φ j) * φ j = ((‖φ j‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          have hk : star (φ k) * φ k = ((‖φ k‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
          calc star (φ j) * (φ j * star (φ k)) * φ k
            _ = (star (φ j) * φ j) * (star (φ k) * φ k) := by ring
            _ = ((‖φ j‖ ^ 2 : ℝ) : ℂ) * ((‖φ k‖ ^ 2 : ℝ) : ℂ) := by rw [hj, hk]
        have hφ1 : ∑ j : b, ‖φ j‖ ^ 2 = 1 := φ.normalized'
        rw [hfact, ← Complex.ofReal_sum, hφ1, Complex.ofReal_one, one_mul]
      have hre := congrArg Complex.re htot
      simpa only [Complex.ofReal_re, Complex.one_re] using hre
    have hdiff0 : ∑ i : a, ∑ j : b, ‖ψ (i, j) - ξ i * φ j‖ ^ 2 = 0 := by
      have hexp : ∀ i : a, ∀ j : b,
          ‖ψ (i, j) - ξ i * φ j‖ ^ 2 =
          ‖ψ (i, j)‖ ^ 2 - 2 * (star (ψ (i, j)) * (ξ i * φ j)).re + ‖ξ i‖ ^ 2 * ‖φ j‖ ^ 2 := fun i j => by
        have h1 : ((‖ψ (i, j) - ξ i * φ j‖ ^ 2 : ℝ) : ℂ) =
            star (ψ (i, j) - ξ i * φ j) * (ψ (i, j) - ξ i * φ j) := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
        have hre := congrArg Complex.re h1
        rw [Complex.ofReal_re] at hre
        rw [hre]
        have h2 : star (ψ (i, j) - ξ i * φ j) * (ψ (i, j) - ξ i * φ j) =
            star (ψ (i, j)) * ψ (i, j) - star (ψ (i, j)) * (ξ i * φ j) -
              star (ξ i * φ j) * ψ (i, j) + star (ξ i * φ j) * (ξ i * φ j) := by
          rw [star_sub]; ring
        rw [h2]
        have hre1 : (star (ψ (i, j)) * ψ (i, j)).re = ‖ψ (i, j)‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        have hre2 : (star (ξ i * φ j) * (ξ i * φ j)).re = ‖ξ i‖ ^ 2 * ‖φ j‖ ^ 2 := by
          rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
            norm_mul, mul_pow]
        have hre3 : (star (ξ i * φ j) * ψ (i, j)).re = (star (ψ (i, j)) * (ξ i * φ j)).re := by
          have hs : star (star (ψ (i, j)) * (ξ i * φ j)) = star (ξ i * φ j) * ψ (i, j) := by
            rw [star_mul', star_star]; ring
          rw [← hs, Complex.star_def, Complex.conj_re]
        simp only [Complex.add_re, Complex.sub_re, hre1, hre2, hre3]
        ring
      simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hterm1 : ∑ i : a, ∑ j : b, ‖ψ (i, j)‖ ^ 2 = 1 := by
        have hψ1 : ∑ p : a × b, ‖ψ p‖ ^ 2 = 1 := ψ.normalized'
        rw [← Fintype.sum_prod_type (f := fun p : a × b => ‖ψ p‖ ^ 2)]
        exact hψ1
      have hterm3 : ∑ i : a, ∑ j : b, ‖ξ i‖ ^ 2 * ‖φ j‖ ^ 2 = 1 := by
        have hφ1 : ∑ j : b, ‖φ j‖ ^ 2 = 1 := φ.normalized'
        simp_rw [← Finset.mul_sum, hφ1, mul_one]
        exact hξ_norm
      have hterm2 : ∑ i : a, ∑ j : b, 2 * (star (ψ (i, j)) * (ξ i * φ j)).re = 2 := by
        have hinner : ∀ i : a, ∑ j : b, (star (ψ (i, j)) * (ξ i * φ j)).re = ‖ξ i‖ ^ 2 := fun i => by
          rw [← Complex.re_sum]
          have hsum_j : ∑ j : b, star (ψ (i, j)) * (ξ i * φ j) = star (ξ i) * ξ i := by
            have hfactor : ∑ j : b, star (ψ (i, j)) * (ξ i * φ j) =
                (∑ j : b, star (ψ (i, j)) * φ j) * ξ i := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun j _ => by ring
            rw [hfactor]
            congr 1
            simp only [ξ, star_sum, star_mul', star_star]
            exact Finset.sum_congr rfl fun j _ => mul_comm _ _
          rw [hsum_j, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        simp_rw [← Finset.mul_sum, hinner]
        rw [hξ_norm, mul_one]
      linarith
    let ξk : Ket a := ⟨ξ, hξ_norm⟩
    refine ⟨ξk, φ, ?_⟩
    apply Ket.ext
    intro ⟨i, j⟩
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
      Finset.sum_nonneg fun y _ => sq_nonneg _).mp hdiff0 i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hij))

end Hetero

theorem pure_separable_iff_traceLeft_pure.{u} {a b : Type u}
    [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (ψ : Ket (a × b)) :
    (pure ψ).IsSeparable ↔ ∃ φ : Ket b, pure φ = (pure ψ).traceLeft :=
  pure_separable_iff_traceLeft_pure_het ψ

end MState
