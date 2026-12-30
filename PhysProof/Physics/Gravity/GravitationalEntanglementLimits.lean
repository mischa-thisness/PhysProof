import PhysProof.Physics.Gravity.NewtonianEntanglement
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Trigonometric

/-! Gravitational Entanglement Limits — BMV negativity, CHSH, visibility, and LOCC boundary; entangling step is a direct coupling put in by hand (separates classical mediators from it, not quantum gravity). -/

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder Kronecker RealInnerProductSpace

namespace PhysProof.Gravity.GravitationalEntanglementLimits

open PhysProof.Quantum.ClassicalMediator
open PhysProof.Gravity.NewtonianEntanglement

section PartialTransposeAndLOCC

def partialTransposeB {a b : Type*} (M : Matrix (a × b) (a × b) ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  Matrix.of fun p q => M (p.1, q.2) (q.1, p.2)

theorem partialTransposeB_isHermitian {a b : Type*} {M : Matrix (a × b) (a × b) ℂ}
    (hM : M.IsHermitian) : (partialTransposeB M).IsHermitian := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.conjTranspose_apply, partialTransposeB, Matrix.of_apply]
  exact hM.apply (i, l) (k, j)

def partialTransposeB_herm {a b : Type*} (A : HermitianMat (a × b) ℂ) :
    HermitianMat (a × b) ℂ :=
  ⟨partialTransposeB A.mat, partialTransposeB_isHermitian A.H⟩

def IsPPT {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : MState (a × b)) : Prop :=
  (partialTransposeB ρ.m).PosSemidef

def traceNegativity {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : MState (a × b)) : ℝ :=
  ∑ i : a × b, max 0 (-(partialTransposeB_herm ρ.M).H.eigenvalues i)

theorem partialTransposeB_kronecker {a b : Type*} (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    partialTransposeB (A ⊗ₖ B) = A ⊗ₖ Bᵀ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

theorem partialTransposeB_add {a b : Type*} (M N : Matrix (a × b) (a × b) ℂ) :
    partialTransposeB (M + N) = partialTransposeB M + partialTransposeB N := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

theorem partialTransposeB_smul {a b : Type*} (c : ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    partialTransposeB (c • M) = c • partialTransposeB M := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

theorem partialTransposeB_zero {a b : Type*} :
    partialTransposeB (0 : Matrix (a × b) (a × b) ℂ) = 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  rfl

theorem partialTransposeB_trace {a b : Type*} [Fintype a] [Fintype b]
    (M : Matrix (a × b) (a × b) ℂ) :
    (partialTransposeB M).trace = M.trace := by
  simp only [Matrix.trace, Matrix.diag, partialTransposeB, Matrix.of_apply]

theorem posSemidef_transpose {b : Type*} [Finite b] {B : Matrix b b ℂ} (hB : B.PosSemidef) :
    Bᵀ.PosSemidef := by
  classical
  have : Fintype b := Fintype.ofFinite b
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hB ⊢
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply]
    exact hB.1.apply j i
  · have h := hB.2 (star v)
    have heq : star (star v) ⬝ᵥ B *ᵥ star v = star v ⬝ᵥ Bᵀ *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, Matrix.transpose_apply,
        Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rwa [← heq]

theorem isPPT_of_mem_productCone {a b : Type*} [Fintype a] [Fintype b]
    {M : Matrix (a × b) (a × b) ℂ} (hM : M ∈ productCone a b) :
    (partialTransposeB M).PosSemidef := by
  induction hM using AddSubmonoid.closure_induction with
  | mem M h =>
    obtain ⟨A, B, hA, hB, rfl⟩ := h
    rw [partialTransposeB_kronecker]
    exact hA.kronecker (posSemidef_transpose hB)
  | zero =>
    rw [partialTransposeB_zero]
    exact Matrix.PosSemidef.zero
  | add M N _ _ hM hN =>
    rw [partialTransposeB_add]
    exact hM.add hN

theorem isPPT_of_isSeparable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    {ρ : MState (a × b)} (hρ : ρ.IsSeparable) : IsPPT ρ :=
  isPPT_of_mem_productCone (mem_productCone_of_isSeparable hρ)

theorem traceNegativity_nonneg {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    0 ≤ traceNegativity ρ :=
  Finset.sum_nonneg fun _ _ => le_max_left _ _

theorem traceNegativity_eq_traceNorm_sub_one_div_two {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    traceNegativity ρ =
      ((∑ i : a × b, |(partialTransposeB_herm ρ.M).H.eigenvalues i|) - 1) / 2 := by
  have htr_sum : (∑ i : a × b, (partialTransposeB_herm ρ.M).H.eigenvalues i) = 1 := by
    rw [HermitianMat.sum_eigenvalues_eq_trace]
    change (partialTransposeB ρ.m).trace.re = 1
    rw [partialTransposeB_trace, ρ.trace_m, Complex.one_re]
  have hpt : ∀ x : ℝ, |x| = x + 2 * max 0 (-x) := fun x => by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]
      ring
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]
      ring
  have hsum : (∑ i : a × b, |(partialTransposeB_herm ρ.M).H.eigenvalues i|) =
      (∑ i : a × b, (partialTransposeB_herm ρ.M).H.eigenvalues i) +
        2 * traceNegativity ρ := by
    unfold traceNegativity
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => hpt _
  rw [hsum, htr_sum]
  ring

theorem isPPT_iff_eigenvalues_nonneg {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    IsPPT ρ ↔ ∀ i : a × b, 0 ≤ (partialTransposeB_herm ρ.M).H.eigenvalues i :=
  (partialTransposeB_herm ρ.M).H.posSemidef_iff_eigenvalues_nonneg

theorem traceNegativity_eq_zero_iff_isPPT {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    traceNegativity ρ = 0 ↔ IsPPT ρ := by
  rw [isPPT_iff_eigenvalues_nonneg, traceNegativity,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left _ _)]
  constructor
  · intro h i
    have hi := h i (Finset.mem_univ i)
    have hle : -(partialTransposeB_herm ρ.M).H.eigenvalues i ≤ 0 := by
      have := le_max_right (0 : ℝ) (-(partialTransposeB_herm ρ.M).H.eigenvalues i)
      linarith
    linarith
  · intro h i _
    exact max_eq_left (by linarith [h i])

theorem traceNegativity_pos_iff_not_isPPT {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b)) :
    0 < traceNegativity ρ ↔ ¬ IsPPT ρ := by
  rw [← traceNegativity_eq_zero_iff_isPPT]
  constructor
  · exact ne_of_gt
  · intro hne
    exact lt_of_le_of_ne (traceNegativity_nonneg ρ) (Ne.symm hne)

theorem traceNegativity_eq_zero_of_isSeparable {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : MState (a × b)} (hρ : ρ.IsSeparable) :
    traceNegativity ρ = 0 :=
  (traceNegativity_eq_zero_iff_isPPT ρ).mpr (isPPT_of_isSeparable hρ)

theorem local_kron_conj_mem_productCone {a b : Type*} [Fintype a] [Fintype b]
    {M : Matrix (a × b) (a × b) ℂ} (hM : M ∈ productCone a b)
    (K : Matrix a a ℂ) (L : Matrix b b ℂ) :
    (K ⊗ₖ L) * M * (K ⊗ₖ L)ᴴ ∈ productCone a b := by
  classical
  have hfac : K ⊗ₖ L = (K ⊗ₖ (1 : Matrix b b ℂ)) * ((1 : Matrix a a ℂ) ⊗ₖ L) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hfac, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc M]
  have h1 := conj_second_mem hM L
  have h2 := conj_first_mem h1 K
  simpa [Matrix.mul_assoc] using h2

theorem local_cptp_prod_mem_productCone {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (A : CPTPMap a a) (B : CPTPMap b b)
    {ρ : MState (a × b)} (hρ : ρ.IsSeparable) :
    ((A.prod B) ρ).IsSeparable := by
  have hcone : ∀ {M : Matrix (a × b) (a × b) ℂ}, M ∈ productCone a b →
      (MatrixMap.kron A.map B.map) M ∈ productCone a b := by
    intro M hM
    induction hM using AddSubmonoid.closure_induction with
    | mem M h =>
      obtain ⟨P, Q, hP, hQ, rfl⟩ := h
      rw [MatrixMap.kron_map_of_kron_state]
      exact AddSubmonoid.subset_closure ⟨A.map P, B.map Q, A.pos hP, B.pos hQ, rfl⟩
    | zero => simp
    | add M N _ _ hM hN => rw [map_add]; exact add_mem hM hN
  exact isSeparable_of_mem_productCone (hcone (mem_productCone_of_isSeparable hρ))

def separableChannel {a b ι : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ι] (p : ProbDistribution ι) (A : ι → CPTPMap a a) (B : ι → CPTPMap b b)
    (ρ : MState (a × b)) : MState (a × b) where
  M := ∑ k : ι, (p k : ℝ) • ((A k).prod (B k) ρ).M
  nonneg := Finset.sum_nonneg fun k _ => smul_nonneg (p k).property.1 ((A k).prod (B k) ρ).nonneg
  tr := by
    change (∑ k : ι, (p k : ℝ) • ((A k).prod (B k) ρ).M).mat.trace.re = 1
    rw [HermitianMat.mat_finset_sum, Matrix.trace_sum, Complex.re_sum]
    simp only [HermitianMat.mat_smul, Matrix.trace_smul, smul_eq_mul,
      MState.trace_m, mul_one, Complex.ofReal_re]
    exact p.normalized

theorem separableChannel_preserves_separable_ppt_negativity {a b ι : Type*} [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι]
    (p : ProbDistribution ι) (A : ι → CPTPMap a a) (B : ι → CPTPMap b b)
    {ρ : MState (a × b)} (hρ : ρ.IsSeparable) :
    (separableChannel p A B ρ).IsSeparable ∧
    IsPPT (separableChannel p A B ρ) ∧
    traceNegativity (separableChannel p A B ρ) = 0 := by
  have hsep : (separableChannel p A B ρ).IsSeparable := by
    apply isSeparable_of_mem_productCone
    change (∑ k : ι, (p k : ℝ) • ((A k).prod (B k) ρ).M).mat ∈ productCone a b
    rw [HermitianMat.mat_finset_sum]
    refine sum_mem fun k _ => ?_
    rw [HermitianMat.mat_smul]
    exact smul_mem_productCone
      (mem_productCone_of_isSeparable (local_cptp_prod_mem_productCone (A k) (B k) hρ))
      (Complex.zero_le_real.mpr (p k).property.1)
  exact ⟨hsep, isPPT_of_isSeparable hsep, traceNegativity_eq_zero_of_isSeparable hsep⟩

theorem classical_mediator_isPPT_and_zero_negativity {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : MState (a × b)}
    (hρ : ρ ∈ closure {σ : MState (a × b) | LocallyClassicallyMediated σ}) :
    ρ.IsSeparable ∧ IsPPT ρ ∧ traceNegativity ρ = 0 := by
  have hsep := isSeparable_of_mem_closure_locallyClassicallyMediated hρ
  exact ⟨hsep, isPPT_of_isSeparable hsep, traceNegativity_eq_zero_of_isSeparable hsep⟩

def IsDichotomicHermitian {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) : Prop :=
  A.IsHermitian ∧ A * A = 1

def chshOperator {a b : Type*} (A₁ A₂ : Matrix a a ℂ) (B₁ B₂ : Matrix b b ℂ) :
    Matrix (a × b) (a × b) ℂ :=
  A₁ ⊗ₖ (B₁ + B₂) + A₂ ⊗ₖ (B₁ - B₂)

def chshExpectation {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : MState (a × b)) (A₁ A₂ : Matrix a a ℂ) (B₁ B₂ : Matrix b b ℂ) : ℝ :=
  (chshOperator A₁ A₂ B₁ B₂ * ρ.m).trace.re

private theorem trace_mul_posSemidef_nonneg {d : Type*} [Fintype d]
    {P Q : Matrix d d ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re := by
  classical
  obtain ⟨X, rfl⟩ : ∃ X, P = Xᴴ * X := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hP.nonneg
  obtain ⟨Y, rfl⟩ : ∃ Y, Q = Yᴴ * Y := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  have htr : (Xᴴ * X * (Yᴴ * Y)).trace = ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc (Xᴴ * X * (Yᴴ * Y)).trace
        = (Y * (Xᴴ * X * Yᴴ)).trace := by
            rw [← Matrix.mul_assoc (Xᴴ * X), Matrix.trace_mul_comm]
      _ = (Y * Xᴴ * (X * Yᴴ)).trace := by simp only [Matrix.mul_assoc]
  rw [htr]
  have hnn : 0 ≤ ((X * Yᴴ)ᴴ * (X * Yᴴ)).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self (X * Yᴴ)).trace_nonneg
  exact (Complex.le_def.mp hnn).1

private theorem trace_mul_herm_psd_im_zero {d : Type*} [Fintype d]
    {X Y : Matrix d d ℂ} (hX : X.IsHermitian) (hY : Y.PosSemidef) :
    (X * Y).trace.im = 0 := by
  have hstar : star (X * Y).trace = (X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, hY.isHermitian.eq,
      Matrix.trace_mul_comm]
  have him' := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him'
  linarith

private theorem kronecker_sub_right {a b : Type*} (A : Matrix a a ℂ) (B C : Matrix b b ℂ) :
    A ⊗ₖ (B - C) = A ⊗ₖ B - A ⊗ₖ C := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [Matrix.kroneckerMap_apply, Matrix.sub_apply, mul_sub]

private theorem abs_trace_mul_le_of_dichotomic {d : Type*} [Fintype d] [DecidableEq d]
    {A B : Matrix d d ℂ} (hA : IsDichotomicHermitian A) (hB : B.PosSemidef) :
    |(A * B).trace.re| ≤ B.trace.re := by
  have hplus : (1 + A).PosSemidef := by
    have h2 : (1 + A) = (((1 / 2 : ℝ) : ℂ)) • ((1 + A)ᴴ * (1 + A)) := by
      simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, hA.1.eq, Matrix.add_mul,
        Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, hA.2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [h2]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 + A)).smul
      (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hminus : (1 - A).PosSemidef := by
    have h2 : (1 - A) = (((1 / 2 : ℝ) : ℂ)) • ((1 - A)ᴴ * (1 - A)) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hA.1.eq, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hA.2]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Complex.ofReal_div,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [h2]
    exact (Matrix.posSemidef_conjTranspose_mul_self (1 - A)).smul
      (Complex.zero_le_real.mpr (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have htr1 : 0 ≤ ((1 + A) * B).trace.re := trace_mul_posSemidef_nonneg hplus hB
  have htr2 : 0 ≤ ((1 - A) * B).trace.re := trace_mul_posSemidef_nonneg hminus hB
  rw [Matrix.add_mul, Matrix.one_mul, Matrix.trace_add, Complex.add_re] at htr1
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at htr2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem chsh_le_two_of_isSeparable {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : MState (a × b)} (hρ : ρ.IsSeparable)
    {A₁ A₂ : Matrix a a ℂ} {B₁ B₂ : Matrix b b ℂ}
    (hA₁ : IsDichotomicHermitian A₁) (hA₂ : IsDichotomicHermitian A₂)
    (hB₁ : IsDichotomicHermitian B₁) (hB₂ : IsDichotomicHermitian B₂) :
    |chshExpectation ρ A₁ A₂ B₁ B₂| ≤ 2 := by
  have hcone : ∀ {M : Matrix (a × b) (a × b) ℂ}, M ∈ productCone a b →
      |(chshOperator A₁ A₂ B₁ B₂ * M).trace.re| ≤ 2 * M.trace.re := by
    intro M hM
    induction hM using AddSubmonoid.closure_induction with
    | mem M h =>
      obtain ⟨P, Q, hP, hQ, rfl⟩ := h
      have hre : (chshOperator A₁ A₂ B₁ B₂ * (P ⊗ₖ Q)).trace.re =
          (A₁ * P).trace.re * ((B₁ * Q).trace.re + (B₂ * Q).trace.re) +
            (A₂ * P).trace.re * ((B₁ * Q).trace.re - (B₂ * Q).trace.re) := by
        have h1 : chshOperator A₁ A₂ B₁ B₂ * (P ⊗ₖ Q) =
            (A₁ * P) ⊗ₖ (B₁ * Q) + (A₁ * P) ⊗ₖ (B₂ * Q) +
              (A₂ * P) ⊗ₖ (B₁ * Q) - (A₂ * P) ⊗ₖ (B₂ * Q) := by
          unfold chshOperator
          rw [Matrix.add_mul, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
            Matrix.add_mul, Matrix.sub_mul, Matrix.kronecker_add, kronecker_sub_right]
          abel
        rw [h1, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
          Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
          Matrix.trace_kronecker]
        simp only [Complex.sub_re, Complex.add_re, Complex.mul_re,
          trace_mul_herm_psd_im_zero hA₁.1 hP, trace_mul_herm_psd_im_zero hA₂.1 hP,
          trace_mul_herm_psd_im_zero hB₁.1 hQ, trace_mul_herm_psd_im_zero hB₂.1 hQ,
          mul_zero, sub_zero]
        ring
      have htr : (P ⊗ₖ Q).trace.re = P.trace.re * Q.trace.re := by
        have hPi : P.trace.im = 0 := (Complex.le_def.mp hP.trace_nonneg).2.symm
        have hQi : Q.trace.im = 0 := (Complex.le_def.mp hQ.trace_nonneg).2.symm
        rw [Matrix.trace_kronecker, Complex.mul_re, hPi, hQi, mul_zero, sub_zero]
      rw [hre, htr]
      have ha1 := abs_trace_mul_le_of_dichotomic hA₁ hP
      have ha2 := abs_trace_mul_le_of_dichotomic hA₂ hP
      have hb1 := abs_trace_mul_le_of_dichotomic hB₁ hQ
      have hb2 := abs_trace_mul_le_of_dichotomic hB₂ hQ
      have hP0 : 0 ≤ P.trace.re := (Complex.le_def.mp hP.trace_nonneg).1
      have hQ0 : 0 ≤ Q.trace.re := (Complex.le_def.mp hQ.trace_nonneg).1
      set x₁ := (A₁ * P).trace.re
      set x₂ := (A₂ * P).trace.re
      set y₁ := (B₁ * Q).trace.re
      set y₂ := (B₂ * Q).trace.re
      have htri : |x₁ * (y₁ + y₂) + x₂ * (y₁ - y₂)| ≤
          |x₁| * |y₁ + y₂| + |x₂| * |y₁ - y₂| := by
        simpa [abs_mul] using abs_add_le (x₁ * (y₁ + y₂)) (x₂ * (y₁ - y₂))
      have hstep : |x₁| * |y₁ + y₂| + |x₂| * |y₁ - y₂| ≤
          P.trace.re * (|y₁ + y₂| + |y₁ - y₂|) := by
        nlinarith [abs_nonneg (y₁ + y₂), abs_nonneg (y₁ - y₂)]
      have hy : |y₁ + y₂| + |y₁ - y₂| ≤ 2 * Q.trace.re := by
        rcases abs_le.mp hb1 with ⟨h1l, h1u⟩
        rcases abs_le.mp hb2 with ⟨h2l, h2u⟩
        rcases le_total 0 (y₁ + y₂) with hpos1 | hneg1 <;>
          rcases le_total 0 (y₁ - y₂) with hpos2 | hneg2
        · rw [abs_of_nonneg hpos1, abs_of_nonneg hpos2]; linarith
        · rw [abs_of_nonneg hpos1, abs_of_nonpos hneg2]; linarith
        · rw [abs_of_nonpos hneg1, abs_of_nonneg hpos2]; linarith
        · rw [abs_of_nonpos hneg1, abs_of_nonpos hneg2]; linarith
      nlinarith
    | zero => simp
    | add M N _ _ hM hN =>
      rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, Matrix.trace_add, Complex.add_re]
      have := abs_add_le (chshOperator A₁ A₂ B₁ B₂ * M).trace.re
        (chshOperator A₁ A₂ B₁ B₂ * N).trace.re
      linarith
  have h := hcone (mem_productCone_of_isSeparable hρ)
  rw [ρ.trace_m, Complex.one_re, mul_one] at h
  exact h

theorem chsh_le_two_of_classical_mediator {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] {ρ : MState (a × b)}
    (hρ : ρ ∈ closure {σ : MState (a × b) | LocallyClassicallyMediated σ})
    {A₁ A₂ : Matrix a a ℂ} {B₁ B₂ : Matrix b b ℂ}
    (hA₁ : IsDichotomicHermitian A₁) (hA₂ : IsDichotomicHermitian A₂)
    (hB₁ : IsDichotomicHermitian B₁) (hB₂ : IsDichotomicHermitian B₂) :
    |chshExpectation ρ A₁ A₂ B₁ B₂| ≤ 2 :=
  chsh_le_two_of_isSeparable (isSeparable_of_mem_closure_locallyClassicallyMediated hρ)
    hA₁ hA₂ hB₁ hB₂

theorem partialTransposeB_localUnitary_conj {a b : Type*} [Fintype a] [Fintype b]
    (UA : Matrix a a ℂ) (UB : Matrix b b ℂ) (M : Matrix (a × b) (a × b) ℂ) :
    partialTransposeB ((UA ⊗ₖ UB) * M * (UA ⊗ₖ UB)ᴴ) =
      (UA ⊗ₖ UB.map (starRingEnd ℂ)) * partialTransposeB M *
        (UA ⊗ₖ UB.map (starRingEnd ℂ))ᴴ := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp only [partialTransposeB, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.map_apply, Complex.star_def,
    map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v1 _ => ?_
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun u1 _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u2 _ => Finset.sum_congr rfl fun u1 _ =>
    Finset.sum_congr rfl fun v2 _ => by ring

private theorem eigenvalues_multiset_eq_of_unitary_diag {d : Type*} [Fintype d] [DecidableEq d]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) {U : Matrix d d ℂ} (hU : Uᴴ * U = 1)
    (μ : d → ℝ) (hdiag : Uᴴ * H * U = Matrix.diagonal fun i => (μ i : ℂ)) :
    Multiset.map hH.eigenvalues Finset.univ.val = Multiset.map μ Finset.univ.val := by
  have hU_right : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hcp : H.charpoly = ∏ i : d, (Polynomial.X - Polynomial.C (μ i : ℂ)) := by
    have hconj : (Uᴴ * H * U).charpoly = H.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU_right, Matrix.one_mul]
    rw [← hconj, hdiag, Matrix.charpoly_diagonal]
  have hroots_prod : (∏ i : d, (Polynomial.X - Polynomial.C (μ i : ℂ))).roots =
      Multiset.map (fun i : d => (μ i : ℂ)) Finset.univ.val := by
    have hgen : ∀ s : Finset d,
        (∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i : ℂ))).roots =
          Multiset.map (fun i : d => (μ i : ℂ)) s.val := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have hne : (Polynomial.X - Polynomial.C (μ a : ℂ)) *
            ∏ i ∈ s, (Polynomial.X - Polynomial.C (μ i : ℂ)) ≠ 0 := by
          refine mul_ne_zero (Polynomial.X_sub_C_ne_zero _) ?_
          exact Finset.prod_ne_zero_iff.mpr fun i _ => Polynomial.X_sub_C_ne_zero _
        rw [Polynomial.roots_mul hne, Polynomial.roots_X_sub_C, ih,
          Finset.insert_val_of_notMem ha, Multiset.map_cons, Multiset.singleton_add]
    exact hgen Finset.univ
  have hroots := hH.roots_charpoly_eq_eigenvalues
  rw [hcp, hroots_prod] at hroots
  have hmap : Multiset.map Complex.ofReal (Multiset.map hH.eigenvalues Finset.univ.val) =
      Multiset.map Complex.ofReal (Multiset.map μ Finset.univ.val) := by
    rw [Multiset.map_map, Multiset.map_map]
    exact hroots.symm
  exact Multiset.map_injective Complex.ofReal_injective hmap

theorem traceNegativity_localUnitary_invariant {a b : Type*} [Fintype a] [DecidableEq a]
    [Fintype b] [DecidableEq b] (ρ : MState (a × b))
    (UA : 𝐔[a]) (UB : 𝐔[b]) :
    traceNegativity (ρ.U_conj ⟨UA.val ⊗ₖ UB.val, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
      have hA : UA.val * UA.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UA.property
      have hB : UB.val * UB.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UB.property
      rw [hA, hB, Matrix.one_kronecker_one]⟩) = traceNegativity ρ := by
  let U : 𝐔[a × b] := ⟨UA.val ⊗ₖ UB.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have hA : UA.val * UA.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UA.property
    have hB : UB.val * UB.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UB.property
    rw [hA, hB, Matrix.one_kronecker_one]⟩
  let W : Matrix (a × b) (a × b) ℂ := UA.val ⊗ₖ UB.val.map (starRingEnd ℂ)
  have hW : W * Wᴴ = 1 := by
    dsimp [W]
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    have hA : UA.val * UA.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UA.property
    have hB : UB.val.map (starRingEnd ℂ) * (UB.val.map (starRingEnd ℂ))ᴴ = 1 := by
      have hB0 : UB.val * UB.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UB.property
      ext i j
      have hij := congrFun₂ hB0 i j
      have hconj := congrArg (starRingEnd ℂ) hij
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, map_sum, map_mul,
        Complex.star_def, starRingEnd_self_apply, Matrix.map_apply] at hconj ⊢
      simpa only [apply_ite (starRingEnd ℂ), map_one, map_zero] using hconj
    rw [hA, hB, Matrix.one_kronecker_one]
  have hW' : Wᴴ * W = 1 := mul_eq_one_comm.mp hW
  have hcp : (partialTransposeB (ρ.U_conj U).m).charpoly = (partialTransposeB ρ.m).charpoly := by
    have hpt : partialTransposeB (ρ.U_conj U).m = W * partialTransposeB ρ.m * Wᴴ := by
      change partialTransposeB ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ) = _
      exact partialTransposeB_localUnitary_conj UA.val UB.val ρ.m
    rw [hpt, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hW', Matrix.one_mul]
  have hperm : Multiset.map (partialTransposeB_herm (ρ.U_conj U).M).H.eigenvalues Finset.univ.val =
      Multiset.map (partialTransposeB_herm ρ.M).H.eigenvalues Finset.univ.val := by
    have h1 := (partialTransposeB_herm (ρ.U_conj U).M).H.roots_charpoly_eq_eigenvalues
    have h2 := (partialTransposeB_herm ρ.M).H.roots_charpoly_eq_eigenvalues
    change (partialTransposeB (ρ.U_conj U).m).charpoly.roots = _ at h1
    change (partialTransposeB ρ.m).charpoly.roots = _ at h2
    rw [hcp] at h1
    have h12 : Multiset.map Complex.ofReal
          (Multiset.map (partialTransposeB_herm (ρ.U_conj U).M).H.eigenvalues Finset.univ.val) =
        Multiset.map Complex.ofReal
          (Multiset.map (partialTransposeB_herm ρ.M).H.eigenvalues Finset.univ.val) := by
      rw [Multiset.map_map, Multiset.map_map]
      exact h1.symm.trans h2
    exact Multiset.map_injective Complex.ofReal_injective h12
  unfold traceNegativity
  rw [Finset.sum_eq_multiset_sum, Finset.sum_eq_multiset_sum]
  change (Multiset.map ((fun x => max 0 (-x)) ∘
      (partialTransposeB_herm (ρ.U_conj U).M).H.eigenvalues) Finset.univ.val).sum =
    (Multiset.map ((fun x => max 0 (-x)) ∘
      (partialTransposeB_herm ρ.M).H.eigenvalues) Finset.univ.val).sum
  rw [← Multiset.map_map, ← Multiset.map_map, hperm]

end PartialTransposeAndLOCC

section DephasedBMVAndVisibilityThreshold

def sigmaX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

def sigmaY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

def pauliVec (nx ny nz : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (nx : ℂ) • sigmaX + (ny : ℂ) • sigmaY + (nz : ℂ) • sigmaZ

theorem pauliVec_isDichotomic {nx ny nz : ℝ} (h : nx ^ 2 + ny ^ 2 + nz ^ 2 = 1) :
    IsDichotomicHermitian (pauliVec nx ny nz) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliVec, sigmaX, sigmaY, sigmaZ]
  · ext i j
    have hC : (nx : ℂ) ^ 2 + (ny : ℂ) ^ 2 + (nz : ℂ) ^ 2 = 1 := by exact_mod_cast h
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, pauliVec, sigmaX, sigmaY, sigmaZ,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Fin.zero_eta,
        Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
        ite_true, Fin.reduceEq, ite_false]
    · linear_combination hC - (ny : ℂ) ^ 2 * hI
    · ring
    · ring
    · linear_combination hC - (ny : ℂ) ^ 2 * hI

def bmvPhase (φ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j => if i = 1 ∧ j = 1 then φ else 0

def bmvKet (φ : ℝ) : Ket (Fin 2 × Fin 2) :=
  phaseKet (bmvPhase φ)

def bmvState (φ : ℝ) : MState (Fin 2 × Fin 2) :=
  MState.pure (bmvKet φ)

def dephasingKraus (v : ℝ) (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then ((Real.sqrt ((1 + v) / 2) : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  else ((Real.sqrt ((1 - v) / 2) : ℝ) : ℂ) • sigmaZ

def dephasingMap (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : CPTPMap (Fin 2) (Fin 2) where
  map := MatrixMap.of_kraus (dephasingKraus v) (dephasingKraus v)
  cp := MatrixMap.of_kraus_isCompletelyPositive (dephasingKraus v)
  TP := by
    apply MatrixMap.IsTracePreserving.of_kraus_isTracePreserving
    ext i j
    simp only [Fin.sum_univ_two, Matrix.sum_apply, dephasingKraus, Fin.isValue, ite_true,
      Fin.reduceEq, ite_false, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply, Complex.star_def, Complex.conj_ofReal]
    have hZ : sigmaZᴴ * sigmaZ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;> simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hZ, Matrix.one_apply]
    have h1 : (Real.sqrt ((1 + v) / 2) : ℂ) * (Real.sqrt ((1 + v) / 2) : ℂ) =
        (((1 + v) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    have h2 : (Real.sqrt ((1 - v) / 2) : ℂ) * (Real.sqrt ((1 - v) / 2) : ℂ) =
        (((1 - v) / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
    by_cases hij : i = j
    · subst hij
      simp only [ite_true, mul_one]
      rw [h1, h2, ← Complex.ofReal_add]
      norm_cast
      ring
    · simp [hij]

def dephasedBMVState (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) : MState (Fin 2 × Fin 2) :=
  ((dephasingMap v hv0 hv1).prod (dephasingMap v hv0 hv1)) (bmvState φ)

private theorem dephasingMap_apply (v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    (dephasingMap v hv0 hv1).map X i j = (if i = j then (1 : ℂ) else (v : ℂ)) * X i j := by
  change (∑ k : Fin 2, dephasingKraus v k * X * (dephasingKraus v k)ᴴ) i j = _
  simp only [Fin.sum_univ_two, Matrix.add_apply, dephasingKraus, Fin.isValue, ite_true,
    Fin.reduceEq, ite_false, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_apply, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  have h1 : (Real.sqrt ((1 + v) / 2) : ℂ) * (Real.sqrt ((1 + v) / 2) : ℂ) =
      (((1 + v) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have h2 : (Real.sqrt ((1 - v) / 2) : ℂ) * (Real.sqrt ((1 - v) / 2) : ℂ) =
      (((1 - v) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hZ : (sigmaZ * X * sigmaZᴴ) i j = (if i = j then (1 : ℂ) else -1) * X i j := by
    have hZh : sigmaZᴴ = sigmaZ := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [sigmaZ]
    rw [hZh]
    fin_cases i <;> fin_cases j <;>
      simp [sigmaZ, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [hZ]
  have h1' : (Real.sqrt ((1 + v) / 2) : ℂ) * ((Real.sqrt ((1 + v) / 2) : ℂ) * X i j) =
      (((1 + v) / 2 : ℝ) : ℂ) * X i j := by rw [← mul_assoc, h1]
  have h2' : (Real.sqrt ((1 - v) / 2) : ℂ) *
      ((Real.sqrt ((1 - v) / 2) : ℂ) * ((if i = j then (1 : ℂ) else -1) * X i j)) =
      (((1 - v) / 2 : ℝ) : ℂ) * ((if i = j then (1 : ℂ) else -1) * X i j) := by
    rw [← mul_assoc, h2]
  rw [h1', h2']
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, one_mul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · simp only [hij, ite_false, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring

theorem dephasedBMVState_entry (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (p q : Fin 2 × Fin 2) :
    (dephasedBMVState φ v hv0 hv1).m p q =
      (if p.1 = q.1 then (1 : ℂ) else (v : ℂ)) * (if p.2 = q.2 then (1 : ℂ) else (v : ℂ)) *
        (bmvState φ).m p q := by
  change MatrixMap.kron (dephasingMap v hv0 hv1).map (dephasingMap v hv0 hv1).map (bmvState φ).m
    p q = _
  rw [MatrixMap.kron_def]
  simp_rw [dephasingMap_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single p.1 (fun a₁ _ ha₁ => Finset.sum_eq_zero fun a₂ _ =>
    Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => by simp [ha₁])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single q.1 (fun a₂ _ ha₂ => Finset.sum_eq_zero fun b₁ _ =>
    Finset.sum_eq_zero fun b₂ _ => by simp [ha₂])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single p.2 (fun b₁ _ hb₁ => Finset.sum_eq_zero fun b₂ _ => by
    simp [hb₁]) (fun h => absurd (Finset.mem_univ _) h)]
  rw [Finset.sum_eq_single q.2 (fun b₂ _ hb₂ => by simp [hb₂])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [and_self, ite_true, mul_one]

theorem dephasedBMVState_one (φ : ℝ) :
    dephasedBMVState φ 1 zero_le_one le_rfl = bmvState φ := by
  apply MState.ext_m
  ext p q
  rw [dephasedBMVState_entry]
  simp

def dephasedBMVEigs (φ v : ℝ) : Fin 2 × Fin 2 → ℝ
  | (0, 0) => (1 + v ^ 2 + 2 * v * Real.cos (φ / 2)) / 4
  | (0, 1) => (1 + v ^ 2 - 2 * v * Real.cos (φ / 2)) / 4
  | (1, 0) => (1 - v ^ 2 + 2 * v * Real.sin (φ / 2)) / 4
  | (1, 1) => (1 - v ^ 2 - 2 * v * Real.sin (φ / 2)) / 4

private def ptDiagD (φ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p =>
    if p = (0, 1) then Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I)
    else if p = (1, 0) then Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I)
    else 1

private def ptConstV : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    (1 / 2 : ℂ) * match p, q with
      | (0, 0), _ => 1
      | (0, 1), (0, 0) => 1
      | (0, 1), (0, 1) => -1
      | (0, 1), (1, 0) => Complex.I
      | (0, 1), (1, 1) => -Complex.I
      | (1, 0), (0, 0) => 1
      | (1, 0), (0, 1) => -1
      | (1, 0), (1, 0) => -Complex.I
      | (1, 0), (1, 1) => Complex.I
      | (1, 1), (0, 0) => 1
      | (1, 1), (0, 1) => 1
      | (1, 1), (1, 0) => -1
      | (1, 1), (1, 1) => -1

private theorem ptDiagD_unitary (φ : ℝ) : (ptDiagD φ)ᴴ * ptDiagD φ = 1 := by
  rw [ptDiagD, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext p
  rcases p with ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    simp only [Pi.star_apply, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.isValue,
      Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false, star_one, mul_one,
      Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, one_pow,
      Complex.ofReal_one]

private theorem ptConstV_unitary : ptConstVᴴ * ptConstV = 1 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, ptConstV, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      ite_true, ite_false, Complex.star_def, map_mul, map_neg, Complex.conj_I, map_div₀,
      map_one, map_ofNat] <;>
    first | ring1 | (ring_nf; rw [Complex.I_sq]; ring)

private theorem dephasedBMV_pt_unitary_diag (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ((ptDiagD φ)ᴴ * ptConstV)ᴴ * partialTransposeB (dephasedBMVState φ v hv0 hv1).m *
        ((ptDiagD φ)ᴴ * ptConstV) =
      Matrix.diagonal fun p => (dephasedBMVEigs φ v p : ℂ) := by
  set w : ℂ := Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) with hw
  set ws : ℂ := Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) with hws
  have hwws : w * ws = 1 := by
    rw [hw, hws, ← Complex.exp_add]
    have h0 : ((φ / 2 : ℝ) : ℂ) * Complex.I + ((-(φ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h0, Complex.exp_zero]
  have hw2 : w * w = Complex.exp ((φ : ℂ) * Complex.I) := by
    rw [hw, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hws2 : ws * ws = Complex.exp (((-φ : ℝ) : ℂ) * Complex.I) := by
    rw [hws, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hw_star : star w = ws := by
    rw [hw, hws, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
    ring
  have hws_star : star ws = w := by
    rw [← hw_star, star_star]
  have hcos : w + ws = 2 * (Real.cos (φ / 2) : ℂ) := by
    rw [hw, hws, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  have hsin : Complex.I * (ws - w) = 2 * (Real.sin (φ / 2) : ℂ) := by
    rw [hw, hws, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_sin]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination -(2 * Complex.sin ((φ / 2 : ℝ) : ℂ)) * hI
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    Matrix.of fun p q =>
      (1 / 4 : ℂ) * match p, q with
        | (0, 0), (0, 0) => 1
        | (0, 0), (0, 1) => (v : ℂ) * ws
        | (0, 0), (1, 0) => (v : ℂ) * w
        | (0, 0), (1, 1) => (v : ℂ) ^ 2
        | (0, 1), (0, 0) => (v : ℂ) * w
        | (0, 1), (0, 1) => 1
        | (0, 1), (1, 0) => (v : ℂ) ^ 2
        | (0, 1), (1, 1) => (v : ℂ) * ws
        | (1, 0), (0, 0) => (v : ℂ) * ws
        | (1, 0), (0, 1) => (v : ℂ) ^ 2
        | (1, 0), (1, 0) => 1
        | (1, 0), (1, 1) => (v : ℂ) * w
        | (1, 1), (0, 0) => (v : ℂ) ^ 2
        | (1, 1), (0, 1) => (v : ℂ) * w
        | (1, 1), (1, 0) => (v : ℂ) * ws
        | (1, 1), (1, 1) => 1
  have hconj_eq : ptDiagD φ * partialTransposeB (dephasedBMVState φ v hv0 hv1).m * (ptDiagD φ)ᴴ =
      A := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [ptDiagD, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [A, partialTransposeB, Matrix.of_apply, dephasedBMVState_entry, bmvState,
      MState.pure_apply, bmvKet, phaseKet_apply, bmvPhase, Pi.star_apply]
    have hhalf_star : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hw_ne : w ≠ 0 := Complex.exp_ne_zero _
    have hws_inv : ws = w⁻¹ := eq_inv_of_mul_eq_one_right hwws
    have hws_inv_star : star w⁻¹ = w := by rw [← hws_inv, hws_star]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.isValue, Fin.reduceEq, and_self,
        and_false, false_and, ite_true, ite_false, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one, one_mul, star_one, star_mul', hhalf_star, ← hw, ← hws, hw_star, hws_inv,
        hws_inv_star, ← hw2] <;>
      field_simp [hw_ne] <;> ring
  have hmul : ((ptDiagD φ)ᴴ * ptConstV)ᴴ * partialTransposeB (dephasedBMVState φ v hv0 hv1).m *
      ((ptDiagD φ)ᴴ * ptConstV) =
      ptConstVᴴ * (ptDiagD φ * partialTransposeB (dephasedBMVState φ v hv0 hv1).m * (ptDiagD φ)ᴴ) *
        ptConstV := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  rw [hmul, hconj_eq]
  have hright : A * ptConstV =
      ptConstV * Matrix.diagonal fun p => (dephasedBMVEigs φ v p : ℂ) := by
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_diagonal]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, A, ptConstV,
        dephasedBMVEigs, Matrix.of_apply, Fin.zero_eta, Fin.mk_one, Complex.ofReal_div,
        Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_one, Complex.ofReal_ofNat] <;>
      first
        | linear_combination (1 / 8 : ℂ) * (v : ℂ) * hcos
        | linear_combination -(1 / 8 : ℂ) * (v : ℂ) * hcos
        | linear_combination (1 / 8 : ℂ) * (v : ℂ) * hsin
        | linear_combination -(1 / 8 : ℂ) * (v : ℂ) * hsin
        | linear_combination (1 / 8 : ℂ) * Complex.I * (v : ℂ) * hsin +
            (-(1 / 8 : ℂ) * (v : ℂ) * (ws - w)) * hI
        | linear_combination -(1 / 8 : ℂ) * Complex.I * (v : ℂ) * hsin +
            ((1 / 8 : ℂ) * (v : ℂ) * (ws - w)) * hI
  rw [Matrix.mul_assoc, hright, ← Matrix.mul_assoc, ptConstV_unitary, Matrix.one_mul]

theorem dephasedBMV_partialTranspose_eigenvalues_perm (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    Multiset.map (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H.eigenvalues
        Finset.univ.val =
      Multiset.map (dephasedBMVEigs φ v) Finset.univ.val := by
  have hU : ((ptDiagD φ)ᴴ * ptConstV)ᴴ * ((ptDiagD φ)ᴴ * ptConstV) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (ptDiagD φ), mul_eq_one_comm.mp (ptDiagD_unitary φ),
      Matrix.one_mul, ptConstV_unitary]
  exact eigenvalues_multiset_eq_of_unitary_diag
    (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H hU (dephasedBMVEigs φ v)
    (dephasedBMV_pt_unitary_diag φ v hv0 hv1)

theorem dephasedBMV_min_eigenvalue (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    let m := min ((1 + v ^ 2 - 2 * v * |Real.cos (φ / 2)|) / 4)
      ((1 - v ^ 2 - 2 * v * |Real.sin (φ / 2)|) / 4)
    (∀ i : Fin 2 × Fin 2,
      m ≤ (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H.eigenvalues i) ∧
    (∃ i : Fin 2 × Fin 2,
      (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H.eigenvalues i = m) ∧
    (1 - v ^ 2 - 2 * v * |Real.sin (φ / 2)| < 0 →
      m = (1 - v ^ 2 - 2 * v * |Real.sin (φ / 2)|) / 4) := by
  intro m
  have hperm := dephasedBMV_partialTranspose_eigenvalues_perm φ v hv0 hv1
  have hle_eig : ∀ p : Fin 2 × Fin 2, m ≤ dephasedBMVEigs φ v p := by
    intro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [dephasedBMVEigs]
    · exact (min_le_left _ _).trans (by
        have h : -|Real.cos (φ / 2)| ≤ Real.cos (φ / 2) := neg_abs_le _
        nlinarith)
    · exact (min_le_left _ _).trans (by
        have h : Real.cos (φ / 2) ≤ |Real.cos (φ / 2)| := le_abs_self _
        nlinarith)
    · exact (min_le_right _ _).trans (by
        have h : -|Real.sin (φ / 2)| ≤ Real.sin (φ / 2) := neg_abs_le _
        nlinarith)
    · exact (min_le_right _ _).trans (by
        have h : Real.sin (φ / 2) ≤ |Real.sin (φ / 2)| := le_abs_self _
        nlinarith)
  have hatt_c : ∃ p : Fin 2 × Fin 2,
      dephasedBMVEigs φ v p = (1 + v ^ 2 - 2 * v * |Real.cos (φ / 2)|) / 4 := by
    by_cases hc : 0 ≤ Real.cos (φ / 2)
    · exact ⟨(0, 1), by simp [dephasedBMVEigs, abs_of_nonneg hc]⟩
    · exact ⟨(0, 0), by simp only [dephasedBMVEigs, abs_of_neg (lt_of_not_ge hc)]; ring⟩
  have hatt_s : ∃ p : Fin 2 × Fin 2,
      dephasedBMVEigs φ v p = (1 - v ^ 2 - 2 * v * |Real.sin (φ / 2)|) / 4 := by
    by_cases hs : 0 ≤ Real.sin (φ / 2)
    · exact ⟨(1, 1), by simp [dephasedBMVEigs, abs_of_nonneg hs]⟩
    · exact ⟨(1, 0), by simp only [dephasedBMVEigs, abs_of_neg (lt_of_not_ge hs)]; ring⟩
  have hatt : ∃ p : Fin 2 × Fin 2, dephasedBMVEigs φ v p = m := by
    rcases le_total ((1 + v ^ 2 - 2 * v * |Real.cos (φ / 2)|) / 4)
      ((1 - v ^ 2 - 2 * v * |Real.sin (φ / 2)|) / 4) with hle | hge
    · obtain ⟨p, hp⟩ := hatt_c
      exact ⟨p, hp.trans (min_eq_left hle).symm⟩
    · obtain ⟨p, hp⟩ := hatt_s
      exact ⟨p, hp.trans (min_eq_right hge).symm⟩
  have hc_nonneg : 0 ≤ (1 + v ^ 2 - 2 * v * |Real.cos (φ / 2)|) / 4 := by
    have hcs := Real.sin_sq_add_cos_sq (φ / 2)
    have hsq : 0 ≤ (1 - v * |Real.cos (φ / 2)|) ^ 2 + (v * Real.sin (φ / 2)) ^ 2 := by positivity
    have habs : |Real.cos (φ / 2)| ^ 2 = Real.cos (φ / 2) ^ 2 := sq_abs _
    nlinarith
  refine ⟨?_, ?_, fun hneg => min_eq_right (by linarith)⟩
  · intro i
    have hmem : (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H.eigenvalues i ∈
        Multiset.map (dephasedBMVEigs φ v) Finset.univ.val := by
      rw [← hperm]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    obtain ⟨p, -, hp⟩ := Multiset.mem_map.mp hmem
    rw [← hp]
    exact hle_eig p
  · obtain ⟨p, hp⟩ := hatt
    have hmem : dephasedBMVEigs φ v p ∈
        Multiset.map (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H.eigenvalues
          Finset.univ.val := by
      rw [hperm]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ p)
    obtain ⟨i, -, hi⟩ := Multiset.mem_map.mp hmem
    exact ⟨i, hi.trans hp⟩

theorem dephasedBMV_traceNegativity (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    traceNegativity (dephasedBMVState φ v hv0 hv1) =
      max 0 ((v ^ 2 + 2 * v * |Real.sin (φ / 2)| - 1) / 4) := by
  have hperm := dephasedBMV_partialTranspose_eigenvalues_perm φ v hv0 hv1
  unfold traceNegativity
  rw [Finset.sum_eq_multiset_sum]
  change (Multiset.map ((fun x => max 0 (-x)) ∘
      (partialTransposeB_herm (dephasedBMVState φ v hv0 hv1).M).H.eigenvalues)
      Finset.univ.val).sum = _
  rw [← Multiset.map_map, hperm, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
  simp only [Function.comp_apply, Fintype.sum_prod_type, Fin.sum_univ_two, dephasedBMVEigs]
  have hcs := Real.sin_sq_add_cos_sq (φ / 2)
  have h1 : 0 ≤ (1 + v ^ 2 + 2 * v * Real.cos (φ / 2)) / 4 := by
    nlinarith [sq_nonneg (1 + v * Real.cos (φ / 2)), sq_nonneg (v * Real.sin (φ / 2))]
  have h2 : 0 ≤ (1 + v ^ 2 - 2 * v * Real.cos (φ / 2)) / 4 := by
    nlinarith [sq_nonneg (1 - v * Real.cos (φ / 2)), sq_nonneg (v * Real.sin (φ / 2))]
  rw [max_eq_left (by linarith : -((1 + v ^ 2 + 2 * v * Real.cos (φ / 2)) / 4) ≤ 0),
    max_eq_left (by linarith : -((1 + v ^ 2 - 2 * v * Real.cos (φ / 2)) / 4) ≤ 0),
    zero_add, zero_add]
  by_cases hs : 0 ≤ Real.sin (φ / 2)
  · have h3 : 0 ≤ (1 - v ^ 2 + 2 * v * Real.sin (φ / 2)) / 4 := by
      nlinarith [mul_nonneg hv0 hs]
    rw [max_eq_left (by linarith), zero_add, abs_of_nonneg hs]
    congr 1
    ring
  · have h3 : 0 ≤ (1 - v ^ 2 - 2 * v * Real.sin (φ / 2)) / 4 := by
      have hs' : Real.sin (φ / 2) < 0 := lt_of_not_ge hs
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hv0 hs'.le]
    rw [max_eq_left (show -((1 - v ^ 2 - 2 * v * Real.sin (φ / 2)) / 4) ≤ 0 by linarith),
      add_zero, abs_of_neg (lt_of_not_ge hs)]
    congr 1
    ring

def bmvCritVisibility (φ : ℝ) : ℝ :=
  Real.sqrt (1 + Real.sin (φ / 2) ^ 2) - |Real.sin (φ / 2)|

theorem bmvCritVisibility_bounds (φ : ℝ) :
    0 < bmvCritVisibility φ ∧ bmvCritVisibility φ ≤ 1 := by
  unfold bmvCritVisibility
  have h1 : 0 ≤ 1 + Real.sin (φ / 2) ^ 2 := by positivity
  have hsq : |Real.sin (φ / 2)| < Real.sqrt (1 + Real.sin (φ / 2) ^ 2) := by
    rw [← Real.sqrt_sq (abs_nonneg _)]
    refine Real.sqrt_lt_sqrt (sq_nonneg _) ?_
    rw [sq_abs]
    linarith
  have hle : Real.sqrt (1 + Real.sin (φ / 2) ^ 2) ≤ 1 + |Real.sin (φ / 2)| := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + |Real.sin (φ / 2)|)]
    refine Real.sqrt_le_sqrt ?_
    rw [add_sq, sq_abs]
    nlinarith [abs_nonneg (Real.sin (φ / 2))]
  exact ⟨by linarith, by linarith⟩

theorem visibility_le_crit_iff {φ v : ℝ} (hv0 : 0 ≤ v) :
    v ≤ bmvCritVisibility φ ↔ v ^ 2 + 2 * v * |Real.sin (φ / 2)| ≤ 1 := by
  unfold bmvCritVisibility
  set s : ℝ := |Real.sin (φ / 2)|
  have hs0 : 0 ≤ s := abs_nonneg _
  have h1 : 0 ≤ 1 + s ^ 2 := by positivity
  have hsq_r : Real.sqrt (1 + s ^ 2) ^ 2 = 1 + s ^ 2 := by
    simpa [s, sq_abs] using Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + Real.sin (φ / 2) ^ 2)
  have hrt : Real.sqrt (1 + Real.sin (φ / 2) ^ 2) = Real.sqrt (1 + s ^ 2) := by
    simp [s, sq_abs]
  rw [hrt]
  constructor
  · intro hle
    have hsum : v + s ≤ Real.sqrt (1 + s ^ 2) := by linarith
    have h2 : (v + s) ^ 2 ≤ Real.sqrt (1 + s ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by linarith) hsum 2
    nlinarith
  · intro hq
    have h2 : (v + s) ^ 2 ≤ Real.sqrt (1 + s ^ 2) ^ 2 := by nlinarith
    have hsum : v + s ≤ Real.sqrt (1 + s ^ 2) :=
      (sq_le_sq₀ (by linarith) (Real.sqrt_nonneg _)).mp h2
    linarith

private theorem blochState_posSemidef {nx ny nz : ℝ} (h : nx ^ 2 + ny ^ 2 + nz ^ 2 ≤ 1) :
    ((1 / 2 : ℂ) • (1 + pauliVec nx ny nz)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    (fin_cases i <;> fin_cases j <;> simp [pauliVec, sigmaX, sigmaY, sigmaZ]) <;> ring
  · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.add_apply,
      Matrix.one_apply, pauliVec, sigmaX, sigmaY, sigmaZ, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ite_true, Fin.reduceEq, ite_false,
      Pi.star_apply]
    set a0 := v 0
    set a1 := v 1
    have hval : star a0 * ((1 / 2 : ℂ) * (1 + ((nx : ℂ) * 0 + (ny : ℂ) * 0 + (nz : ℂ) * 1)) * a0 +
          (1 / 2 : ℂ) * (0 + ((nx : ℂ) * 1 + (ny : ℂ) * -Complex.I + (nz : ℂ) * 0)) * a1) +
        star a1 * ((1 / 2 : ℂ) * (0 + ((nx : ℂ) * 1 + (ny : ℂ) * Complex.I + (nz : ℂ) * 0)) * a0 +
          (1 / 2 : ℂ) * (1 + ((nx : ℂ) * 0 + (ny : ℂ) * 0 + (nz : ℂ) * -1)) * a1) =
        (((1 / 2 : ℝ) * ((1 + nz) * ‖a0‖ ^ 2 + (1 - nz) * ‖a1‖ ^ 2 +
          2 * (nx * (star a0 * a1).re + ny * (star a0 * a1).im)) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.neg_re,
          Complex.div_re, Complex.one_re, Complex.zero_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
          Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.div_im, Complex.one_im,
          Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat,
          Complex.normSq_apply, Complex.sq_norm]
        ring
      · simp only [Complex.star_def, Complex.add_re, Complex.mul_re, Complex.neg_re,
          Complex.div_re, Complex.one_re, Complex.zero_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
          Complex.add_im, Complex.mul_im, Complex.neg_im, Complex.div_im, Complex.one_im,
          Complex.zero_im, Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
        ring
    rw [hval, Complex.zero_le_real]
    have hcs1 : (nx * (star a0 * a1).re + ny * (star a0 * a1).im) ^ 2 ≤
        (nx ^ 2 + ny ^ 2) * (‖a0‖ * ‖a1‖) ^ 2 := by
      have hnorm : (star a0 * a1).re ^ 2 + (star a0 * a1).im ^ 2 = (‖a0‖ * ‖a1‖) ^ 2 := by
        have h1 : Complex.normSq (star a0 * a1) = ‖star a0 * a1‖ ^ 2 :=
          Complex.normSq_eq_norm_sq _
        rw [Complex.normSq_apply, norm_mul, norm_star] at h1
        linarith
      nlinarith [sq_nonneg (nx * (star a0 * a1).im - ny * (star a0 * a1).re)]
    have hxy : nx ^ 2 + ny ^ 2 ≤ (1 + nz) * (1 - nz) := by nlinarith
    have hprod_nonneg : 0 ≤ (1 + nz) * (1 - nz) := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have h1pz : 0 ≤ 1 + nz := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have h1mz : 0 ≤ 1 - nz := by nlinarith [sq_nonneg nx, sq_nonneg ny]
    have hprod : (nx * (star a0 * a1).re + ny * (star a0 * a1).im) ^ 2 ≤
        ((1 + nz) * ‖a0‖ ^ 2) * ((1 - nz) * ‖a1‖ ^ 2) := by
      have h0 : 0 ≤ (‖a0‖ * ‖a1‖) ^ 2 := by positivity
      calc (nx * (star a0 * a1).re + ny * (star a0 * a1).im) ^ 2
          ≤ (nx ^ 2 + ny ^ 2) * (‖a0‖ * ‖a1‖) ^ 2 := hcs1
        _ ≤ (1 + nz) * (1 - nz) * (‖a0‖ * ‖a1‖) ^ 2 := mul_le_mul_of_nonneg_right hxy h0
        _ = ((1 + nz) * ‖a0‖ ^ 2) * ((1 - nz) * ‖a1‖ ^ 2) := by ring
    have hsum_nonneg : 0 ≤ (1 + nz) * ‖a0‖ ^ 2 + (1 - nz) * ‖a1‖ ^ 2 := by positivity
    have ham : 4 * (((1 + nz) * ‖a0‖ ^ 2) * ((1 - nz) * ‖a1‖ ^ 2)) ≤
        ((1 + nz) * ‖a0‖ ^ 2 + (1 - nz) * ‖a1‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((1 + nz) * ‖a0‖ ^ 2 - (1 - nz) * ‖a1‖ ^ 2)]
    have hsq2 : (2 * (nx * (star a0 * a1).re + ny * (star a0 * a1).im)) ^ 2 ≤
        ((1 + nz) * ‖a0‖ ^ 2 + (1 - nz) * ‖a1‖ ^ 2) ^ 2 := by linarith
    have habs2 : |2 * (nx * (star a0 * a1).re + ny * (star a0 * a1).im)| ≤
        (1 + nz) * ‖a0‖ ^ 2 + (1 - nz) * ‖a1‖ ^ 2 := by
      rw [← abs_of_nonneg hsum_nonneg]
      exact sq_le_sq.mp hsq2
    linarith [(abs_le.mp habs2).1]

private def rotPhaseU (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal fun i => if i = 0 then 1 else Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I)

private theorem rotPhaseU_unitary (φ : ℝ) : (rotPhaseU φ)ᴴ * rotPhaseU φ = 1 := by
  rw [rotPhaseU, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext i
  fin_cases i <;>
    simp only [Pi.star_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, Fin.reduceEq, ite_true,
      ite_false, star_one, mul_one, Complex.star_def, Complex.conj_mul',
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]

theorem dephasedBMV_isSeparable_of_le_crit {φ v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (hcrit : v ≤ bmvCritVisibility φ) :
    (dephasedBMVState φ v hv0 hv1).IsSeparable := by
  have hq : v ^ 2 + 2 * v * |Real.sin (φ / 2)| ≤ 1 :=
    (visibility_le_crit_iff hv0).mp hcrit
  set c : ℝ := Real.cos (φ / 2) with hc
  set s : ℝ := Real.sin (φ / 2) with hs
  set r : ℝ := Real.sqrt (v * |s|) with hr
  set sgn : ℝ := if 0 ≤ s then -1 else 1 with hsgn
  have hr2 : r ^ 2 = v * |s| := Real.sq_sqrt (mul_nonneg hv0 (abs_nonneg _))
  have hsgn2 : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_r2 : sgn * r ^ 2 = -(v * s) := by
    rw [hr2]
    dsimp [sgn]
    split_ifs with h
    · rw [abs_of_nonneg h]; ring
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  let signVal : Bool → ℝ := fun b => if b then 1 else -1
  let wgt : Bool → ℝ := fun b => if b then (1 + c) / 2 else (1 - c) / 2
  have hwgt_nonneg : ∀ b : Bool, 0 ≤ wgt b := fun b => by
    have hcb := abs_le.mp (Real.abs_cos_le_one (φ / 2))
    cases b <;> dsimp [wgt, c] <;> linarith
  let ρA : Bool → Bool → Bool → Matrix (Fin 2) (Fin 2) ℂ := fun η ε₁ ε₂ =>
    (1 / 2 : ℂ) • (1 + pauliVec (signVal η * v) (signVal ε₁ * r) (signVal ε₂ * r))
  let ρB : Bool → Bool → Bool → Matrix (Fin 2) (Fin 2) ℂ := fun η ε₁ ε₂ =>
    (1 / 2 : ℂ) •
      (1 + pauliVec (signVal η * v) (signVal ε₂ * (sgn * r)) (signVal ε₁ * (sgn * r)))
  have hρA_psd : ∀ η ε₁ ε₂, (ρA η ε₁ ε₂).PosSemidef := fun η ε₁ ε₂ => by
    refine blochState_posSemidef ?_
    have hsv : ∀ b : Bool, signVal b ^ 2 = 1 := fun b => by cases b <;> norm_num [signVal]
    simp only [mul_pow, hsv, one_mul, hr2]
    linarith
  have hρB_psd : ∀ η ε₁ ε₂, (ρB η ε₁ ε₂).PosSemidef := fun η ε₁ ε₂ => by
    refine blochState_posSemidef ?_
    have hsv : ∀ b : Bool, signVal b ^ 2 = 1 := fun b => by cases b <;> norm_num [signVal]
    simp only [mul_pow, hsv, hsgn2, one_mul, hr2]
    linarith
  let M0 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
    ∑ η : Bool, ∑ ε₁ : Bool, ∑ ε₂ : Bool,
      ((wgt η / 4 : ℝ) : ℂ) • (ρA η ε₁ ε₂ ⊗ₖ ρB η ε₁ ε₂)
  have hM0_cone : M0 ∈ productCone (Fin 2) (Fin 2) :=
    sum_mem fun η _ => sum_mem fun ε₁ _ => sum_mem fun ε₂ _ =>
      smul_mem_productCone
        (AddSubmonoid.subset_closure ⟨ρA η ε₁ ε₂, ρB η ε₁ ε₂, hρA_psd η ε₁ ε₂,
          hρB_psd η ε₁ ε₂, rfl⟩)
        (Complex.zero_le_real.mpr (div_nonneg (hwgt_nonneg η) (by norm_num)))
  have hM0_eq : M0 = (rotPhaseU φ ⊗ₖ rotPhaseU φ) * (dephasedBMVState φ v hv0 hv1).m *
      (rotPhaseU φ ⊗ₖ rotPhaseU φ)ᴴ := by
    set w : ℂ := Complex.exp (((φ / 2 : ℝ) : ℂ) * Complex.I) with hw
    set ws : ℂ := Complex.exp (((-(φ / 2) : ℝ) : ℂ) * Complex.I) with hws
    have hwws : w * ws = 1 := by
      rw [hw, hws, ← Complex.exp_add]
      have h0 : ((φ / 2 : ℝ) : ℂ) * Complex.I + ((-(φ / 2) : ℝ) : ℂ) * Complex.I = 0 := by
        push_cast; ring
      rw [h0, Complex.exp_zero]
    have hw_star : star w = ws := by
      rw [hw, hws, Complex.star_def, ← Complex.exp_conj]
      congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]; ring
    have hws_star : star ws = w := by rw [← hw_star, star_star]
    have hw2 : w * w = Complex.exp ((φ : ℂ) * Complex.I) := by
      rw [hw, ← Complex.exp_add]; congr 1; push_cast; ring
    have hexp_star : star (Complex.exp ((φ : ℂ) * Complex.I)) = ws * ws := by
      rw [← hw2, star_mul', hw_star]
    have hw_euler : w = (c : ℂ) + Complex.I * (s : ℂ) := by
      rw [hw, Complex.exp_mul_I, hc, hs, Complex.ofReal_cos, Complex.ofReal_sin]; ring
    have hws_euler : ws = (c : ℂ) - Complex.I * (s : ℂ) := by
      rw [hws, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, hc, hs,
        Complex.ofReal_cos, Complex.ofReal_sin]
      ring
    have hsgn_r2C : (sgn : ℂ) * (r : ℂ) ^ 2 = -((v : ℂ) * (s : ℂ)) := by exact_mod_cast hsgn_r2
    have hU : rotPhaseU φ ⊗ₖ rotPhaseU φ = Matrix.diagonal fun p : Fin 2 × Fin 2 =>
        (if p.1 = 0 then (1 : ℂ) else ws) * (if p.2 = 0 then (1 : ℂ) else ws) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
        simp [rotPhaseU, Matrix.kroneckerMap_apply, hws]
    rw [hU, Matrix.diagonal_conjTranspose]
    ext ⟨i, j⟩ ⟨k, l⟩
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    have hhalf_star : star (1 / 2 : ℂ) = 1 / 2 := by simp
    simp only [M0, Matrix.smul_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_bool, ρA, ρB, signVal, wgt, pauliVec, sigmaX, sigmaY, sigmaZ,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul, dephasedBMVState_entry, bmvState,
      MState.pure_apply, bmvKet, phaseKet_apply, bmvPhase, Pi.star_apply]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Bool.false_eq_true, ite_true, Fin.reduceEq, ite_false,
        and_self, and_false, false_and, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
        mul_one, one_mul, star_one, star_mul', hhalf_star, hw_star, hws_star, ← hw2,
        Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat] <;>
      first
        | ring1
        | linear_combination (1 / 4 : ℂ) * (v : ℂ) * hw_euler.symm +
            (-(1 / 4 : ℂ) * Complex.I) * hsgn_r2C
        | linear_combination (1 / 4 : ℂ) * (v : ℂ) * hws_euler.symm +
            ((1 / 4 : ℂ) * Complex.I) * hsgn_r2C
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) ^ 2 * (w * ws) = (1 / 4 : ℂ) * (v : ℂ) ^ 2 := by
            rw [hwws]; ring
           linear_combination -h1)
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) ^ 2 * (w * ws) * (w * ws) =
              (1 / 4 : ℂ) * (v : ℂ) ^ 2 := by rw [hwws]; ring
           linear_combination -h1)
        | (have h1 : (1 / 4 : ℂ) * (w * ws) ^ 4 = 1 / 4 := by rw [hwws]; ring
           linear_combination -h1)
        | (have h1 : (1 / 4 : ℂ) * (w * ws) * (w * ws) = 1 / 4 := by rw [hwws]; ring
           linear_combination -h1)
        | (have h1 : (1 / 4 : ℂ) * (w * ws) = 1 / 4 := by rw [hwws]; ring
           linear_combination -h1)
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) * (w * ws) * (w * ws) =
              (1 / 4 : ℂ) * (v : ℂ) := by rw [hwws]; ring
           linear_combination -h1)
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) * (w * ws) * ws = (1 / 4 : ℂ) * (v : ℂ) * ws := by
            rw [hwws]; ring
           linear_combination -h1 + (1 / 4 : ℂ) * (v : ℂ) * hws_euler.symm +
             ((1 / 4 : ℂ) * Complex.I) * hsgn_r2C)
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) * (w * ws) * w = (1 / 4 : ℂ) * (v : ℂ) * w := by
            rw [hwws]; ring
           linear_combination -h1 + (1 / 4 : ℂ) * (v : ℂ) * hw_euler.symm +
             (-(1 / 4 : ℂ) * Complex.I) * hsgn_r2C)
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) * (w * ws) * (w * ws) * ws =
              (1 / 4 : ℂ) * (v : ℂ) * ws := by rw [hwws]; ring
           linear_combination -h1 + (1 / 4 : ℂ) * (v : ℂ) * hws_euler.symm +
             ((1 / 4 : ℂ) * Complex.I) * hsgn_r2C)
        | (have h1 : (1 / 4 : ℂ) * (v : ℂ) * (w * ws) * (w * ws) * w =
              (1 / 4 : ℂ) * (v : ℂ) * w := by rw [hwws]; ring
           linear_combination -h1 + (1 / 4 : ℂ) * (v : ℂ) * hw_euler.symm +
             (-(1 / 4 : ℂ) * Complex.I) * hsgn_r2C)
  apply isSeparable_of_mem_productCone
  have hback : (dephasedBMVState φ v hv0 hv1).m =
      ((rotPhaseU φ)ᴴ ⊗ₖ (rotPhaseU φ)ᴴ) * M0 * ((rotPhaseU φ)ᴴ ⊗ₖ (rotPhaseU φ)ᴴ)ᴴ := by
    rw [hM0_eq, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose]
    have hUU : ((rotPhaseU φ)ᴴ ⊗ₖ (rotPhaseU φ)ᴴ) * (rotPhaseU φ ⊗ₖ rotPhaseU φ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, rotPhaseU_unitary, Matrix.one_kronecker_one]
    have hUU' : (rotPhaseU φ ⊗ₖ rotPhaseU φ)ᴴ * (rotPhaseU φ ⊗ₖ rotPhaseU φ) = 1 := by
      rw [Matrix.conjTranspose_kronecker]; exact hUU
    calc (dephasedBMVState φ v hv0 hv1).m
        = 1 * (dephasedBMVState φ v hv0 hv1).m * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = (((rotPhaseU φ)ᴴ ⊗ₖ (rotPhaseU φ)ᴴ) * (rotPhaseU φ ⊗ₖ rotPhaseU φ)) *
            (dephasedBMVState φ v hv0 hv1).m *
            ((rotPhaseU φ ⊗ₖ rotPhaseU φ)ᴴ * (rotPhaseU φ ⊗ₖ rotPhaseU φ)) := by
          rw [hUU, hUU']
      _ = _ := by
          rw [Matrix.conjTranspose_kronecker]
          simp only [Matrix.mul_assoc]
  rw [hback]
  exact local_kron_conj_mem_productCone hM0_cone (rotPhaseU φ)ᴴ (rotPhaseU φ)ᴴ

theorem dephasedBMV_entanglement_threshold_iff (φ v : ℝ) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    ((dephasedBMVState φ v hv0 hv1).IsSeparable ↔ v ≤ bmvCritVisibility φ) ∧
    (IsPPT (dephasedBMVState φ v hv0 hv1) ↔ v ≤ bmvCritVisibility φ) ∧
    (traceNegativity (dephasedBMVState φ v hv0 hv1) = 0 ↔ v ≤ bmvCritVisibility φ) ∧
    (¬ (dephasedBMVState φ v hv0 hv1).IsSeparable ↔ bmvCritVisibility φ < v) ∧
    (0 < traceNegativity (dephasedBMVState φ v hv0 hv1) ↔ bmvCritVisibility φ < v) := by
  have hppt_iff : IsPPT (dephasedBMVState φ v hv0 hv1) ↔ v ≤ bmvCritVisibility φ := by
    rw [← traceNegativity_eq_zero_iff_isPPT, dephasedBMV_traceNegativity,
      visibility_le_crit_iff hv0]
    constructor
    · intro h
      have hle := le_max_right (0 : ℝ) ((v ^ 2 + 2 * v * |Real.sin (φ / 2)| - 1) / 4)
      linarith
    · intro h
      exact max_eq_left (by linarith)
  have hsep_iff : (dephasedBMVState φ v hv0 hv1).IsSeparable ↔ v ≤ bmvCritVisibility φ :=
    ⟨fun h => hppt_iff.mp (isPPT_of_isSeparable h), dephasedBMV_isSeparable_of_le_crit hv0 hv1⟩
  have hneg0 : traceNegativity (dephasedBMVState φ v hv0 hv1) = 0 ↔ v ≤ bmvCritVisibility φ := by
    rw [traceNegativity_eq_zero_iff_isPPT, hppt_iff]
  have hnotsep : ¬ (dephasedBMVState φ v hv0 hv1).IsSeparable ↔ bmvCritVisibility φ < v := by
    rw [hsep_iff, not_le]
  have hnegpos : 0 < traceNegativity (dephasedBMVState φ v hv0 hv1) ↔ bmvCritVisibility φ < v := by
    rw [traceNegativity_pos_iff_not_isPPT, hppt_iff, not_le]
  exact ⟨hsep_iff, hppt_iff, hneg0, hnotsep, hnegpos⟩

end DephasedBMVAndVisibilityThreshold

section PureBMVNegativityCHSHAndTwoPaths

def bmvCHSHValue (φ : ℝ) : ℝ :=
  2 * Real.sqrt (1 + Real.sin (φ / 2) ^ 2)

theorem bmvCHSHValue_eq (φ : ℝ) :
    0 < 1 + Real.sin (φ / 2) ^ 2 ∧
    bmvCHSHValue φ = 2 * Real.sqrt (1 + Real.sin (φ / 2) ^ 2) :=
  ⟨by positivity, rfl⟩

theorem bmv_pure_eigenvalues_and_negativity (φ : ℝ) :
    Multiset.map (partialTransposeB_herm (bmvState φ).M).H.eigenvalues Finset.univ.val =
      Multiset.map (fun p : Fin 2 × Fin 2 =>
        match p with
        | (0, 0) => (1 + Real.cos (φ / 2)) / 2
        | (0, 1) => (1 - Real.cos (φ / 2)) / 2
        | (1, 0) => Real.sin (φ / 2) / 2
        | (1, 1) => -(Real.sin (φ / 2) / 2)) Finset.univ.val ∧
    traceNegativity (bmvState φ) = |Real.sin (φ / 2)| / 2 ∧
    (0 < traceNegativity (bmvState φ) ↔ Real.sin (φ / 2) ≠ 0) ∧
    traceNegativity (bmvState φ) ≤ 1 / 2 ∧
    traceNegativity (bmvState Real.pi) = 1 / 2 := by
  have hperm1 := dephasedBMV_partialTranspose_eigenvalues_perm φ 1 zero_le_one le_rfl
  rw [dephasedBMVState_one] at hperm1
  have hf_eq : dephasedBMVEigs φ 1 = fun p : Fin 2 × Fin 2 =>
      match p with
      | (0, 0) => (1 + Real.cos (φ / 2)) / 2
      | (0, 1) => (1 - Real.cos (φ / 2)) / 2
      | (1, 0) => Real.sin (φ / 2) / 2
      | (1, 1) => -(Real.sin (φ / 2) / 2) := by
    ext ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp only [dephasedBMVEigs] <;> ring
  rw [hf_eq] at hperm1
  have hneg : traceNegativity (bmvState φ) = |Real.sin (φ / 2)| / 2 := by
    have h := dephasedBMV_traceNegativity φ 1 zero_le_one le_rfl
    rw [dephasedBMVState_one] at h
    rw [h]
    have hsimp : ((1 : ℝ) ^ 2 + 2 * 1 * |Real.sin (φ / 2)| - 1) / 4 = |Real.sin (φ / 2)| / 2 := by
      ring
    rw [hsimp, max_eq_right (by positivity)]
  have hpos : 0 < traceNegativity (bmvState φ) ↔ Real.sin (φ / 2) ≠ 0 := by
    rw [hneg]
    constructor
    · intro h h0
      rw [h0, abs_zero, zero_div] at h
      exact lt_irrefl 0 h
    · intro hne
      exact div_pos (abs_pos.mpr hne) two_pos
  have hle : traceNegativity (bmvState φ) ≤ 1 / 2 := by
    rw [hneg]
    linarith [Real.abs_sin_le_one (φ / 2)]
  have hpi : traceNegativity (bmvState Real.pi) = 1 / 2 := by
    have h := dephasedBMV_traceNegativity Real.pi 1 zero_le_one le_rfl
    rw [dephasedBMVState_one] at h
    rw [h, Real.sin_pi_div_two]
    norm_num
  exact ⟨hperm1, hneg, hpos, hle, hpi⟩

def bmvA1 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVec (Real.cos (φ / 2)) (Real.sin (φ / 2)) 0

def bmvA2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliVec (-Real.sin (φ / 2)) (Real.cos (φ / 2)) 0

def bmvB1 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Real.sqrt (1 + Real.sin (φ / 2) ^ 2)
  pauliVec (Real.cos (φ / 2) / r) (Real.sin (φ / 2) / r) (-Real.sin (φ / 2) / r)

def bmvB2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let r := Real.sqrt (1 + Real.sin (φ / 2) ^ 2)
  pauliVec (Real.cos (φ / 2) / r) (Real.sin (φ / 2) / r) (Real.sin (φ / 2) / r)

theorem bmvObservables_dichotomic (φ : ℝ) :
    IsDichotomicHermitian (bmvA1 φ) ∧
    IsDichotomicHermitian (bmvA2 φ) ∧
    IsDichotomicHermitian (bmvB1 φ) ∧
    IsDichotomicHermitian (bmvB2 φ) := by
  have hcs := Real.sin_sq_add_cos_sq (φ / 2)
  have hr2 : Real.sqrt (1 + Real.sin (φ / 2) ^ 2) ^ 2 = 1 + Real.sin (φ / 2) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr0 : Real.sqrt (1 + Real.sin (φ / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ⟨pauliVec_isDichotomic (by linarith), pauliVec_isDichotomic (by nlinarith),
    pauliVec_isDichotomic ?_, pauliVec_isDichotomic ?_⟩
  · simp only [div_pow, neg_sq, hr2]
    have hd : 1 + Real.sin (φ / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hd]
    linarith
  · simp only [div_pow, hr2]
    have hd : 1 + Real.sin (φ / 2) ^ 2 ≠ 0 := by positivity
    field_simp [hd]
    linarith

theorem bmv_bell_chsh_violation (φ : ℝ) :
    chshExpectation (bmvState φ) (bmvA1 φ) (bmvA2 φ) (bmvB1 φ) (bmvB2 φ) = bmvCHSHValue φ ∧
    (Real.sin (φ / 2) ≠ 0 →
      2 < chshExpectation (bmvState φ) (bmvA1 φ) (bmvA2 φ) (bmvB1 φ) (bmvB2 φ)) ∧
    chshExpectation (bmvState Real.pi) (bmvA1 Real.pi) (bmvA2 Real.pi)
      (bmvB1 Real.pi) (bmvB2 Real.pi) = 2 * Real.sqrt 2 := by
  have hchsh : ∀ ψ : ℝ,
      chshExpectation (bmvState ψ) (bmvA1 ψ) (bmvA2 ψ) (bmvB1 ψ) (bmvB2 ψ) =
        bmvCHSHValue ψ := by
    intro ψ
    set r : ℝ := Real.sqrt (1 + Real.sin (ψ / 2) ^ 2) with hr
    have hrpos : 0 < r := Real.sqrt_pos.mpr (by positivity)
    have hr2 : r ^ 2 = 1 + Real.sin (ψ / 2) ^ 2 := Real.sq_sqrt (by positivity)
    have hBsum : bmvB1 ψ + bmvB2 ψ = ((2 / r : ℝ) : ℂ) • bmvA1 ψ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bmvB1, bmvB2, bmvA1, pauliVec,
          sigmaX, sigmaY, sigmaZ, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Complex.ofReal_zero, Complex.ofReal_div, Complex.ofReal_neg,
          Complex.ofReal_ofNat, ← hr] <;>
        ring
    have hBdiff : bmvB1 ψ - bmvB2 ψ = ((-2 * Real.sin (ψ / 2) / r : ℝ) : ℂ) • sigmaZ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bmvB1, bmvB2,
          pauliVec, sigmaX, sigmaY, sigmaZ, Fin.zero_eta, Fin.mk_one, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div,
          Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat, ← hr] <;>
        ring
    have hhalf_star : star (1 / 2 : ℂ) = 1 / 2 := by simp
    have hterm1 : ((bmvA1 ψ ⊗ₖ bmvA1 ψ) * (bmvState ψ).m).trace.re = 1 := by
      have hcs : Real.cos (ψ / 2) ^ 2 + Real.sin (ψ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ψ / 2)
      have hcos2 : Real.cos ψ = Real.cos (ψ / 2) ^ 2 - Real.sin (ψ / 2) ^ 2 := by
        have h2 : ψ = 2 * (ψ / 2) := by ring
        conv_lhs => rw [h2, Real.cos_two_mul']
      have hsin2 : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
        have h2 : ψ = 2 * (ψ / 2) := by ring
        conv_lhs => rw [h2, Real.sin_two_mul]
      have hexp : Complex.exp ((ψ : ℂ) * Complex.I) =
          (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, bmvA1, pauliVec, sigmaX, sigmaY, sigmaZ,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bmvState, MState.pure_apply, bmvKet,
        phaseKet_apply, bmvPhase, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ite_true, Fin.reduceEq, ite_false, and_self, and_false, false_and,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, star_one, star_mul',
        hhalf_star, hexp, hcos2, hsin2]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.mul_re, Complex.neg_re, Complex.div_re, Complex.one_re, Complex.zero_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.mul_im, Complex.neg_im, Complex.div_im, Complex.one_im, Complex.zero_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
      nlinarith [sq_nonneg (Real.cos (ψ / 2)), sq_nonneg (Real.sin (ψ / 2))]
    have hterm2 : ((bmvA2 ψ ⊗ₖ sigmaZ) * (bmvState ψ).m).trace.re = -Real.sin (ψ / 2) := by
      have hcs : Real.cos (ψ / 2) ^ 2 + Real.sin (ψ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (ψ / 2)
      have hcos2 : Real.cos ψ = Real.cos (ψ / 2) ^ 2 - Real.sin (ψ / 2) ^ 2 := by
        have h2 : ψ = 2 * (ψ / 2) := by ring
        conv_lhs => rw [h2, Real.cos_two_mul']
      have hsin2 : Real.sin ψ = 2 * Real.sin (ψ / 2) * Real.cos (ψ / 2) := by
        have h2 : ψ = 2 * (ψ / 2) := by ring
        conv_lhs => rw [h2, Real.sin_two_mul]
      have hexp : Complex.exp ((ψ : ℂ) * Complex.I) =
          (Real.cos ψ : ℂ) + (Real.sin ψ : ℂ) * Complex.I := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, bmvA2, pauliVec, sigmaX, sigmaY, sigmaZ,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, bmvState, MState.pure_apply, bmvKet,
        phaseKet_apply, bmvPhase, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, ite_true, Fin.reduceEq, ite_false, and_self, and_false, false_and,
        Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, star_one, star_mul',
        hhalf_star, hexp, hcos2, hsin2]
      simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.mul_re, Complex.neg_re, Complex.div_re, Complex.one_re, Complex.zero_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.mul_im, Complex.neg_im, Complex.div_im, Complex.one_im, Complex.zero_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.normSq_ofNat]
      linear_combination (-(1 / 2) * Real.sin (ψ / 2)) * hcs
    unfold chshExpectation chshOperator bmvCHSHValue
    rw [hBsum, hBdiff, Matrix.kronecker_smul, Matrix.kronecker_smul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, zero_mul, sub_zero, sub_zero, hterm1, hterm2]
    field_simp [hrpos.ne']
    nlinarith
  refine ⟨hchsh φ, fun hs => ?_, ?_⟩
  · rw [hchsh φ]
    unfold bmvCHSHValue
    have h1 : (1 : ℝ) < Real.sqrt (1 + Real.sin (φ / 2) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + Real.sin (φ / 2) ^ 2) :=
            Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_ne_zero hs])
    linarith
  · rw [hchsh Real.pi]
    unfold bmvCHSHValue
    rw [Real.sin_pi_div_two]
    norm_num

theorem twoPaths_localUnitary_equiv_bmv (S : TwoPaths) (t : ℝ) :
    ∃ (UA UB : 𝐔[Fin 2]),
      (MState.pure (S.state t)).U_conj ⟨UA.val ⊗ₖ UB.val, by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
        have hA : UA.val * UA.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UA.property
        have hB : UB.val * UB.valᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp UB.property
        rw [hA, hB, Matrix.one_kronecker_one]⟩ = bmvState (-(S.rate * t)) := by
  let θ := S.phase t
  let dA : Fin 2 → ℂ := fun i => Complex.exp (((θ 0 0 - θ i 0 : ℝ) : ℂ) * Complex.I)
  let dB : Fin 2 → ℂ := fun j => Complex.exp (((-θ 0 j : ℝ) : ℂ) * Complex.I)
  have hdA : Matrix.diagonal dA ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext i
    simp only [dA, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  have hdB : Matrix.diagonal dB ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    ext j
    simp only [dB, Pi.star_apply, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  refine ⟨⟨Matrix.diagonal dA, hdA⟩, ⟨Matrix.diagonal dB, hdB⟩, ?_⟩
  apply MState.ext_m
  have hU : Matrix.diagonal dA ⊗ₖ Matrix.diagonal dB =
      Matrix.diagonal fun p : Fin 2 × Fin 2 => dA p.1 * dB p.2 := by
    ext ⟨i, j⟩ ⟨k, l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Matrix.kroneckerMap_apply]
  have hket : ∀ p : Fin 2 × Fin 2, dA p.1 * dB p.2 * S.state t p =
      bmvKet (-(S.rate * t)) p := by
    rintro ⟨i, j⟩
    change dA i * dB j * ((1 / 2 : ℂ) * Complex.exp ((θ i j : ℂ) * Complex.I)) =
      (1 / 2 : ℂ) * Complex.exp ((bmvPhase (-(S.rate * t)) i j : ℂ) * Complex.I)
    have hmul : dA i * dB j * Complex.exp ((θ i j : ℂ) * Complex.I) =
        Complex.exp (((θ 0 0 - θ i 0 - θ 0 j + θ i j : ℝ) : ℂ) * Complex.I) := by
      dsimp [dA, dB]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hent : θ 0 0 - θ 1 0 - θ 0 1 + θ 1 1 = -(S.rate * t) := by
      have h := S.entanglingPhase_phase t
      unfold entanglingPhase at h
      dsimp [θ]
      linarith
    have hphase : θ 0 0 - θ i 0 - θ 0 j + θ i j = bmvPhase (-(S.rate * t)) i j := by
      fin_cases i <;> fin_cases j <;> simp only [bmvPhase, Fin.zero_eta, Fin.mk_one, Fin.isValue,
        Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
      · ring
      · ring
      · ring
      · exact hent
    calc dA i * dB j * ((1 / 2 : ℂ) * Complex.exp ((θ i j : ℂ) * Complex.I))
        = (1 / 2 : ℂ) * (dA i * dB j * Complex.exp ((θ i j : ℂ) * Complex.I)) := by ring
      _ = (1 / 2 : ℂ) * Complex.exp ((bmvPhase (-(S.rate * t)) i j : ℂ) * Complex.I) := by
          rw [hmul, hphase]
  ext p q
  change ((Matrix.diagonal dA ⊗ₖ Matrix.diagonal dB) * (MState.pure (S.state t)).m *
      (Matrix.diagonal dA ⊗ₖ Matrix.diagonal dB)ᴴ) p q = (bmvState (-(S.rate * t))).m p q
  rw [hU, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
    MState.pure_apply, bmvState, MState.pure_apply, Pi.star_apply]
  have hp := hket p
  have hq := congrArg star (hket q)
  rw [star_mul'] at hq
  calc dA p.1 * dB p.2 * (S.state t p * star (S.state t q)) * star (dA q.1 * dB q.2)
      = (dA p.1 * dB p.2 * S.state t p) * (star (dA q.1 * dB q.2) * star (S.state t q)) := by ring
    _ = bmvKet (-(S.rate * t)) p * star (bmvKet (-(S.rate * t)) q) := by rw [hp, hq]

theorem twoPaths_traceNegativity_and_chsh (S : TwoPaths) (t : ℝ) :
    traceNegativity (MState.pure (S.state t)) = |Real.sin (S.rate * t / 2)| / 2 ∧
    ∃ (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ),
      IsDichotomicHermitian A₁ ∧ IsDichotomicHermitian A₂ ∧
      IsDichotomicHermitian B₁ ∧ IsDichotomicHermitian B₂ ∧
      chshExpectation (MState.pure (S.state t)) A₁ A₂ B₁ B₂ = bmvCHSHValue (S.rate * t) := by
  obtain ⟨UA, UB, heq⟩ := twoPaths_localUnitary_equiv_bmv S t
  have hneg : traceNegativity (MState.pure (S.state t)) = |Real.sin (S.rate * t / 2)| / 2 := by
    have hinv := traceNegativity_localUnitary_invariant (MState.pure (S.state t)) UA UB
    rw [heq] at hinv
    rw [← hinv, (bmv_pure_eigenvalues_and_negativity (-(S.rate * t))).2.1, neg_div, Real.sin_neg,
      abs_neg]
  let φ := -(S.rate * t)
  have hobs := bmvObservables_dichotomic φ
  have hconj_dich : ∀ {U M : Matrix (Fin 2) (Fin 2) ℂ},
      U ∈ Matrix.unitaryGroup (Fin 2) ℂ → IsDichotomicHermitian M →
      IsDichotomicHermitian (Uᴴ * M * U) := by
    intro U M hU hM
    have hU1 : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
    have hU2 : Uᴴ * U = 1 := mul_eq_one_comm.mp hU1
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hM.1.eq, Matrix.mul_assoc]
    · calc (Uᴴ * M * U) * (Uᴴ * M * U)
          = Uᴴ * M * (U * Uᴴ) * M * U := by simp only [Matrix.mul_assoc]
        _ = Uᴴ * (M * M) * U := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hM.2, Matrix.mul_one, hU2]
  refine ⟨hneg, UA.valᴴ * bmvA1 φ * UA.val, UA.valᴴ * bmvA2 φ * UA.val,
    UB.valᴴ * bmvB1 φ * UB.val, UB.valᴴ * bmvB2 φ * UB.val,
    hconj_dich UA.property hobs.1, hconj_dich UA.property hobs.2.1,
    hconj_dich UB.property hobs.2.2.1, hconj_dich UB.property hobs.2.2.2, ?_⟩
  have hchsh_eq : chshExpectation (MState.pure (S.state t))
      (UA.valᴴ * bmvA1 φ * UA.val) (UA.valᴴ * bmvA2 φ * UA.val)
      (UB.valᴴ * bmvB1 φ * UB.val) (UB.valᴴ * bmvB2 φ * UB.val) =
      chshExpectation (bmvState φ) (bmvA1 φ) (bmvA2 φ) (bmvB1 φ) (bmvB2 φ) := by
    unfold chshExpectation chshOperator
    have hU_m : (bmvState φ).m =
        (UA.val ⊗ₖ UB.val) * (MState.pure (S.state t)).m * (UA.val ⊗ₖ UB.val)ᴴ := by
      rw [← heq]
      rfl
    have h1 : (UA.valᴴ * bmvA1 φ * UA.val) ⊗ₖ
          (UB.valᴴ * bmvB1 φ * UB.val + UB.valᴴ * bmvB2 φ * UB.val) +
        (UA.valᴴ * bmvA2 φ * UA.val) ⊗ₖ
          (UB.valᴴ * bmvB1 φ * UB.val - UB.valᴴ * bmvB2 φ * UB.val) =
        (UA.val ⊗ₖ UB.val)ᴴ *
          (bmvA1 φ ⊗ₖ (bmvB1 φ + bmvB2 φ) + bmvA2 φ ⊗ₖ (bmvB1 φ - bmvB2 φ)) *
          (UA.val ⊗ₖ UB.val) := by
      rw [Matrix.conjTranspose_kronecker, Matrix.mul_add, Matrix.add_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
    rw [h1, hU_m]
    apply congrArg Complex.re
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hchsh_eq, (bmv_bell_chsh_violation φ).1]
  unfold bmvCHSHValue
  dsimp [φ]
  rw [neg_div, Real.sin_neg, neg_sq]

end PureBMVNegativityCHSHAndTwoPaths

section AssumptionBoundaryAndWitnesses

def plusKet : Ket (Fin 2) where
  vec _ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  normalized' := by
    simp only [Fin.sum_univ_two, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

def plusProdState : MState (Fin 2 × Fin 2) :=
  (MState.pure plusKet).prod (MState.pure plusKet)

def bilinearCouplingGen : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (1 / 4 : ℂ) • (((1 : Matrix (Fin 2) (Fin 2) ℂ) - sigmaZ) ⊗ₖ
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) - sigmaZ))

theorem bilinearCouplingGen_eq_diagonal :
    bilinearCouplingGen = Matrix.diagonal fun p : Fin 2 × Fin 2 =>
      if p = (1, 1) then (1 : ℂ) else 0 := by
  ext ⟨i, j⟩ ⟨k, l⟩
  (fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [bilinearCouplingGen, sigmaZ, Matrix.kroneckerMap_apply]); norm_num

theorem bilinearCouplingGen_isHermitian : bilinearCouplingGen.IsHermitian := by
  rw [bilinearCouplingGen_eq_diagonal]
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp

def directBilinearUnitaryMat (φ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.diagonal fun p : Fin 2 × Fin 2 =>
    if p = (1, 1) then Complex.exp ((φ : ℂ) * Complex.I) else 1

theorem directBilinearUnitaryMat_mem_unitary (φ : ℝ) :
    directBilinearUnitaryMat φ ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, directBilinearUnitaryMat,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  ext p
  by_cases hp : p = (1, 1)
  · simp [hp, Pi.star_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
  · simp [hp]

def directBilinearUnitary (φ : ℝ) : 𝐔[Fin 2 × Fin 2] :=
  ⟨directBilinearUnitaryMat φ, directBilinearUnitaryMat_mem_unitary φ⟩

open scoped Matrix.Norms.L2Operator in
theorem directBilinearUnitary_eq_exp (φ : ℝ) :
    NormedSpace.exp ((-Complex.I * (φ : ℂ)) • bilinearCouplingGen) =
      directBilinearUnitaryMat (-φ) ∧
    NormedSpace.exp ((Complex.I * (φ : ℂ)) • bilinearCouplingGen) =
      directBilinearUnitaryMat φ := by
  have hgen : ∀ c : ℝ,
      NormedSpace.exp ((Complex.I * (c : ℂ)) • bilinearCouplingGen) =
        directBilinearUnitaryMat c := by
    intro c
    rw [bilinearCouplingGen_eq_diagonal, ← Matrix.diagonal_smul, Matrix.exp_diagonal,
      directBilinearUnitaryMat]
    congr 1
    ext p
    rw [Pi.exp_def]
    by_cases hp : p = (1, 1)
    · simp only [hp, ite_true, Pi.smul_apply, smul_eq_mul, mul_one, Complex.exp_eq_exp_ℂ, mul_comm]
    · simp [hp]
  refine ⟨?_, hgen φ⟩
  have heq : (-Complex.I * (φ : ℂ)) • bilinearCouplingGen =
      (Complex.I * ((-φ : ℝ) : ℂ)) • bilinearCouplingGen := by
    congr 1
    push_cast
    ring
  rw [heq]
  exact hgen (-φ)

theorem directBilinearUnitary_maps_plusProd (φ : ℝ) :
    plusProdState.U_conj (directBilinearUnitary (-φ)) = bmvState (-φ) ∧
    plusProdState.U_conj (directBilinearUnitary φ) = bmvState φ := by
  have hgen : ∀ c : ℝ, plusProdState.U_conj (directBilinearUnitary c) = bmvState c := by
    intro c
    apply MState.ext_m
    ext ⟨i, j⟩ ⟨k, l⟩
    change (directBilinearUnitaryMat c * ((MState.pure plusKet).m ⊗ₖ (MState.pure plusKet).m) *
      (directBilinearUnitaryMat c)ᴴ) (i, j) (k, l) = (bmvState c).m (i, j) (k, l)
    rw [directBilinearUnitaryMat, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal,
      Matrix.diagonal_mul, Matrix.kroneckerMap_apply, MState.pure_apply, MState.pure_apply,
      bmvState, MState.pure_apply, bmvKet, phaseKet_apply, phaseKet_apply, Pi.star_apply]
    have hsq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := by
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    have hplus : plusKet i * star (plusKet k) * (plusKet j * star (plusKet l)) = 1 / 4 := by
      change (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
        (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 4
      rw [hsq]
      norm_num
    have hhalf_star : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hplus]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp only [bmvPhase, Fin.zero_eta, Fin.mk_one, Prod.mk.injEq, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, ite_true, ite_false, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, mul_one, one_mul, star_one, star_mul', hhalf_star] <;>
      ring
  exact ⟨hgen (-φ), hgen φ⟩

theorem bmv_assumption_boundary_locc_vs_direct {φ : ℝ} (hφ : Real.sin (φ / 2) ≠ 0) :
    plusProdState.IsSeparable ∧
    (∀ {ι : Type} [Fintype ι] (p : ProbDistribution ι)
      (A : ι → CPTPMap (Fin 2) (Fin 2)) (B : ι → CPTPMap (Fin 2) (Fin 2)),
      (separableChannel p A B plusProdState).IsSeparable ∧
      IsPPT (separableChannel p A B plusProdState) ∧
      traceNegativity (separableChannel p A B plusProdState) = 0 ∧
      (∀ A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ,
        IsDichotomicHermitian A₁ → IsDichotomicHermitian A₂ →
        IsDichotomicHermitian B₁ → IsDichotomicHermitian B₂ →
        |chshExpectation (separableChannel p A B plusProdState) A₁ A₂ B₁ B₂| ≤ 2)) ∧
    (∀ ρ : MState (Fin 2 × Fin 2),
      ρ ∈ closure {σ : MState (Fin 2 × Fin 2) | LocallyClassicallyMediated σ} →
      ρ.IsSeparable ∧ IsPPT ρ ∧ traceNegativity ρ = 0) ∧
    (let ρ_dir := plusProdState.U_conj (directBilinearUnitary (-φ));
      ρ_dir = bmvState (-φ) ∧
      ¬ ρ_dir.IsSeparable ∧
      ¬ IsPPT ρ_dir ∧
      traceNegativity ρ_dir = |Real.sin (φ / 2)| / 2 ∧
      0 < traceNegativity ρ_dir ∧
      chshExpectation ρ_dir (bmvA1 (-φ)) (bmvA2 (-φ)) (bmvB1 (-φ)) (bmvB2 (-φ)) =
        bmvCHSHValue φ ∧
      2 < chshExpectation ρ_dir (bmvA1 (-φ)) (bmvA2 (-φ)) (bmvB1 (-φ)) (bmvB2 (-φ)) ∧
      ρ_dir ∉ closure {σ : MState (Fin 2 × Fin 2) | LocallyClassicallyMediated σ}) := by
  have hsep0 : plusProdState.IsSeparable := MState.IsSeparable_prod _ _
  have hlocc : ∀ {ι : Type} [Fintype ι] (p : ProbDistribution ι)
      (A : ι → CPTPMap (Fin 2) (Fin 2)) (B : ι → CPTPMap (Fin 2) (Fin 2)),
      (separableChannel p A B plusProdState).IsSeparable ∧
      IsPPT (separableChannel p A B plusProdState) ∧
      traceNegativity (separableChannel p A B plusProdState) = 0 ∧
      (∀ A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ,
        IsDichotomicHermitian A₁ → IsDichotomicHermitian A₂ →
        IsDichotomicHermitian B₁ → IsDichotomicHermitian B₂ →
        |chshExpectation (separableChannel p A B plusProdState) A₁ A₂ B₁ B₂| ≤ 2) := by
    intro ι _ p A B
    obtain ⟨hs, hp, hn⟩ := separableChannel_preserves_separable_ppt_negativity p A B hsep0
    exact ⟨hs, hp, hn, fun A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ =>
      chsh_le_two_of_isSeparable hs hA₁ hA₂ hB₁ hB₂⟩
  have hdir_eq : plusProdState.U_conj (directBilinearUnitary (-φ)) = bmvState (-φ) :=
    (directBilinearUnitary_maps_plusProd φ).1
  have hsin_neg : Real.sin (-φ / 2) ≠ 0 := by
    rw [neg_div, Real.sin_neg]
    exact neg_ne_zero.mpr hφ
  have hneg_val : traceNegativity (bmvState (-φ)) = |Real.sin (φ / 2)| / 2 := by
    rw [(bmv_pure_eigenvalues_and_negativity (-φ)).2.1, neg_div, Real.sin_neg, abs_neg]
  have hneg_pos : 0 < traceNegativity (bmvState (-φ)) :=
    (bmv_pure_eigenvalues_and_negativity (-φ)).2.2.1.mpr hsin_neg
  have hnot_ppt : ¬ IsPPT (bmvState (-φ)) :=
    (traceNegativity_pos_iff_not_isPPT (bmvState (-φ))).mp hneg_pos
  have hnot_sep : ¬ (bmvState (-φ)).IsSeparable := fun hs => hnot_ppt (isPPT_of_isSeparable hs)
  have hchsh_val : chshExpectation (bmvState (-φ)) (bmvA1 (-φ)) (bmvA2 (-φ))
      (bmvB1 (-φ)) (bmvB2 (-φ)) = bmvCHSHValue φ := by
    rw [(bmv_bell_chsh_violation (-φ)).1]
    unfold bmvCHSHValue
    rw [neg_div, Real.sin_neg, neg_sq]
  have hchsh_gt : 2 < chshExpectation (bmvState (-φ)) (bmvA1 (-φ)) (bmvA2 (-φ))
      (bmvB1 (-φ)) (bmvB2 (-φ)) :=
    (bmv_bell_chsh_violation (-φ)).2.1 hsin_neg
  have hnot_cm : bmvState (-φ) ∉
      closure {σ : MState (Fin 2 × Fin 2) | LocallyClassicallyMediated σ} := fun hcm =>
    hnot_sep (isSeparable_of_mem_closure_locallyClassicallyMediated hcm)
  refine ⟨hsep0, hlocc, fun ρ hρ => classical_mediator_isPPT_and_zero_negativity hρ, ?_⟩
  dsimp only
  rw [hdir_eq]
  exact ⟨rfl, hnot_sep, hnot_ppt, hneg_val, hneg_pos, hchsh_val, hchsh_gt, hnot_cm⟩

theorem bmv_concrete_witness :
    traceNegativity (bmvState Real.pi) = 1 / 2 ∧
    chshExpectation (bmvState Real.pi) (bmvA1 Real.pi) (bmvA2 Real.pi)
      (bmvB1 Real.pi) (bmvB2 Real.pi) = 2 * Real.sqrt 2 ∧
    2 < 2 * Real.sqrt 2 ∧
    bmvCritVisibility Real.pi = Real.sqrt 2 - 1 ∧
    (¬ (dephasedBMVState Real.pi (1 / 2) (by norm_num) (by norm_num)).IsSeparable ∧
      0 < traceNegativity (dephasedBMVState Real.pi (1 / 2) (by norm_num) (by norm_num))) ∧
    ((dephasedBMVState Real.pi (2 / 5) (by norm_num) (by norm_num)).IsSeparable ∧
      IsPPT (dephasedBMVState Real.pi (2 / 5) (by norm_num) (by norm_num)) ∧
      traceNegativity (dephasedBMVState Real.pi (2 / 5) (by norm_num) (by norm_num)) = 0) ∧
    (0 < traceNegativity (MState.pure (proposedPaths.state 2.5)) ∧
      ∃ A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℂ,
        IsDichotomicHermitian A₁ ∧ IsDichotomicHermitian A₂ ∧
        IsDichotomicHermitian B₁ ∧ IsDichotomicHermitian B₂ ∧
        2 < chshExpectation (MState.pure (proposedPaths.state 2.5)) A₁ A₂ B₁ B₂) := by
  have hpi_neg := (bmv_pure_eigenvalues_and_negativity Real.pi).2.2.2.2
  have hpi_chsh := (bmv_bell_chsh_violation Real.pi).2.2
  have hsq2_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hcrit_pi : bmvCritVisibility Real.pi = Real.sqrt 2 - 1 := by
    unfold bmvCritVisibility
    rw [Real.sin_pi_div_two]
    norm_num
  have hhalf_gt : bmvCritVisibility Real.pi < 1 / 2 := by
    rw [hcrit_pi]
    have hlt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h25_le : (2 / 5 : ℝ) ≤ bmvCritVisibility Real.pi := by
    rw [hcrit_pi]
    have hgt : (7 / 5 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hthr_half := dephasedBMV_entanglement_threshold_iff Real.pi (1 / 2)
    (by norm_num) (by norm_num)
  have hthr_25 := dephasedBMV_entanglement_threshold_iff Real.pi (2 / 5)
    (by norm_num) (by norm_num)
  obtain ⟨hprop_neg, A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, hprop_chsh⟩ :=
    twoPaths_traceNegativity_and_chsh proposedPaths 2.5
  have hprop_sin : 0 < Real.sin (proposedPaths.rate * 2.5 / 2) := by
    obtain ⟨hlo, hhi⟩ := proposedPaths_phase
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.two_le_pi])
  have hprop_neg_pos : 0 < traceNegativity (MState.pure (proposedPaths.state 2.5)) := by
    rw [hprop_neg, abs_of_pos hprop_sin]
    positivity
  have hprop_chsh_gt : 2 < chshExpectation (MState.pure (proposedPaths.state 2.5)) A₁ A₂ B₁ B₂ := by
    rw [hprop_chsh]
    unfold bmvCHSHValue
    have h1 : (1 : ℝ) < Real.sqrt (1 + Real.sin (proposedPaths.rate * 2.5 / 2) ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (1 + Real.sin (proposedPaths.rate * 2.5 / 2) ^ 2) :=
            Real.sqrt_lt_sqrt zero_le_one (by linarith [sq_pos_of_pos hprop_sin])
    linarith
  exact ⟨hpi_neg, hpi_chsh, by linarith, hcrit_pi,
    ⟨hthr_half.2.2.2.1.mpr hhalf_gt, hthr_half.2.2.2.2.mpr hhalf_gt⟩,
    ⟨hthr_25.1.mpr h25_le, hthr_25.2.1.mpr h25_le, hthr_25.2.2.1.mpr h25_le⟩,
    ⟨hprop_neg_pos, A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, hprop_chsh_gt⟩⟩

end AssumptionBoundaryAndWitnesses

assert_pure_kernel partialTransposeB_isHermitian
assert_pure_kernel partialTransposeB_kronecker
assert_pure_kernel partialTransposeB_add
assert_pure_kernel partialTransposeB_smul
assert_pure_kernel partialTransposeB_zero
assert_pure_kernel partialTransposeB_trace
assert_pure_kernel posSemidef_transpose
assert_pure_kernel isPPT_of_mem_productCone
assert_pure_kernel isPPT_of_isSeparable
assert_pure_kernel traceNegativity_nonneg
assert_pure_kernel traceNegativity_eq_traceNorm_sub_one_div_two
assert_pure_kernel isPPT_iff_eigenvalues_nonneg
assert_pure_kernel traceNegativity_eq_zero_iff_isPPT
assert_pure_kernel traceNegativity_pos_iff_not_isPPT
assert_pure_kernel traceNegativity_eq_zero_of_isSeparable
assert_pure_kernel local_kron_conj_mem_productCone
assert_pure_kernel local_cptp_prod_mem_productCone
assert_pure_kernel separableChannel_preserves_separable_ppt_negativity
assert_pure_kernel classical_mediator_isPPT_and_zero_negativity
assert_pure_kernel chsh_le_two_of_isSeparable
assert_pure_kernel chsh_le_two_of_classical_mediator
assert_pure_kernel partialTransposeB_localUnitary_conj
assert_pure_kernel traceNegativity_localUnitary_invariant
assert_pure_kernel pauliVec_isDichotomic
assert_pure_kernel dephasedBMVState_entry
assert_pure_kernel dephasedBMVState_one
assert_pure_kernel dephasedBMV_partialTranspose_eigenvalues_perm
assert_pure_kernel dephasedBMV_min_eigenvalue
assert_pure_kernel dephasedBMV_traceNegativity
assert_pure_kernel bmvCritVisibility_bounds
assert_pure_kernel visibility_le_crit_iff
assert_pure_kernel dephasedBMV_isSeparable_of_le_crit
assert_pure_kernel dephasedBMV_entanglement_threshold_iff
assert_pure_kernel bmvCHSHValue_eq
assert_pure_kernel bmv_pure_eigenvalues_and_negativity
assert_pure_kernel bmvObservables_dichotomic
assert_pure_kernel bmv_bell_chsh_violation
assert_pure_kernel twoPaths_localUnitary_equiv_bmv
assert_pure_kernel twoPaths_traceNegativity_and_chsh
assert_pure_kernel bilinearCouplingGen_eq_diagonal
assert_pure_kernel bilinearCouplingGen_isHermitian
assert_pure_kernel directBilinearUnitaryMat_mem_unitary
assert_pure_kernel directBilinearUnitary_eq_exp
assert_pure_kernel directBilinearUnitary_maps_plusProd
assert_pure_kernel bmv_assumption_boundary_locc_vs_direct
assert_pure_kernel bmv_concrete_witness

end PhysProof.Gravity.GravitationalEntanglementLimits
