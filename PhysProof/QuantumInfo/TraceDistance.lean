import PhysProof.QuantumInfo.MState

/-! Trace Norm and Trace Distance — Schatten-1 trace norm and quantum state trace distance. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix MatrixOrder RealInnerProductSpace

namespace Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

def traceNorm (A : Matrix d d ℂ) : ℝ :=
  (CFC.sqrt (Aᴴ * A)).trace.re

theorem traceNorm_Hermitian_eq_sum_abs_eigenvalues {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    A.traceNorm = ∑ i : d, |hA.eigenvalues i| := by
  unfold traceNorm
  let U := hA.eigenvectorUnitary.val
  let ev := hA.eigenvalues
  have hU_mul : U * Uᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have hU_mul' : Uᴴ * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal (fun i => (ev i : ℂ)) * Uᴴ := by
    simpa [U, ev, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Function.comp_def] using hA.spectral_theorem
  let S : Matrix d d ℂ := U * Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)) * Uᴴ
  have hS_psd : S.PosSemidef := by
    have hd : (Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_diagonal_iff]
      intro i
      exact Complex.zero_le_real.mpr (abs_nonneg _)
    exact hd.mul_mul_conjTranspose_same U
  have hS_sq : S * S = Aᴴ * A := by
    rw [hA.eq]
    have h1 : S * S = U * (Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)) *
        ((Uᴴ * U) * Matrix.diagonal (fun i => ((|ev i| : ℝ) : ℂ)))) * Uᴴ := by
      simp only [S, Matrix.mul_assoc]
    have h2 : A * A = U * (Matrix.diagonal (fun i => (ev i : ℂ)) *
        ((Uᴴ * U) * Matrix.diagonal (fun i => (ev i : ℂ)))) * Uᴴ := by
      conv_lhs => rw [hspec]
      simp only [Matrix.mul_assoc]
    rw [h1, h2, hU_mul', Matrix.one_mul, Matrix.one_mul, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 2
    congr 1
    funext i
    have hsq : |ev i| * |ev i| = ev i * ev i := by
      rw [← sq, ← sq, sq_abs]
    exact_mod_cast hsq
  have hsqrt : CFC.sqrt (Aᴴ * A) = S := by
    apply CFC.sqrt_unique
    · exact hS_sq
    · exact hS_psd.nonneg
  rw [hsqrt]
  simp only [S]
  rw [Matrix.trace_mul_cycle, hU_mul', Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]
  rfl

theorem traceNorm_nonneg (A : Matrix d d ℂ) : 0 ≤ A.traceNorm := by
  unfold traceNorm
  have hpsd : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
  exact HermitianMat.trace_nonneg (A := ⟨_, hpsd.isHermitian⟩) (HermitianMat.zero_le_iff.mpr hpsd)

@[simp]
theorem traceNorm_zero : (0 : Matrix d d ℂ).traceNorm = 0 := by
  rw [traceNorm_Hermitian_eq_sum_abs_eigenvalues Matrix.isHermitian_zero]
  apply Finset.sum_eq_zero
  intro i _
  have h0 : (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues i = 0 := by
    have h := (Matrix.isHermitian_zero (n := d) (α := ℂ)).mulVec_eigenvectorBasis i
    simp only [Matrix.zero_mulVec] at h
    have hne := (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvectorBasis.orthonormal.ne_zero i
    by_contra hne0
    have h0' : ((Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvectorBasis i).ofLp = 0 :=
      (smul_eq_zero.mp h.symm).resolve_left hne0
    exact hne (WithLp.ofLp_injective 2 h0')
  simp [h0]

theorem traceNorm_zero_iff (A : Matrix d d ℂ) : A.traceNorm = 0 ↔ A = 0 := by
  constructor
  · intro hz
    have hpsd : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (Aᴴ * A))
    let S : HermitianMat d ℂ := ⟨CFC.sqrt (Aᴴ * A), hpsd.isHermitian⟩
    have hsum : ∑ i : d, S.H.eigenvalues i = 0 := by
      rw [HermitianMat.sum_eigenvalues_eq_trace]
      exact hz
    have hev0 : ∀ i : d, S.H.eigenvalues i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpsd.eigenvalues_nonneg j).mp hsum i
        (Finset.mem_univ i)
    have hS0 : CFC.sqrt (Aᴴ * A) = 0 := by
      have hspec := S.H.spectral_theorem
      have hd : Matrix.diagonal (RCLike.ofReal ∘ S.H.eigenvalues : d → ℂ) = 0 := by
        ext i j; simp [Matrix.diagonal_apply, hev0]
      change S.mat = 0
      rw [hspec, hd, map_zero]
    have hAA0 : Aᴴ * A = 0 := by
      have hsq := CFC.sqrt_mul_sqrt_self (Aᴴ * A) (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
      rw [hS0, Matrix.zero_mul] at hsq
      exact hsq.symm
    ext i j
    have htr : (Aᴴ * A).trace.re = 0 := by rw [hAA0]; simp
    have hsumA : ∑ k : d, ∑ l : d, ‖A k l‖ ^ 2 = 0 := by
      have hm : (Aᴴ * A).trace = ∑ l : d, ∑ k : d, ((‖A k l‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hre := congrArg Complex.re hm
      simp only [Complex.re_sum, Complex.ofReal_re] at hre
      rw [Finset.sum_comm]
      linarith
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hsumA i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hj)
  · rintro rfl
    exact traceNorm_zero

end Matrix

def TrDistance {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : MState d) : ℝ :=
  (1 / 2 : ℝ) * (ρ.m - σ.m).traceNorm

section TraceDistanceProps

variable {d : Type*} [Fintype d] [DecidableEq d]

theorem traceDistance_nonneg (ρ σ : MState d) : 0 ≤ TrDistance ρ σ :=
  mul_nonneg (by norm_num) (Matrix.traceNorm_nonneg _)

theorem traceDistance_self (ρ : MState d) : TrDistance ρ ρ = 0 := by
  simp [TrDistance]

theorem traceDistance_symm (ρ σ : MState d) : TrDistance ρ σ = TrDistance σ ρ := by
  unfold TrDistance
  congr 1
  unfold Matrix.traceNorm
  have h : (ρ.m - σ.m)ᴴ * (ρ.m - σ.m) = (σ.m - ρ.m)ᴴ * (σ.m - ρ.m) := by
    have hneg : ρ.m - σ.m = -(σ.m - ρ.m) := by abel
    rw [hneg, Matrix.conjTranspose_neg, neg_mul_neg]
  rw [h]

theorem traceDistance_eq_zero_iff (ρ σ : MState d) : TrDistance ρ σ = 0 ↔ ρ = σ := by
  unfold TrDistance
  constructor
  · intro h
    have h0 : (ρ.m - σ.m).traceNorm = 0 := by linarith
    exact MState.ext_m (sub_eq_zero.mp ((Matrix.traceNorm_zero_iff _).mp h0))
  · rintro rfl
    simp

theorem traceDistance_pos_of_ne {ρ σ : MState d} (h : ρ ≠ σ) : 0 < TrDistance ρ σ := by
  refine lt_of_le_of_ne (traceDistance_nonneg ρ σ) ?_
  intro hz
  exact h ((traceDistance_eq_zero_iff ρ σ).mp hz.symm)

theorem trDistance_eq_posPart_trace {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) :
    TrDistance ρ σ = (ρ.M - σ.M)⁺.trace := by
  let A : HermitianMat d ℂ := ρ.M - σ.M
  have h2 : 2 * A⁺.trace = A.trace + A.mat.traceNorm := by
    rw [HermitianMat.posPart_eq_cfc_max, HermitianMat.trace_cfc_eq,
      ← HermitianMat.sum_eigenvalues_eq_trace A,
      Matrix.traceNorm_Hermitian_eq_sum_abs_eigenvalues A.H, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : 0 ≤ A.H.eigenvalues i
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right (le_of_not_ge h), abs_of_neg (lt_of_not_ge h)]; ring
  have htr : A.trace = 0 := by simp [A, ρ.tr, σ.tr]
  rw [htr, zero_add] at h2
  unfold TrDistance
  change (1 / 2 : ℝ) * A.mat.traceNorm = A⁺.trace
  linarith

theorem inner_projLE_eq_trDistance {d : Type*} [Fintype d] [DecidableEq d]
    (ρ σ : MState d) :
    ⟪HermitianMat.projLE 0 (ρ.M - σ.M), ρ.M - σ.M⟫ = TrDistance ρ σ := by
  let A : HermitianMat d ℂ := ρ.M - σ.M
  have hm : (HermitianMat.projLE 0 A).mat * A.mat = A⁺.mat := by
    rw [HermitianMat.projLE_zero_cfc]
    calc (A.cfc (fun x => if 0 ≤ x then 1 else 0)).mat * A.mat
      _ = (A.cfc (fun x => if 0 ≤ x then 1 else 0)).mat * (A.cfc id).mat := by
          rw [HermitianMat.cfc_id]
      _ = (A.cfc (fun x => (if 0 ≤ x then 1 else 0) * x)).mat :=
          (HermitianMat.mat_cfc_mul_apply A _ _).symm
      _ = A⁺.mat := by
          rw [HermitianMat.posPart_eq_cfc_max]
          congr 2
          funext x
          by_cases h : 0 ≤ x
          · simp [h]
          · simp [h, max_eq_right (le_of_not_ge h)]
  rw [HermitianMat.inner_eq_re_trace, hm, ← HermitianMat.trace_eq_re_trace,
    ← trDistance_eq_posPart_trace]

theorem traceDistance_le_one (ρ σ : MState d) : TrDistance ρ σ ≤ 1 := by
  rw [← inner_projLE_eq_trDistance, HermitianMat.inner_sub_left]
  have hnn : 0 ≤ ⟪HermitianMat.projLE 0 (ρ.M - σ.M), σ.M⟫ :=
    HermitianMat.inner_ge_zero (HermitianMat.projLE_nonneg 0 (ρ.M - σ.M)) σ.nonneg
  have hle1 : ⟪HermitianMat.projLE 0 (ρ.M - σ.M), ρ.M⟫ ≤ 1 := by
    calc ⟪HermitianMat.projLE 0 (ρ.M - σ.M), ρ.M⟫
      _ ≤ ⟪1, ρ.M⟫ :=
          HermitianMat.inner_mono' ρ.nonneg (HermitianMat.projLE_le_one 0 (ρ.M - σ.M))
      _ = ρ.M.trace := HermitianMat.one_inner ρ.M
      _ = 1 := ρ.tr
  linarith

end TraceDistanceProps
