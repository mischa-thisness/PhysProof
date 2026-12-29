import PhysProof.QuantumInfo.MState
import PhysProof.Util.AssertPureKernel
import Mathlib.Analysis.InnerProductSpace.TensorProduct

/-! Tensor-Product No-Cloning — Isometry, ancilla, Kronecker, and MState bounds with CNOT. -/

set_option linter.style.longLine false
set_option maxSynthPendingDepth 3

noncomputable section

namespace PhysProof.ItFromBit

open Finset Matrix
open scoped BigOperators ComplexOrder MatrixOrder Kronecker TensorProduct RealInnerProductSpace

section HilbertTensor

variable {H E : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem unit_collinear_of_norm_inner_eq_one {ψ φ : H}
    (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1) (h : ‖inner ℂ ψ φ‖ = 1) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  let c : ℂ := inner ℂ ψ φ
  refine ⟨c, h, ?_⟩
  have hnorm_sq : ‖φ - c • ψ‖ ^ 2 = 0 := by
    have hre : RCLike.re (inner ℂ φ (c • ψ)) = 1 := by
      rw [inner_smul_right]
      have hconj : inner ℂ φ ψ = starRingEnd ℂ c := (inner_conj_symm φ ψ).symm
      rw [hconj]
      have hmul : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, h]
      simp
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, hφ, hψ, h, hre]
    ring
  exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))

theorem tensor_no_cloning_overlap (U : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H))
    {blank ψ φ : H} (hblank : ‖blank‖ = 1)
    {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hclone₁ : U (ψ ⊗ₜ[ℂ] blank) = c₁ • (ψ ⊗ₜ[ℂ] ψ))
    (hclone₂ : U (φ ⊗ₜ[ℂ] blank) = c₂ • (φ ⊗ₜ[ℂ] φ)) :
    inner ℂ ψ φ = 0 ∨ ‖inner ℂ ψ φ‖ = 1 := by
  have hiso := U.inner_map_map (ψ ⊗ₜ[ℂ] blank) (φ ⊗ₜ[ℂ] blank)
  rw [hclone₁, hclone₂, inner_smul_left, inner_smul_right, TensorProduct.inner_tmul,
    TensorProduct.inner_tmul] at hiso
  have hb : inner ℂ blank blank = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hblank]
    simp
  rw [hb, mul_one] at hiso
  have hnorm := congrArg norm hiso
  simp only [norm_mul, RCLike.norm_conj, hc₁, hc₂, one_mul] at hnorm
  have hfac : ‖inner ℂ ψ φ‖ * (‖inner ℂ ψ φ‖ - 1) = 0 := by linarith
  rcases mul_eq_zero.1 hfac with h0 | h1
  · exact Or.inl (norm_eq_zero.1 h0)
  · exact Or.inr (sub_eq_zero.1 h1)

theorem tensor_no_cloning_isometry (U : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H))
    {blank ψ φ : H} (hblank : ‖blank‖ = 1) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (horth : inner ℂ ψ φ ≠ 0) (hnoncoll : ∀ c : ℂ, φ ≠ c • ψ) :
    ¬ (U (ψ ⊗ₜ[ℂ] blank) = c₁ • (ψ ⊗ₜ[ℂ] ψ) ∧ U (φ ⊗ₜ[ℂ] blank) = c₂ • (φ ⊗ₜ[ℂ] φ)) := by
  rintro ⟨h1, h2⟩
  rcases tensor_no_cloning_overlap U hblank hc₁ hc₂ h1 h2 with h0 | hone
  · exact horth h0
  · obtain ⟨c, -, hc⟩ := unit_collinear_of_norm_inner_eq_one hψ hφ hone
    exact hnoncoll c hc

theorem tensor_no_cloning_ancilla (V : (H ⊗[ℂ] H) →ₗᵢ[ℂ] (H ⊗[ℂ] H) ⊗[ℂ] E)
    {blank ψ φ : H} (hblank : ‖blank‖ = 1) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    {env₁ env₂ : E} (henv₁ : ‖env₁‖ = 1) (henv₂ : ‖env₂‖ = 1)
    (hclone₁ : V (ψ ⊗ₜ[ℂ] blank) = (ψ ⊗ₜ[ℂ] ψ) ⊗ₜ[ℂ] env₁)
    (hclone₂ : V (φ ⊗ₜ[ℂ] blank) = (φ ⊗ₜ[ℂ] φ) ⊗ₜ[ℂ] env₂) :
    inner ℂ ψ φ = 0 ∨ ∃ c : ℂ, ‖c‖ = 1 ∧ φ = c • ψ := by
  have hiso := V.inner_map_map (ψ ⊗ₜ[ℂ] blank) (φ ⊗ₜ[ℂ] blank)
  rw [hclone₁, hclone₂, TensorProduct.inner_tmul, TensorProduct.inner_tmul,
    TensorProduct.inner_tmul] at hiso
  have hb : inner ℂ blank blank = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hblank]
    simp
  rw [hb, mul_one] at hiso
  have hnorm := congrArg norm hiso
  simp only [norm_mul] at hnorm
  have henv_le : ‖inner ℂ env₁ env₂‖ ≤ 1 := by
    calc ‖inner ℂ env₁ env₂‖ ≤ ‖env₁‖ * ‖env₂‖ := norm_inner_le_norm env₁ env₂
      _ = 1 := by rw [henv₁, henv₂, mul_one]
  have hψφ_le : ‖inner ℂ ψ φ‖ ≤ 1 := by
    calc ‖inner ℂ ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := norm_inner_le_norm ψ φ
      _ = 1 := by rw [hψ, hφ, mul_one]
  have hle_sq : ‖inner ℂ ψ φ‖ ≤ ‖inner ℂ ψ φ‖ * ‖inner ℂ ψ φ‖ := by
    calc ‖inner ℂ ψ φ‖ = ‖inner ℂ ψ φ‖ * ‖inner ℂ ψ φ‖ * ‖inner ℂ env₁ env₂‖ := hnorm.symm
      _ ≤ ‖inner ℂ ψ φ‖ * ‖inner ℂ ψ φ‖ * 1 :=
          mul_le_mul_of_nonneg_left henv_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = ‖inner ℂ ψ φ‖ * ‖inner ℂ ψ φ‖ := mul_one _
  have hnn : 0 ≤ ‖inner ℂ ψ φ‖ := norm_nonneg _
  have hprod : ‖inner ℂ ψ φ‖ * (1 - ‖inner ℂ ψ φ‖) = 0 := by
    have h1 : 0 ≤ ‖inner ℂ ψ φ‖ * (1 - ‖inner ℂ ψ φ‖) := mul_nonneg hnn (sub_nonneg.2 hψφ_le)
    linarith
  rcases mul_eq_zero.1 hprod with h0 | h1
  · exact Or.inl (norm_eq_zero.1 h0)
  · exact Or.inr (unit_collinear_of_norm_inner_eq_one hψ hφ (by linarith))

end HilbertTensor

section UniversalFin

def ketZeroFin (d : ℕ) (hd : 2 ≤ d) : EuclideanSpace ℂ (Fin d) :=
  EuclideanSpace.single ⟨0, by omega⟩ 1

def ketPlusFin (d : ℕ) (hd : 2 ≤ d) : EuclideanSpace ℂ (Fin d) :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) •
    (EuclideanSpace.single ⟨0, by omega⟩ 1 + EuclideanSpace.single ⟨1, by omega⟩ 1)

theorem norm_ketZeroFin (d : ℕ) (hd : 2 ≤ d) : ‖ketZeroFin d hd‖ = 1 := by
  simp [ketZeroFin]

theorem norm_ketPlusFin (d : ℕ) (hd : 2 ≤ d) : ‖ketPlusFin d hd‖ = 1 := by
  have horth : inner ℂ (EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℂ))
      (EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℂ)) = 0 := by
    simp [EuclideanSpace.inner_single_left]
  have hsum_sq : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℂ) +
      EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℂ)‖ ^ 2 = 2 := by
    rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth]
    simp
    norm_num
  have hsum : ‖EuclideanSpace.single (⟨0, by omega⟩ : Fin d) (1 : ℂ) +
      EuclideanSpace.single (⟨1, by omega⟩ : Fin d) (1 : ℂ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), hsum_sq]
  rw [ketPlusFin, norm_smul, hsum, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2))]
  exact inv_mul_cancel₀ (Real.sqrt_pos.2 two_pos).ne'

theorem sqrt_two_mul_inner_ketZeroFin_ketPlusFin (d : ℕ) (hd : 2 ≤ d) :
    ((Real.sqrt 2 : ℝ) : ℂ) * inner ℂ (ketZeroFin d hd) (ketPlusFin d hd) = 1 := by
  have hne : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, by omega⟩ := by
    intro h
    have := congrArg Fin.val h
    simp at this
  have hinner : inner ℂ (ketZeroFin d hd) (ketPlusFin d hd) = (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [ketZeroFin, ketPlusFin, inner_smul_right, inner_add_right]
    simp [EuclideanSpace.inner_single_left, hne]
  rw [hinner, ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.2 two_pos).ne',
    Complex.ofReal_one]

theorem no_universal_cloner_fin (d : ℕ) (hd : 2 ≤ d)
    (U : (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) →ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)))
    (blank : EuclideanSpace ℂ (Fin d)) (hblank : ‖blank‖ = 1) :
    ¬ ∀ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 →
      ∃ c : ℂ, ‖c‖ = 1 ∧ U (ψ ⊗ₜ[ℂ] blank) = c • (ψ ⊗ₜ[ℂ] ψ) := by
  intro hall
  obtain ⟨c₁, hc₁, h1⟩ := hall (ketZeroFin d hd) (norm_ketZeroFin d hd)
  obtain ⟨c₂, hc₂, h2⟩ := hall (ketPlusFin d hd) (norm_ketPlusFin d hd)
  have hmul := sqrt_two_mul_inner_ketZeroFin_ketPlusFin d hd
  rcases tensor_no_cloning_overlap U hblank hc₁ hc₂ h1 h2 with h0 | hone
  · rw [h0, mul_zero] at hmul
    exact zero_ne_one hmul
  · have hnorm := congrArg norm hmul
    rw [norm_mul, hone, mul_one, norm_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at hnorm
    have hsq : (Real.sqrt 2) ^ 2 = 1 ^ 2 := congrArg (fun x => x ^ 2) hnorm
    rw [Real.sq_sqrt two_pos.le] at hsq
    norm_num at hsq

end UniversalFin

section KroneckerAndMState

variable {a b d : Type*} [Fintype a] [Fintype b] [Fintype d]

def ketInner (ψ φ : d → ℂ) : ℂ := ∑ i : d, star (ψ i) * φ i

theorem ketInner_self_of_ket (ψ : Ket d) : ketInner ψ.vec ψ.vec = 1 := by
  unfold ketInner
  have hterm : ∀ i : d, star (ψ.vec i) * ψ.vec i = ((‖ψ.vec i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  simp_rw [hterm]
  exact_mod_cast ψ.normalized'

theorem ketInner_prod (ψ₁ ψ₂ : a → ℂ) (φ₁ φ₂ : b → ℂ) :
    ketInner (fun p : a × b => ψ₁ p.1 * φ₁ p.2) (fun p : a × b => ψ₂ p.1 * φ₂ p.2) =
      ketInner ψ₁ ψ₂ * ketInner φ₁ φ₂ := by
  unfold ketInner
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_mul']
  ring

theorem ketInner_isometry_mulVec {e : Type*} [Fintype e] [DecidableEq d]
    (V : Matrix e d ℂ) (hV : Vᴴ * V = 1) (x y : d → ℂ) :
    ketInner (V *ᵥ x) (V *ᵥ y) = ketInner x y := by
  have hdot : ∀ (u v : d → ℂ), ketInner u v = star u ⬝ᵥ v := fun _ _ => rfl
  have hdote : ∀ (u v : e → ℂ), ketInner u v = star u ⬝ᵥ v := fun _ _ => rfl
  rw [hdote, hdot, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, hV, Matrix.one_mulVec]

theorem kronecker_no_cloning [DecidableEq d] (V : Matrix (d × d) (d × d) ℂ) (hV : Vᴴ * V = 1)
    (blank ψ φ : Ket d) {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ = 1) (hc₂ : ‖c₂‖ = 1)
    (hclone₁ : V *ᵥ (ψ ⊗ᵠ blank).vec = c₁ • (ψ ⊗ᵠ ψ).vec)
    (hclone₂ : V *ᵥ (φ ⊗ᵠ blank).vec = c₂ • (φ ⊗ᵠ φ).vec) :
    ketInner ψ.vec φ.vec = 0 ∨ ‖ketInner ψ.vec φ.vec‖ = 1 := by
  have hiso := ketInner_isometry_mulVec V hV (ψ ⊗ᵠ blank).vec (φ ⊗ᵠ blank).vec
  rw [hclone₁, hclone₂] at hiso
  have hlhs : ketInner (c₁ • (ψ ⊗ᵠ ψ).vec) (c₂ • (φ ⊗ᵠ φ).vec) =
      star c₁ * c₂ * (ketInner ψ.vec φ.vec * ketInner ψ.vec φ.vec) := by
    have hsmul : ∀ (α β : ℂ) (u v : d × d → ℂ),
        ketInner (α • u) (β • v) = star α * β * ketInner u v := fun α β u v => by
      unfold ketInner
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Pi.smul_apply, smul_eq_mul, star_mul']
      ring
    rw [hsmul, show (ψ ⊗ᵠ ψ).vec = fun p => ψ.vec p.1 * ψ.vec p.2 from rfl,
      show (φ ⊗ᵠ φ).vec = fun p => φ.vec p.1 * φ.vec p.2 from rfl, ketInner_prod]
  have hrhs : ketInner (ψ ⊗ᵠ blank).vec (φ ⊗ᵠ blank).vec = ketInner ψ.vec φ.vec := by
    rw [show (ψ ⊗ᵠ blank).vec = fun p => ψ.vec p.1 * blank.vec p.2 from rfl,
      show (φ ⊗ᵠ blank).vec = fun p => φ.vec p.1 * blank.vec p.2 from rfl,
      ketInner_prod, ketInner_self_of_ket, mul_one]
  rw [hlhs, hrhs] at hiso
  have hnorm := congrArg norm hiso
  simp only [norm_mul, Complex.star_def, RCLike.norm_conj, hc₁, hc₂, one_mul] at hnorm
  have hfac : ‖ketInner ψ.vec φ.vec‖ * (‖ketInner ψ.vec φ.vec‖ - 1) = 0 := by linarith
  rcases mul_eq_zero.1 hfac with h0 | h1
  · exact Or.inl (norm_eq_zero.1 h0)
  · exact Or.inr (sub_eq_zero.1 h1)

theorem mState_inner_U_conj [DecidableEq d] (ρ σ : MState d) (U : 𝐔[d]) :
    ⟪(ρ.U_conj U).M, (σ.U_conj U).M⟫ = ⟪ρ.M, σ.M⟫ := by
  change (U.val * ρ.m * U.valᴴ * (U.val * σ.m * U.valᴴ)).trace.re = (ρ.m * σ.m).trace.re
  have hU : U.valᴴ * U.val = 1 := Unitary.coe_star_mul_self U
  have hmul : U.val * ρ.m * U.valᴴ * (U.val * σ.m * U.valᴴ) =
      U.val * (ρ.m * σ.m) * U.valᴴ := by
    calc U.val * ρ.m * U.valᴴ * (U.val * σ.m * U.valᴴ)
        = U.val * ρ.m * (U.valᴴ * U.val) * σ.m * U.valᴴ := by simp only [Matrix.mul_assoc]
      _ = U.val * (ρ.m * σ.m) * U.valᴴ := by
            rw [hU, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
  rw [hmul, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

theorem mState_inner_prod [DecidableEq a] [DecidableEq b] (ρ₁ ρ₂ : MState a) (σ₁ σ₂ : MState b) :
    ⟪(ρ₁ ⊗ᴹ σ₁).M, (ρ₂ ⊗ᴹ σ₂).M⟫ = ⟪ρ₁.M, ρ₂.M⟫ * ⟪σ₁.M, σ₂.M⟫ := by
  change ((ρ₁.m ⊗ₖ σ₁.m) * (ρ₂.m ⊗ₖ σ₂.m)).trace.re =
    (ρ₁.m * ρ₂.m).trace.re * (σ₁.m * σ₂.m).trace.re
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker,
    ← HermitianMat.inner_eq_trace_rc ρ₁.M ρ₂.M,
    ← HermitianMat.inner_eq_trace_rc σ₁.M σ₂.M]
  simp [HermitianMat.inner_eq_re_trace]

theorem mState_inner_pure [DecidableEq d] (ψ φ : Ket d) :
    ⟪(MState.pure ψ).M, (MState.pure φ).M⟫ = ‖ketInner ψ.vec φ.vec‖ ^ 2 := by
  change ((MState.pure ψ).m * (MState.pure φ).m).trace.re = ‖ketInner ψ.vec φ.vec‖ ^ 2
  have htr : ((MState.pure ψ).m * (MState.pure φ).m).trace =
      star (ketInner ψ.vec φ.vec) * ketInner ψ.vec φ.vec := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply, Ket.apply,
      ketInner, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [htr, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem mState_no_cloning [DecidableEq d] (U : 𝐔[d × d]) (σ : MState d) (ψ φ : Ket d)
    (hclone₁ : (MState.pure ψ ⊗ᴹ σ).U_conj U = MState.pure ψ ⊗ᴹ MState.pure ψ)
    (hclone₂ : (MState.pure φ ⊗ᴹ σ).U_conj U = MState.pure φ ⊗ᴹ MState.pure φ) :
    ketInner ψ.vec φ.vec = 0 ∨ ‖ketInner ψ.vec φ.vec‖ = 1 := by
  have hp_pure : (MState.pure ψ).purity = 1 :=
    (MState.pure_iff_purity_one (MState.pure ψ)).1 ⟨ψ, rfl⟩
  have hσ_pure : σ.purity = 1 := by
    have h1 := mState_inner_U_conj (MState.pure ψ ⊗ᴹ σ) (MState.pure ψ ⊗ᴹ σ) U
    rw [hclone₁, mState_inner_prod, mState_inner_prod] at h1
    change (MState.pure ψ).purity * (MState.pure ψ).purity =
      (MState.pure ψ).purity * σ.purity at h1
    rw [hp_pure, one_mul, one_mul] at h1
    exact h1.symm
  have h2 := mState_inner_U_conj (MState.pure ψ ⊗ᴹ σ) (MState.pure φ ⊗ᴹ σ) U
  rw [hclone₁, hclone₂, mState_inner_prod, mState_inner_prod, mState_inner_pure] at h2
  change ‖ketInner ψ.vec φ.vec‖ ^ 2 * ‖ketInner ψ.vec φ.vec‖ ^ 2 =
    ‖ketInner ψ.vec φ.vec‖ ^ 2 * σ.purity at h2
  rw [hσ_pure, mul_one] at h2
  have hfac : ‖ketInner ψ.vec φ.vec‖ ^ 2 * (‖ketInner ψ.vec φ.vec‖ ^ 2 - 1) = 0 := by linarith
  rcases mul_eq_zero.1 hfac with h0 | h1
  · exact Or.inl (norm_eq_zero.1 (sq_eq_zero_iff.1 h0))
  · have hnn : 0 ≤ ‖ketInner ψ.vec φ.vec‖ := norm_nonneg _
    exact Or.inr (by nlinarith)

end KroneckerAndMState

section OrthogonalCloningCounterexamples

def cnotMatrix : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q => if p = (q.1, q.1 + q.2) then 1 else 0

theorem cnotMatrix_unitary :
    cnotMatrixᴴ * cnotMatrix = 1 ∧ cnotMatrix * cnotMatrixᴴ = 1 := by
  constructor <;>
  · ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [cnotMatrix, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]

theorem cnotMatrix_clones_basis (i : Fin 2) :
    cnotMatrix *ᵥ (Ket.basis i ⊗ᵠ Ket.basis (0 : Fin 2)).vec =
      (Ket.basis i ⊗ᵠ Ket.basis i).vec := by
  ext ⟨a, b⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [cnotMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Ket.prod, Ket.basis, Ket.apply]

def plusKet : Ket (Fin 2) where
  vec _ := (((Real.sqrt 2 : ℝ)⁻¹ : ℝ) : ℂ)
  normalized' := by
    rw [Fin.sum_univ_two]
    simp only [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg 2)),
      inv_pow, Real.sq_sqrt two_pos.le]
    norm_num

theorem cnotMatrix_entangles_plus :
    cnotMatrix *ᵥ (plusKet ⊗ᵠ Ket.basis (0 : Fin 2)).vec = (Ket.MES (Fin 2)).vec := by
  ext ⟨a, b⟩
  fin_cases a <;> fin_cases b <;>
    simp [cnotMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
      Ket.prod, Ket.basis, Ket.MES, plusKet, Ket.apply]

theorem cnotMatrix_does_not_clone_plus :
    cnotMatrix *ᵥ (plusKet ⊗ᵠ Ket.basis (0 : Fin 2)).vec ≠ (plusKet ⊗ᵠ plusKet).vec := by
  rw [cnotMatrix_entangles_plus]
  intro h
  exact Ket.MES_isEntangled ⟨plusKet, plusKet, Ket.ext (congrFun h)⟩

def caddTensorLinear (d : ℕ) [NeZero d] :
    (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) →ₗ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :=
  TensorProduct.lift
    { toFun := fun x =>
        { toFun := fun y =>
            ∑ i : Fin d, ∑ j : Fin d, (x i * y j) •
              (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single (i + j) (1 : ℂ))
          map_add' := fun y₁ y₂ => by
            simp only [PiLp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c y => by
            simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            congr 1
            ring }
      map_add' := fun x₁ x₂ => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, PiLp.add_apply,
          add_mul, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext y
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        ring }

theorem caddTensorLinear_single (d : ℕ) [NeZero d] (i j : Fin d) :
    caddTensorLinear d
      (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1 : ℂ)) =
      EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single (i + j) (1 : ℂ) := by
  simp only [caddTensorLinear, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      simp [EuclideanSpace.single, hk]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro k _ hk
    refine Finset.sum_eq_zero fun l _ => ?_
    simp [EuclideanSpace.single, hk]
  · intro h
    exact absurd (Finset.mem_univ i) h

theorem caddTensorLinear_inner (d : ℕ) [NeZero d]
    (u v : EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) :
    inner ℂ (caddTensorLinear d u) (caddTensorLinear d v) = inner ℂ u v := by
  have hbasis : ∀ (i j k l : Fin d),
      inner ℂ (caddTensorLinear d (EuclideanSpace.single i 1 ⊗ₜ[ℂ] EuclideanSpace.single j 1))
        (caddTensorLinear d (EuclideanSpace.single k 1 ⊗ₜ[ℂ] EuclideanSpace.single l 1)) =
      inner ℂ (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1 : ℂ))
        (EuclideanSpace.single k (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single l (1 : ℂ)) := by
    intro i j k l
    rw [caddTensorLinear_single, caddTensorLinear_single, TensorProduct.inner_tmul,
      TensorProduct.inner_tmul]
    simp only [EuclideanSpace.inner_single_left, EuclideanSpace.single]
    by_cases hik : k = i
    · subst hik
      by_cases hjl : l = j
      · subst hjl
        simp
      · have hadd : k + l ≠ k + j := fun h => hjl (add_left_cancel h)
        simp [hjl, hadd]
    · simp [hik]
  have hpure : ∀ (x y z w : EuclideanSpace ℂ (Fin d)),
      inner ℂ (caddTensorLinear d (x ⊗ₜ[ℂ] y)) (caddTensorLinear d (z ⊗ₜ[ℂ] w)) =
      inner ℂ (x ⊗ₜ[ℂ] y) (z ⊗ₜ[ℂ] w) := by
    intro x y z w
    have hexp : ∀ a : EuclideanSpace ℂ (Fin d),
        a = ∑ i : Fin d, a i • EuclideanSpace.single i (1 : ℂ) := fun a => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℂ).sum_repr a]
      simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hexp x, hexp y, hexp z, hexp w]
    conv_rhs => rw [hexp x, hexp y, hexp z, hexp w]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, sum_inner, inner_sum,
      inner_smul_left, inner_smul_right, hbasis]
  induction u using TensorProduct.inductionOn with
  | tmul x y =>
    induction v using TensorProduct.inductionOn with
    | tmul z w => exact hpure x y z w
    | add v₁ v₂ ih₁ ih₂ => simp [map_add, inner_add_right, ih₁, ih₂]
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, inner_add_left, ih₁, ih₂]

def caddTensorIsometry (d : ℕ) [NeZero d] :
    (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) →ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin d) ⊗[ℂ] EuclideanSpace ℂ (Fin d)) where
  toLinearMap := caddTensorLinear d
  norm_map' x := by
    have hsq : ‖caddTensorLinear d x‖ ^ 2 = ‖x‖ ^ 2 := by
      have h := congrArg Complex.re (caddTensorLinear_inner d x x)
      simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow, Complex.ofReal_re] using h
    nlinarith [norm_nonneg (caddTensorLinear d x), norm_nonneg x]

theorem caddTensorIsometry_clones_orthogonal_basis (d : ℕ) [NeZero d] (i : Fin d) :
    caddTensorIsometry d
      (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single (0 : Fin d) (1 : ℂ)) =
      EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single i (1 : ℂ) := by
  change caddTensorLinear d _ = _
  rw [caddTensorLinear_single, add_zero]

def cnotTensorIsometry :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) →ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  caddTensorIsometry 2

theorem caddTensorLinear_two_involutive
    (u : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    caddTensorLinear 2 (caddTensorLinear 2 u) = u := by
  have hsingle : ∀ i j : Fin 2,
      caddTensorLinear 2 (caddTensorLinear 2
        (EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1 : ℂ))) =
      EuclideanSpace.single i (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single j (1 : ℂ) := by
    intro i j
    rw [caddTensorLinear_single, caddTensorLinear_single]
    have hii : i + (i + j) = j := by fin_cases i <;> fin_cases j <;> decide
    rw [hii]
  have hpure : ∀ x y : EuclideanSpace ℂ (Fin 2),
      caddTensorLinear 2 (caddTensorLinear 2 (x ⊗ₜ[ℂ] y)) = x ⊗ₜ[ℂ] y := by
    intro x y
    have hexp : ∀ a : EuclideanSpace ℂ (Fin 2),
        a = ∑ i : Fin 2, a i • EuclideanSpace.single i (1 : ℂ) := fun a => by
      conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 2) ℂ).sum_repr a]
      simp [EuclideanSpace.basisFun_apply]
    conv_lhs => rw [hexp x, hexp y]
    conv_rhs => rw [hexp x, hexp y]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_sum, map_smul, hsingle]
  induction u using TensorProduct.inductionOn with
  | tmul x y => exact hpure x y
  | add u₁ u₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]

theorem cnotTensorIsometry_involutive
    (u : EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :
    cnotTensorIsometry (cnotTensorIsometry u) = u :=
  caddTensorLinear_two_involutive u

def cnotTensorUnitary :
    (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) ≃ₗᵢ[ℂ]
      (EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  LinearIsometryEquiv.ofLinearIsometry cnotTensorIsometry cnotTensorIsometry.toLinearMap
    (LinearMap.ext caddTensorLinear_two_involutive)
    (LinearMap.ext caddTensorLinear_two_involutive)

theorem cnotTensorIsometry_clones_qubit_basis :
    cnotTensorUnitary
      (EuclideanSpace.single (0 : Fin 2) (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ)) =
      EuclideanSpace.single 0 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ) ∧
    cnotTensorUnitary
      (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 0 (1 : ℂ)) =
      EuclideanSpace.single 1 (1 : ℂ) ⊗ₜ[ℂ] EuclideanSpace.single 1 (1 : ℂ) :=
  ⟨by change caddTensorLinear 2 _ = _; rw [caddTensorLinear_single, add_zero],
   by change caddTensorLinear 2 _ = _; rw [caddTensorLinear_single, add_zero]⟩

end OrthogonalCloningCounterexamples

end PhysProof.ItFromBit

assert_pure_kernel PhysProof.ItFromBit.unit_collinear_of_norm_inner_eq_one
assert_pure_kernel PhysProof.ItFromBit.tensor_no_cloning_overlap
assert_pure_kernel PhysProof.ItFromBit.tensor_no_cloning_isometry
assert_pure_kernel PhysProof.ItFromBit.tensor_no_cloning_ancilla
assert_pure_kernel PhysProof.ItFromBit.no_universal_cloner_fin
assert_pure_kernel PhysProof.ItFromBit.ketInner_prod
assert_pure_kernel PhysProof.ItFromBit.kronecker_no_cloning
assert_pure_kernel PhysProof.ItFromBit.mState_no_cloning
assert_pure_kernel PhysProof.ItFromBit.cnotMatrix_unitary
assert_pure_kernel PhysProof.ItFromBit.cnotMatrix_clones_basis
assert_pure_kernel PhysProof.ItFromBit.cnotMatrix_entangles_plus
assert_pure_kernel PhysProof.ItFromBit.cnotMatrix_does_not_clone_plus
assert_pure_kernel PhysProof.ItFromBit.caddTensorIsometry_clones_orthogonal_basis
assert_pure_kernel PhysProof.ItFromBit.cnotTensorIsometry_involutive
assert_pure_kernel PhysProof.ItFromBit.cnotTensorUnitary
assert_pure_kernel PhysProof.ItFromBit.cnotTensorIsometry_clones_qubit_basis
