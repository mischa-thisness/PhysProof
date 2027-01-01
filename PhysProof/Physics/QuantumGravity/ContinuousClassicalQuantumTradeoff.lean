import PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Util.AssertNoSorry
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Continuous CQ Decoherence-Diffusion Trade-Off — Constant-coeff finite-mode CQ CCP iff block PSD (D2 symm, L indep of I) & assumed-drift 2-mass bound; non-relativistic, no classical-gravity proof or unmeasured exclusion. -/

set_option linter.style.longLine false

noncomputable section

open scoped BigOperators ComplexOrder Matrix Kronecker

namespace PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff

section Generator

def matrixPartial {C m : Type} [Fintype C] [DecidableEq C] (i : C)
    (ρ : (C → ℝ) → Matrix m m ℂ) (z : C → ℝ) : Matrix m m ℂ :=
  Matrix.of fun r c => fderiv ℝ (fun w : C → ℝ => ρ w r c) z (Pi.single i (1 : ℝ))

def liftToAncilla {Q : Type} (k : ℕ) (X : Matrix Q Q ℂ) :
    Matrix (Q × Fin k) (Q × Fin k) ℂ :=
  X ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure ContinuousCQGenerator (Q C A : Type) where
  H : Matrix Q Q ℂ
  v : C → ℝ
  L : A → Matrix Q Q ℂ
  D0 : Matrix A A ℂ
  D1 : Matrix C A ℂ
  D2 : Matrix C C ℝ

def ContinuousCQGenerator.D2Complex {Q C A : Type}
    (G : ContinuousCQGenerator Q C A) : Matrix C C ℂ :=
  G.D2.map Complex.ofReal

def ContinuousCQGenerator.tradeoffBlock {Q C A : Type}
    (G : ContinuousCQGenerator Q C A) : Matrix (C ⊕ A) (C ⊕ A) ℂ :=
  Matrix.fromBlocks G.D2Complex (((2 : ℂ)⁻¹) • G.D1) (((2 : ℂ)⁻¹) • G.D1)ᴴ G.D0

def ContinuousCQGenerator.quantumGenerator {Q C A : Type} [Fintype Q] [Fintype A]
    (G : ContinuousCQGenerator Q C A) (X : Matrix Q Q ℂ) : Matrix Q Q ℂ :=
  (-Complex.I) • (G.H * X - X * G.H) +
    ∑ α : A, ∑ β : A, G.D0 α β •
      (G.L α * X * (G.L β)ᴴ -
        ((2 : ℂ)⁻¹) • ((G.L β)ᴴ * G.L α * X + X * (G.L β)ᴴ * G.L α))

def ContinuousCQGenerator.applyTensor {Q C A : Type}
    [Fintype Q] [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A) (k : ℕ)
    (ρ : (C → ℝ) → Matrix (Q × Fin k) (Q × Fin k) ℂ) (z : C → ℝ) :
    Matrix (Q × Fin k) (Q × Fin k) ℂ :=
  let Hk := liftToAncilla k G.H
  let Lk : A → Matrix (Q × Fin k) (Q × Fin k) ℂ := fun α => liftToAncilla k (G.L α)
  (-Complex.I) • (Hk * ρ z - ρ z * Hk) +
    ∑ α : A, ∑ β : A, G.D0 α β •
      (Lk α * ρ z * (Lk β)ᴴ -
        ((2 : ℂ)⁻¹) • ((Lk β)ᴴ * Lk α * ρ z + ρ z * (Lk β)ᴴ * Lk α)) -
    ∑ i : C, ((G.v i : ℝ) : ℂ) • matrixPartial i ρ z -
    ((2 : ℂ)⁻¹) • ∑ i : C, ∑ α : A,
      (star (G.D1 i α) • (Lk α * matrixPartial i ρ z) +
        G.D1 i α • (matrixPartial i ρ z * (Lk α)ᴴ)) +
    ((2 : ℂ)⁻¹) • ∑ i : C, ∑ j : C,
      ((G.D2 i j : ℝ) : ℂ) • matrixPartial i (matrixPartial j ρ) z

def ContinuousCQGenerator.IsConditionallyCompletelyPositive {Q C A : Type}
    [Fintype Q] [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A) : Prop :=
  ∀ (k : ℕ) (ρ : (C → ℝ) → Matrix (Q × Fin k) (Q × Fin k) ℂ) (z₀ : C → ℝ)
    (ψ : Q × Fin k → ℂ),
    (∀ r c, ContDiff ℝ 2 (fun z => ρ z r c)) →
    (∀ z, (ρ z).PosSemidef) →
    star ψ ⬝ᵥ (ρ z₀) *ᵥ ψ = 0 →
    0 ≤ star ψ ⬝ᵥ (G.applyTensor k ρ z₀) *ᵥ ψ

def ContinuousCQGenerator.CouplingIndepOfIdentity {Q C A : Type}
    [DecidableEq Q] [Fintype A]
    (G : ContinuousCQGenerator Q C A) : Prop :=
  ∀ (c₀ : ℂ) (c : A → ℂ),
    c₀ • (1 : Matrix Q Q ℂ) + ∑ α : A, c α • G.L α = 0 → ∀ α : A, c α = 0

private lemma psd_dotProduct_eq_zero_imp_mulVec_eq_zero
    {m : Type*} [Fintype m] {M : Matrix m m ℂ} (hM : M.PosSemidef)
    {ψ : m → ℂ} (h0 : star ψ ⬝ᵥ M *ᵥ ψ = 0) :
    M *ᵥ ψ = 0 ∧ star ψ ᵥ* M = 0 := by
  have hQ := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hM).2
  have hH : Mᴴ = M := hM.isHermitian.eq
  have hmv : M *ᵥ ψ = 0 := by
    by_contra hne
    let w : m → ℂ := M *ᵥ ψ
    have hw_pos : 0 < (star w ⬝ᵥ w).re := by
      have h1 : (star w ⬝ᵥ w).re = ∑ i : m, ‖w i‖ ^ 2 := by
        simp only [dotProduct, Pi.star_apply, Complex.re_sum, Complex.star_def]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [h1]
      have hex : ∃ i : m, w i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hne (funext hall)
      obtain ⟨i0, hi0⟩ := hex
      exact Finset.sum_pos' (fun i _ => sq_nonneg ‖w i‖)
        ⟨i0, Finset.mem_univ i0, sq_pos_of_pos (norm_pos_iff.mpr hi0)⟩
    have hw_im : (star w ⬝ᵥ w).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def]
      apply Finset.sum_eq_zero
      intro i _
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    have hw_real : star w ⬝ᵥ w = ((star w ⬝ᵥ w).re : ℂ) := Complex.ext rfl hw_im
    have hMw_le := Complex.le_def.mp (hQ w)
    have hMw_nonneg : 0 ≤ (star w ⬝ᵥ M *ᵥ w).re := hMw_le.1
    let B : ℝ := (star w ⬝ᵥ w).re
    let A : ℝ := (star w ⬝ᵥ M *ᵥ w).re
    let t : ℝ := B / (A + 1)
    have ht_pos : 0 < t := div_pos hw_pos (by linarith)
    let v : m → ℂ := ψ - (t : ℂ) • w
    have hv_nonneg : 0 ≤ (star v ⬝ᵥ M *ᵥ v).re := (Complex.le_def.mp (hQ v)).1
    have hstar_v : star v = star ψ - (t : ℂ) • star w := by
      ext i
      simp [v, Pi.star_apply]
    have hstar_w_M : star w ⬝ᵥ M *ᵥ ψ = star w ⬝ᵥ w := rfl
    have hstar_ψ_M : star ψ ⬝ᵥ M *ᵥ w = star w ⬝ᵥ w := by
      have h1 : star (star ψ ⬝ᵥ M *ᵥ w) = star w ⬝ᵥ Mᴴ *ᵥ ψ := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hH] at h1
      have h2 := congrArg star h1
      rw [star_star, hstar_w_M, hw_real, Complex.star_def, Complex.conj_ofReal, ← hw_real] at h2
      exact h2
    have hcalc : star v ⬝ᵥ M *ᵥ v =
        -((2 * t : ℝ) : ℂ) * (star w ⬝ᵥ w) + ((t ^ 2 : ℝ) : ℂ) * (star w ⬝ᵥ M *ᵥ w) := by
      rw [hstar_v, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
        sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
        h0, hstar_ψ_M, hstar_w_M]
      simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      ring
    simp only [hcalc, Complex.add_re, Complex.mul_re, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, hw_im, mul_zero, sub_zero, neg_zero] at hv_nonneg
    have hMw_im : (star w ⬝ᵥ M *ᵥ w).im = 0 := hMw_le.2.symm
    rw [hMw_im, mul_zero, sub_zero] at hv_nonneg
    have hv' : 0 ≤ -(2 * t * B) + t ^ 2 * A := by linarith
    have htA : t * A < B := by
      have hA1 : 0 < A + 1 := by linarith
      rw [show t * A = B * (A / (A + 1)) by simp only [t]; ring]
      have hlt : A / (A + 1) < 1 := (div_lt_one hA1).mpr (by linarith)
      nlinarith
    nlinarith
  refine ⟨hmv, ?_⟩
  ext j
  have h1 : (star ψ ᵥ* M) j = star ((M *ᵥ ψ) j) := by
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum, star_mul']
    refine Finset.sum_congr rfl fun i _ => ?_
    have hij := congrFun₂ hH j i
    simp only [Matrix.conjTranspose_apply] at hij
    rw [← hij, star_star]
    ring
  rw [h1, hmv]
  simp

private lemma real_second_deriv_nonneg_of_min
    {g g' : ℝ → ℝ} {g''₀ : ℝ}
    (hnonneg : ∀ t : ℝ, 0 ≤ g t)
    (h0 : g 0 = 0)
    (hd : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (hd2 : HasDerivAt g' g''₀ 0) :
    g' 0 = 0 ∧ 0 ≤ g''₀ := by
  have hmin : IsLocalMin g 0 :=
    Filter.Eventually.of_forall fun t => by rw [h0]; exact hnonneg t
  have hderiv0 : g' 0 = 0 := hmin.hasDerivAt_eq_zero (hd 0)
  refine ⟨hderiv0, ?_⟩
  by_contra hlt
  push Not at hlt
  have htend := hasDerivAt_iff_tendsto_slope_zero.mp hd2
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) {0}ᶜ, t⁻¹ • (g' (0 + t) - g' 0) < 0 :=
    htend.eventually (gt_mem_nhds hlt)
  rw [Filter.Eventually, Metric.mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hεpos, hε⟩ := hev
  let δ : ℝ := ε / 2
  have hδpos : 0 < δ := half_pos hεpos
  have hcont : ContinuousOn g (Set.Icc 0 δ) :=
    fun t _ => (hd t).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo 0 δ, HasDerivAt g (g' t) t := fun t _ => hd t
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g g' hδpos hcont hdiff
  have hcmem : c ∈ Metric.ball (0 : ℝ) ε ∩ ({0}ᶜ : Set ℝ) := by
    refine ⟨?_, ne_of_gt hc.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    have hδ : δ = ε / 2 := rfl
    linarith [hc.2]
  have hneg : c⁻¹ • (g' (0 + c) - g' 0) < 0 := hε hcmem
  rw [zero_add, hderiv0, sub_zero, smul_eq_mul] at hneg
  have hgc_neg : g' c < 0 := by
    have hcpos : 0 < c := hc.1
    nlinarith [inv_pos.mpr hcpos, mul_inv_cancel₀ hcpos.ne']
  have hslope_nonneg : 0 ≤ (g δ - g 0) / (δ - 0) := by
    rw [h0, sub_zero, sub_zero]
    exact div_nonneg (hnonneg δ) hδpos.le
  linarith

private lemma pi_eq_sum_single {C : Type} [Fintype C] [DecidableEq C] (u : C → ℝ) :
    u = ∑ i : C, u i • Pi.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma hasDerivAt_line_of_differentiable
    {C : Type} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → ℂ} (hf : Differentiable ℝ f)
    (z₀ u : C → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => f (z₀ + s • u))
      (∑ i : C, (u i : ℂ) * fderiv ℝ f (z₀ + t • u) (Pi.single i (1 : ℝ))) t := by
  have hline : HasDerivAt (fun s : ℝ => z₀ + s • u) u t := by
    simpa using (hasDerivAt_id t).smul_const u |>.const_add z₀
  have hcomp := (hf (z₀ + t • u)).hasFDerivAt.comp_hasDerivAt t hline
  have hval : fderiv ℝ f (z₀ + t • u) u =
      ∑ i : C, (u i : ℂ) * fderiv ℝ f (z₀ + t • u) (Pi.single i (1 : ℝ)) := by
    conv_lhs => arg 2; rw [pi_eq_sum_single u]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul]
  simpa only [Function.comp_def, hval] using hcomp

private lemma differentiable_fderiv_single_of_contDiff2
    {C : Type} [Fintype C] [DecidableEq C]
    {f : (C → ℝ) → ℂ} (hf : ContDiff ℝ 2 f) (j : C) :
    Differentiable ℝ (fun w : C → ℝ => fderiv ℝ f w (Pi.single j (1 : ℝ))) := by
  have h2 : (1 : WithTop ℕ∞) + 1 = 2 := by
    change ((1 : ℕ) : WithTop ℕ∞) + ((1 : ℕ) : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞)
    norm_cast
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := (contDiff_succ_iff_fderiv.mp (h2.symm ▸ hf)).2.2
  have hfd : Differentiable ℝ (fderiv ℝ f) := (contDiff_one_iff_fderiv.mp hf1).1
  exact hfd.clm_apply (differentiable_const (Pi.single j (1 : ℝ) : C → ℝ))

private lemma complex_hasDerivAt_zero_of_nonneg
    {F : ℝ → ℂ} {F' : ℂ}
    (hnonneg : ∀ t : ℝ, 0 ≤ F t)
    (h0 : F 0 = 0)
    (hd : HasDerivAt F F' (0 : ℝ)) :
    F' = 0 := by
  have hre : HasDerivAt (fun t : ℝ => (F t).re) F'.re (0 : ℝ) :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have him : HasDerivAt (fun t : ℝ => (F t).im) F'.im (0 : ℝ) :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  have hre0 : F'.re = 0 := by
    have hmin : IsLocalMin (fun t : ℝ => (F t).re) (0 : ℝ) :=
      Filter.Eventually.of_forall fun t => by
        dsimp only
        rw [h0, Complex.zero_re]
        exact (Complex.le_def.mp (hnonneg t)).1
    exact hmin.hasDerivAt_eq_zero hre
  have him0 : F'.im = 0 := by
    have hconst : (fun t : ℝ => (F t).im) = fun _ => (0 : ℝ) := by
      ext t
      exact (Complex.le_def.mp (hnonneg t)).2.symm
    rw [hconst] at him
    exact him.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  exact Complex.ext hre0 him0

private lemma complex_quad_first_partial_zero
    {C m : Type} [Fintype C] [DecidableEq C] [Fintype m]
    {ρ : (C → ℝ) → Matrix m m ℂ} {z₀ : C → ℝ} {ψ : m → ℂ}
    (hC2 : ∀ r c, ContDiff ℝ 2 (fun z => ρ z r c))
    (hPSD : ∀ z, (ρ z).PosSemidef)
    (hzero : star ψ ⬝ᵥ (ρ z₀) *ᵥ ψ = 0) (i : C) :
    star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ = 0 := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by
    change ((2 : ℕ) : WithTop ℕ∞) ≠ ((0 : ℕ) : WithTop ℕ∞)
    norm_cast
  let u : C → ℝ := Pi.single i (1 : ℝ)
  let F : ℝ → ℂ := fun t =>
    ∑ r : m, ∑ c : m, star (ψ r) * ρ (z₀ + t • u) r c * ψ c
  have hF_eq : ∀ t : ℝ, F t = star ψ ⬝ᵥ (ρ (z₀ + t • u)) *ᵥ ψ := fun t => by
    simp only [F, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hderiv : HasDerivAt F (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) (0 : ℝ) := by
    have hsum : HasDerivAt F
        (∑ r : m, ∑ c : m, star (ψ r) * matrixPartial i ρ z₀ r c * ψ c) (0 : ℝ) := by
      refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun c _ => ?_
      have hdiff : Differentiable ℝ (fun w => ρ w r c) := (hC2 r c).differentiable h20
      have h1 := hasDerivAt_line_of_differentiable hdiff z₀ u (0 : ℝ)
      have hsingle :
          (∑ k : C, (u k : ℂ) *
            fderiv ℝ (fun w => ρ w r c) (z₀ + (0 : ℝ) • u) (Pi.single k (1 : ℝ))) =
          matrixPartial i ρ z₀ r c := by
        simp only [u, zero_smul, add_zero, matrixPartial, Matrix.of_apply]
        have hterm : ∀ k : C, ((Pi.single i (1 : ℝ) : C → ℝ) k : ℂ) *
            fderiv ℝ (fun w => ρ w r c) z₀ (Pi.single k (1 : ℝ)) =
            if k = i then fderiv ℝ (fun w => ρ w r c) z₀ (Pi.single i (1 : ℝ)) else 0 := fun k => by
          by_cases hk : k = i
          · subst hk; simp
          · simp [hk]
        simp_rw [hterm]
        simp
      rw [hsingle] at h1
      have h2 := (h1.const_mul (star (ψ r))).mul_const (ψ c)
      convert h2 using 1
    have hrhs : (∑ r : m, ∑ c : m, star (ψ r) * matrixPartial i ρ z₀ r c * ψ c) =
        star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
    rwa [hrhs] at hsum
  have hF0 : F 0 = 0 := by
    rw [hF_eq 0]
    simpa using hzero
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := fun t => by
    rw [hF_eq t]
    exact ((Matrix.posSemidef_iff_dotProduct_mulVec).mp (hPSD (z₀ + t • u))).2 ψ
  exact complex_hasDerivAt_zero_of_nonneg hF_nonneg hF0 hderiv

private lemma sum_quad_weighted
    {C m : Type} [Fintype C] [Fintype m]
    (α : m → ℂ) (β : m → ℂ) (u : C → ℂ) (P : C → Matrix m m ℂ) :
    (∑ r : m, ∑ c : m, α r * (∑ i : C, u i * P i r c) * β c) =
      ∑ i : C, u i * (α ⬝ᵥ P i *ᵥ β) := by
  have h1 : ∀ r c : m, α r * (∑ i : C, u i * P i r c) * β c =
      ∑ i : C, u i * (α r * P i r c * β c) := fun r c => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h1]
  have hswap : ∀ r : m, (∑ c : m, ∑ i : C, u i * (α r * P i r c * β c)) =
      ∑ i : C, ∑ c : m, u i * (α r * P i r c * β c) := fun _ => Finset.sum_comm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

private lemma sum_quad_weighted2
    {C m : Type} [Fintype C] [Fintype m]
    (α : m → ℂ) (β : m → ℂ) (u : C → ℂ) (P : C → C → Matrix m m ℂ) :
    (∑ r : m, ∑ c : m, α r * (∑ j : C, ∑ i : C, u j * u i * P i j r c) * β c) =
      ∑ i : C, ∑ j : C, u i * u j * (α ⬝ᵥ P i j *ᵥ β) := by
  have h1 : ∀ r c : m,
      α r * (∑ j : C, ∑ i : C, u j * u i * P i j r c) * β c =
      ∑ i : C, u i * (α r * (∑ j : C, u j * P i j r c) * β c) := fun r c => by
    rw [Finset.sum_comm]
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [h1]
  have hswap : ∀ r : m,
      (∑ c : m, ∑ i : C, u i * (α r * (∑ j : C, u j * P i j r c) * β c)) =
      ∑ i : C, u i * (∑ c : m, α r * (∑ j : C, u j * P i j r c) * β c) := fun r => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  simp_rw [hswap]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_sum, sum_quad_weighted α β u (fun j => P i j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private lemma matrix_line_second_deriv_nonneg
    {C m : Type} [Fintype C] [DecidableEq C] [Fintype m]
    {ρ : (C → ℝ) → Matrix m m ℂ} {z₀ u : C → ℝ} {ψ φ : m → ℂ}
    (hC2 : ∀ r c, ContDiff ℝ 2 (fun z => ρ z r c))
    (hPSD : ∀ z, (ρ z).PosSemidef)
    (hzero : star ψ ⬝ᵥ (ρ z₀) *ᵥ ψ = 0) :
    0 ≤ star φ ⬝ᵥ (ρ z₀) *ᵥ φ -
      ∑ i : C, (u i : ℂ) * (star φ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) -
      ∑ i : C, (u i : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ) +
      ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, (u i : ℂ) * (u j : ℂ) *
        (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ) := by
  let a : m → ℝ → ℂ := fun r t => star (ψ r) - (t : ℂ) * star (φ r)
  let b : m → ℝ → ℂ := fun c t => ψ c - (t : ℂ) * φ c
  let M : m → m → ℝ → ℂ := fun r c t => ρ (z₀ + t • u) r c
  let M' : m → m → ℝ → ℂ := fun r c t =>
    ∑ j : C, (u j : ℂ) * matrixPartial j ρ (z₀ + t • u) r c
  let M''0 : m → m → ℂ := fun r c =>
    ∑ j : C, ∑ i : C, (u j : ℂ) * (u i : ℂ) * matrixPartial i (matrixPartial j ρ) z₀ r c
  let F : ℝ → ℂ := fun t => ∑ r : m, ∑ c : m, a r t * M r c t * b c t
  let F' : ℝ → ℂ := fun t => ∑ r : m, ∑ c : m,
    ((-star (φ r)) * M r c t * b c t +
      a r t * M' r c t * b c t +
      a r t * M r c t * (-φ c))
  let T1 : ℂ := ∑ r : m, ∑ c : m, star (φ r) * M r c 0 * φ c
  let T2 : ℂ := ∑ r : m, ∑ c : m, star (φ r) * M' r c 0 * ψ c
  let T3 : ℂ := ∑ r : m, ∑ c : m, star (ψ r) * M' r c 0 * φ c
  let T4 : ℂ := ∑ r : m, ∑ c : m, star (ψ r) * M''0 r c * ψ c
  let F''0 : ℂ := (2 : ℂ) * T1 - (2 : ℂ) * T2 - (2 : ℂ) * T3 + T4
  have hofReal : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := fun t => by
    simpa [Complex.real_smul] using (hasDerivAt_id t).smul_const (1 : ℂ)
  have ha : ∀ r t, HasDerivAt (a r) (-star (φ r)) t := fun r t => by
    have h1 := ((hofReal t).mul_const (star (φ r))).const_sub (star (ψ r))
    simpa [a] using h1
  have hb : ∀ c t, HasDerivAt (b c) (-φ c) t := fun c t => by
    have h1 := ((hofReal t).mul_const (φ c)).const_sub (ψ c)
    simpa [b] using h1
  have hM : ∀ r c t, HasDerivAt (M r c) (M' r c t) t := fun r c t =>
    hasDerivAt_line_of_differentiable ((hC2 r c).differentiable (by norm_num)) z₀ u t
  have hM' : ∀ r c, HasDerivAt (M' r c) (M''0 r c) (0 : ℝ) := fun r c => by
    have hsum : HasDerivAt
        (fun s : ℝ => ∑ j : C, (u j : ℂ) * matrixPartial j ρ (z₀ + s • u) r c)
        (∑ j : C, (u j : ℂ) *
          (∑ i : C, (u i : ℂ) * matrixPartial i (matrixPartial j ρ) z₀ r c)) (0 : ℝ) := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      have hdiff := differentiable_fderiv_single_of_contDiff2 (hC2 r c) j
      have h1 := hasDerivAt_line_of_differentiable hdiff z₀ u (0 : ℝ)
      simpa only [zero_smul, add_zero, matrixPartial, Matrix.of_apply] using h1.const_mul (u j : ℂ)
    have hrhs :
        (∑ j : C, (u j : ℂ) *
          (∑ i : C, (u i : ℂ) * matrixPartial i (matrixPartial j ρ) z₀ r c)) = M''0 r c := by
      simp only [M''0, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rwa [hrhs] at hsum
  have hF : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t => by
    refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun c _ => ?_
    have h1 := ((ha r t).mul (hM r c t)).mul (hb c t)
    convert h1 using 1
    dsimp only [Pi.mul_apply]
    ring
  have hF' : HasDerivAt F' F''0 (0 : ℝ) := by
    have hsum : HasDerivAt F'
        (∑ r : m, ∑ c : m,
          ((2 : ℂ) * star (φ r) * M r c 0 * φ c -
            (2 : ℂ) * star (φ r) * M' r c 0 * ψ c -
            (2 : ℂ) * star (ψ r) * M' r c 0 * φ c +
            star (ψ r) * M''0 r c * ψ c)) (0 : ℝ) := by
      refine HasDerivAt.fun_sum fun r _ => HasDerivAt.fun_sum fun c _ => ?_
      have ht1 : HasDerivAt (fun s : ℝ => (-star (φ r)) * M r c s * b c s)
          ((-star (φ r)) * M' r c 0 * b c 0 + (-star (φ r)) * M r c 0 * (-φ c)) (0 : ℝ) := by
        have h1 := ((hM r c 0).const_mul (-star (φ r))).mul (hb c 0)
        convert h1 using 1
      have ht2 : HasDerivAt (fun s : ℝ => a r s * M' r c s * b c s)
          ((-star (φ r)) * M' r c 0 * b c 0 + a r 0 * M''0 r c * b c 0 +
            a r 0 * M' r c 0 * (-φ c)) (0 : ℝ) := by
        have h1 := ((ha r 0).mul (hM' r c)).mul (hb c 0)
        convert h1 using 1
        dsimp only [Pi.mul_apply]
        ring
      have ht3 : HasDerivAt (fun s : ℝ => a r s * M r c s * (-φ c))
          ((-star (φ r)) * M r c 0 * (-φ c) + a r 0 * M' r c 0 * (-φ c)) (0 : ℝ) := by
        have h1 := ((ha r 0).mul (hM r c 0)).mul_const (-φ c)
        convert h1 using 1
        ring
      have htot := (ht1.add ht2).add ht3
      convert htot using 1
      dsimp only [a, b]
      simp only [Complex.ofReal_zero, zero_mul, sub_zero]
      ring
    have hF''0_eq_sum :
        (∑ r : m, ∑ c : m,
          ((2 : ℂ) * star (φ r) * M r c 0 * φ c -
            (2 : ℂ) * star (φ r) * M' r c 0 * ψ c -
            (2 : ℂ) * star (ψ r) * M' r c 0 * φ c +
            star (ψ r) * M''0 r c * ψ c)) = F''0 := by
      have hinner : ∀ r : m,
          (∑ c : m, ((2 : ℂ) * star (φ r) * M r c 0 * φ c -
            (2 : ℂ) * star (φ r) * M' r c 0 * ψ c -
            (2 : ℂ) * star (ψ r) * M' r c 0 * φ c +
            star (ψ r) * M''0 r c * ψ c)) =
          (2 : ℂ) * (∑ c : m, star (φ r) * M r c 0 * φ c) -
          (2 : ℂ) * (∑ c : m, star (φ r) * M' r c 0 * ψ c) -
          (2 : ℂ) * (∑ c : m, star (ψ r) * M' r c 0 * φ c) +
          (∑ c : m, star (ψ r) * M''0 r c * ψ c) := fun r => by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
          Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg₂ (· - ·) ?_ ?_) ?_) rfl
        · refine Finset.sum_congr rfl fun c _ => by ring
        · refine Finset.sum_congr rfl fun c _ => by ring
        · refine Finset.sum_congr rfl fun c _ => by ring
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rwa [hF''0_eq_sum] at hsum
  have hF_eq : ∀ t : ℝ, F t =
      star (ψ - (t : ℂ) • φ) ⬝ᵥ (ρ (z₀ + t • u)) *ᵥ (ψ - (t : ℂ) • φ) := fun t => by
    simp only [F, a, b, M, dotProduct, Matrix.mulVec, Pi.star_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hF_nonneg : ∀ t : ℝ, 0 ≤ F t := fun t => by
    rw [hF_eq t]
    exact ((Matrix.posSemidef_iff_dotProduct_mulVec).mp (hPSD (z₀ + t • u))).2 (ψ - (t : ℂ) • φ)
  have hF0 : F 0 = 0 := by
    rw [hF_eq 0]
    simpa using hzero
  have hre : 0 ≤ F''0.re := by
    have h1 := real_second_deriv_nonneg_of_min
      (g := fun t => (F t).re) (g' := fun t => (F' t).re) (g''₀ := F''0.re)
      (fun t => (Complex.le_def.mp (hF_nonneg t)).1)
      (by rw [hF0, Complex.zero_re])
      (fun t => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hF t))
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF')
    exact h1.2
  have him : F''0.im = 0 := by
    have hconst : (fun t : ℝ => (F t).im) = fun _ => (0 : ℝ) := by
      ext t
      exact (Complex.le_def.mp (hF_nonneg t)).2.symm
    have hF'im : (fun t : ℝ => (F' t).im) = fun _ => (0 : ℝ) := by
      ext t
      have h1 : HasDerivAt (fun s : ℝ => (F s).im) (F' t).im t :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hF t)
      rw [hconst] at h1
      exact h1.unique (hasDerivAt_const t (0 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ => (F' s).im) F''0.im (0 : ℝ) :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hF'
    rw [hF'im] at h2
    exact h2.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  have hT1 : T1 = star φ ⬝ᵥ (ρ z₀) *ᵥ φ := by
    simp only [T1, M, zero_smul, add_zero, dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring
  have hT2 : T2 = ∑ i : C, (u i : ℂ) * (star φ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) := by
    have h := sum_quad_weighted (star φ) ψ (fun i => (u i : ℂ)) (fun i => matrixPartial i ρ z₀)
    simpa only [T2, M', zero_smul, add_zero, Pi.star_apply] using h
  have hT3 : T3 = ∑ i : C, (u i : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ) := by
    have h := sum_quad_weighted (star ψ) φ (fun i => (u i : ℂ)) (fun i => matrixPartial i ρ z₀)
    simpa only [T3, M', zero_smul, add_zero, Pi.star_apply] using h
  have hT4 : T4 = ∑ i : C, ∑ j : C, (u i : ℂ) * (u j : ℂ) *
      (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ) := by
    have h := sum_quad_weighted2 (star ψ) ψ (fun i => (u i : ℂ))
      (fun i j => matrixPartial i (matrixPartial j ρ) z₀)
    simpa only [T4, M''0, Pi.star_apply] using h
  have hF''0_eq : ((2 : ℂ)⁻¹) * F''0 =
      star φ ⬝ᵥ (ρ z₀) *ᵥ φ -
      ∑ i : C, (u i : ℂ) * (star φ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) -
      ∑ i : C, (u i : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ) +
      ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, (u i : ℂ) * (u j : ℂ) *
        (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ) := by
    simp only [F''0, hT1, hT2, hT3, hT4]
    ring
  rw [← hF''0_eq, Complex.le_def]
  have h2inv : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
  rw [h2inv, Complex.zero_re, Complex.zero_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, him]
  exact ⟨by linarith, by ring⟩

private lemma dotProduct_single_single
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (i : m) (j : n) :
    star (Pi.single i (1 : ℂ) : m → ℂ) ⬝ᵥ M *ᵥ (Pi.single j (1 : ℂ) : n → ℂ) = M i j := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  have hrow : ∀ x : m, (∑ y : n, M x y * (Pi.single j (1 : ℂ) : n → ℂ) y) = M x j := fun x => by
    have : ∀ y : n, M x y * (Pi.single j (1 : ℂ) : n → ℂ) y = if y = j then M x j else 0 := fun y => by
      by_cases hy : y = j
      · subst hy; simp
      · simp [hy]
    simp_rw [this]
    simp
  simp_rw [hrow]
  have hcol : ∀ x : m, star ((Pi.single i (1 : ℂ) : m → ℂ) x) * M x j =
      if x = i then M i j else 0 := fun x => by
    by_cases hx : x = i
    · subst hx; simp
    · simp [hx]
  simp_rw [hcol]
  simp

private lemma hermitian_of_quad_im_eq_zero
    {n : Type*} [Fintype n] {M : Matrix n n ℂ}
    (h : ∀ w : n → ℂ, (star w ⬝ᵥ M *ᵥ w).im = 0) :
    M.IsHermitian := by
  classical
  ext i j
  simp only [Matrix.conjTranspose_apply, Complex.star_def]
  let ei : n → ℂ := Pi.single i 1
  let ej : n → ℂ := Pi.single j 1
  have h1 := h (ei + ej)
  have h2 := h (ei + Complex.I • ej)
  have hi := h ei
  have hj := h ej
  have hq1 : star (ei + ej) ⬝ᵥ M *ᵥ (ei + ej) = M i i + M i j + M j i + M j j := by
    rw [star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct]
    simp only [ei, ej, dotProduct_single_single]
    ring
  have hq2 : star (ei + Complex.I • ej) ⬝ᵥ M *ᵥ (ei + Complex.I • ej) =
      M i i + Complex.I * M i j - Complex.I * M j i + M j j := by
    have hs : star (ei + Complex.I • ej) = star ei + (-Complex.I) • star ej := by
      ext k
      simp [Pi.star_apply]
    rw [hs, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, add_dotProduct,
      dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_dotProduct]
    simp only [ei, ej, dotProduct_single_single, smul_eq_mul]
    have hI2 : Complex.I * (-Complex.I * M j j) = M j j := by
      calc Complex.I * (-Complex.I * M j j) = (-(Complex.I * Complex.I)) * M j j := by ring
        _ = M j j := by rw [Complex.I_mul_I]; ring
    rw [hI2]
    ring
  rw [dotProduct_single_single] at hi hj
  rw [hq1] at h1
  rw [hq2] at h2
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_add] at h1 h2
  apply Complex.ext
  · simp only [Complex.conj_re]
    linarith
  · simp only [Complex.conj_im]
    linarith

private lemma isHermitian_inv_of_isHermitian
    {n : Type*} [Fintype n] [DecidableEq n] {M Minv : Matrix n n ℂ}
    (hM : M.IsHermitian) (hinv : M * Minv = 1) :
    Minv.IsHermitian := by
  have hleft : Minv * M = 1 := mul_eq_one_comm.mp hinv
  change Minvᴴ = Minv
  calc Minvᴴ = Minvᴴ * 1 := (Matrix.mul_one Minvᴴ).symm
    _ = Minvᴴ * (M * Minv) := by rw [hinv]
    _ = Minvᴴ * (Mᴴ * Minv) := by rw [hM.eq]
    _ = (Minvᴴ * Mᴴ) * Minv := (Matrix.mul_assoc _ _ _).symm
    _ = (M * Minv)ᴴ * Minv := by rw [← Matrix.conjTranspose_mul]
    _ = (1 : Matrix n n ℂ)ᴴ * Minv := by rw [hinv]
    _ = Minv := by rw [Matrix.conjTranspose_one, Matrix.one_mul]

private lemma star_dotProduct_symm
    {m : Type*} [Fintype m] (x y : m → ℂ) :
    star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma dotProduct_vecMulVec_mulVec
    {m : Type*} [Fintype m] (u x y v : m → ℂ) :
    star u ⬝ᵥ (Matrix.vecMulVec x (star y)) *ᵥ v =
      (star u ⬝ᵥ x) * star (star v ⬝ᵥ y) := by
  rw [star_dotProduct_symm]
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun c _ => by ring

private lemma dotProduct_conjTranspose_mulVec
    {m n : Type*} [Fintype m] [Fintype n] (ψ : m → ℂ) (X : Matrix m n ℂ) (φ : n → ℂ) :
    star (Xᴴ *ᵥ ψ) ⬝ᵥ φ = star ψ ⬝ᵥ X *ᵥ φ := by
  simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private lemma dotProduct_mul_mulVec_eq
    {m : Type*} [Fintype m] (ψ : m → ℂ) (X M : Matrix m m ℂ) (φ : m → ℂ) :
    star ψ ⬝ᵥ (X * M) *ᵥ φ = star (Xᴴ *ᵥ ψ) ⬝ᵥ M *ᵥ φ := by
  have h1 : star (Xᴴ *ᵥ ψ) = star ψ ᵥ* X := by
    ext j
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h1, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]

private lemma affine_rankOne_ccp_ineq
    {Q C A : Type} [Fintype Q] [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A)
    (hCP : G.IsConditionallyCompletelyPositive)
    (k : ℕ) (ψ φ₀ : Q × Fin k → ℂ) (φ₁ : C → (Q × Fin k → ℂ))
    (h0 : star ψ ⬝ᵥ φ₀ = 0) :
    let Lk : A → Matrix (Q × Fin k) (Q × Fin k) ℂ := fun α => liftToAncilla k (G.L α)
    0 ≤ ∑ α : A, ∑ β : A, G.D0 α β * (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ Lk β *ᵥ φ₀) -
      ((2 : ℂ)⁻¹) * ∑ i : C, ∑ α : A,
        (star (G.D1 i α) * (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ φ₁ i) +
          G.D1 i α * (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ Lk α *ᵥ φ₀)) +
      ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
        ((star ψ ⬝ᵥ φ₁ j) * star (star ψ ⬝ᵥ φ₁ i) +
          (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ φ₁ j)) := by
  let Φ : (C → ℝ) → (Q × Fin k → ℂ) := fun z => φ₀ + ∑ i : C, (z i : ℂ) • φ₁ i
  let ρ : (C → ℝ) → Matrix (Q × Fin k) (Q × Fin k) ℂ := fun z =>
    Matrix.vecMulVec (Φ z) (star (Φ z))
  let Lmap : (Q × Fin k) → ((C → ℝ) →L[ℝ] ℂ) := fun r =>
    ∑ i : C, (ContinuousLinearMap.proj (R := ℝ) i).smulRight (φ₁ i r)
  have hΦ_eval : ∀ r z, Φ z r = φ₀ r + Lmap r z := fun r z => by
    simp [Φ, Lmap, sum_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      Complex.real_smul]
  have hLmap_single : ∀ r i, Lmap r (Pi.single i (1 : ℝ)) = φ₁ i r := fun r i => by
    simp only [Lmap, sum_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.proj_apply]
    have hterm : ∀ j : C, (Pi.single i (1 : ℝ) : C → ℝ) j • φ₁ j r =
        if j = i then φ₁ i r else 0 := fun j => by
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simp_rw [hterm]
    simp
  have hΦ_fderiv : ∀ r z, HasFDerivAt (fun w => Φ w r) (Lmap r) z := fun r z => by
    have heq : (fun w : C → ℝ => Φ w r) = fun w => φ₀ r + Lmap r w := funext (hΦ_eval r)
    rw [heq]
    have h1 := (hasFDerivAt_const (φ₀ r) z).fun_add (Lmap r).hasFDerivAt
    simpa only [zero_add] using h1
  have hΦstar_fderiv : ∀ c z,
      HasFDerivAt (fun w => star (Φ w c))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (Lmap c)) z := fun c z => by
    have h1 : (fun w => star (Φ w c)) = (fun x : ℂ => Complex.conjCLE x) ∘ (fun w => Φ w c) := rfl
    rw [h1]
    exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp z (hΦ_fderiv c z)
  have hΦ_cd : ∀ r, ContDiff ℝ 2 (fun w => Φ w r) := fun r => by
    have heq : (fun w : C → ℝ => Φ w r) = fun w => φ₀ r + Lmap r w := funext (hΦ_eval r)
    rw [heq]
    exact contDiff_const.add (Lmap r).contDiff
  have hC2 : ∀ r c, ContDiff ℝ 2 (fun z => ρ z r c) := fun r c => by
    have heq : (fun z => ρ z r c) = fun z => Φ z r * star (Φ z c) := rfl
    rw [heq]
    exact (hΦ_cd r).mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hΦ_cd c))
  have hPSD : ∀ z, (ρ z).PosSemidef := fun z => Matrix.PosSemidef.outer_self_conj (Φ z)
  have hΦ0 : Φ 0 = φ₀ := by
    ext r
    simp [Φ]
  have hρ0_zero : star ψ ⬝ᵥ (ρ 0) *ᵥ ψ = 0 := by
    simp only [ρ, hΦ0, dotProduct_vecMulVec_mulVec, h0, zero_mul]
  have hpart1 : ∀ j z r c,
      matrixPartial j ρ z r c = φ₁ j r * star (Φ z c) + Φ z r * star (φ₁ j c) := fun j z r c => by
    have hmul : HasFDerivAt (fun w => Φ w r * star (Φ w c))
        (Φ z r • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (Lmap c)) +
          star (Φ z c) • Lmap r) z := (hΦ_fderiv r z).mul (hΦstar_fderiv c z)
    have hfd := hmul.fderiv
    simp only [matrixPartial, Matrix.of_apply, ρ, Matrix.vecMulVec_apply, Pi.star_apply]
    rw [hfd]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hLmap_single, smul_eq_mul, Complex.conjCLE_apply,
      Complex.star_def]
    ring
  have hpart1_mat0 : ∀ j,
      matrixPartial j ρ 0 =
        Matrix.vecMulVec (φ₁ j) (star φ₀) + Matrix.vecMulVec φ₀ (star (φ₁ j)) := fun j => by
    ext r c
    simp only [hpart1 j 0 r c, hΦ0, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  have hpart2_mat0 : ∀ i j,
      matrixPartial i (matrixPartial j ρ) 0 =
        Matrix.vecMulVec (φ₁ j) (star (φ₁ i)) + Matrix.vecMulVec (φ₁ i) (star (φ₁ j)) := fun i j => by
    ext r c
    have heq : (fun w => matrixPartial j ρ w r c) =
        fun w => φ₁ j r * star (Φ w c) + Φ w r * star (φ₁ j c) := funext fun w => hpart1 j w r c
    have hf1 : HasFDerivAt (fun w => φ₁ j r * star (Φ w c))
        (φ₁ j r • ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (Lmap c))) (0 : C → ℝ) :=
      (hΦstar_fderiv c 0).const_mul (φ₁ j r)
    have hf2 : HasFDerivAt (fun w => Φ w r * star (φ₁ j c))
        (star (φ₁ j c) • Lmap r) (0 : C → ℝ) :=
      (hΦ_fderiv r 0).mul_const (star (φ₁ j c))
    have hadd := hf1.fun_add hf2
    change fderiv ℝ (fun w => matrixPartial j ρ w r c) 0 (Pi.single i (1 : ℝ)) = _
    rw [heq, hadd.fderiv]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hLmap_single, smul_eq_mul, Complex.conjCLE_apply,
      Complex.star_def, Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    ring
  have hineq := hCP k ρ 0 ψ hC2 hPSD hρ0_zero
  have hkill := psd_dotProduct_eq_zero_imp_mulVec_eq_zero (hPSD 0) hρ0_zero
  let Hk := liftToAncilla k G.H
  let Lk : A → Matrix (Q × Fin k) (Q × Fin k) ℂ := fun α => liftToAncilla k (G.L α)
  have hH_zero1 : star ψ ⬝ᵥ (Hk * ρ 0) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, hkill.1, Matrix.mulVec_zero, dotProduct_zero]
  have hH_zero2 : star ψ ⬝ᵥ (ρ 0 * Hk) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hkill.2, zero_dotProduct]
  have hanti_zero1 : ∀ α β : A, star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ 0) *ᵥ ψ = 0 := fun α β => by
    rw [← Matrix.mulVec_mulVec, hkill.1, Matrix.mulVec_zero, dotProduct_zero]
  have hanti_zero2 : ∀ α β : A, star ψ ⬝ᵥ (ρ 0 * (Lk β)ᴴ * Lk α) *ᵥ ψ = 0 := fun α β => by
    rw [Matrix.mul_assoc (ρ 0), ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hkill.2,
      zero_dotProduct]
  have hdrift_zero : ∀ i : C, star ψ ⬝ᵥ (matrixPartial i ρ 0) *ᵥ ψ = 0 := fun i => by
    rw [hpart1_mat0 i, Matrix.add_mulVec, dotProduct_add, dotProduct_vecMulVec_mulVec,
      dotProduct_vecMulVec_mulVec, h0, star_zero, mul_zero, zero_mul, add_zero]
  have hD0_term : ∀ α β : A,
      star ψ ⬝ᵥ (Lk α * ρ 0 * (Lk β)ᴴ) *ᵥ ψ =
        (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ Lk β *ᵥ φ₀) := fun α β => by
    rw [Matrix.mul_assoc, dotProduct_mul_mulVec_eq, ← Matrix.mulVec_mulVec]
    simp only [ρ, hΦ0, dotProduct_vecMulVec_mulVec, dotProduct_conjTranspose_mulVec]
  have hD1_term1 : ∀ i α,
      star ψ ⬝ᵥ (Lk α * matrixPartial i ρ 0) *ᵥ ψ =
        (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ φ₁ i) := fun i α => by
    rw [hpart1_mat0 i, dotProduct_mul_mulVec_eq, Matrix.add_mulVec, dotProduct_add,
      dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec, h0, star_zero, mul_zero, zero_add,
      dotProduct_conjTranspose_mulVec]
  have hD1_term2 : ∀ i α,
      star ψ ⬝ᵥ (matrixPartial i ρ 0 * (Lk α)ᴴ) *ᵥ ψ =
        (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ Lk α *ᵥ φ₀) := fun i α => by
    rw [hpart1_mat0 i, ← Matrix.mulVec_mulVec, Matrix.add_mulVec, dotProduct_add,
      dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec, h0, zero_mul, add_zero,
      dotProduct_conjTranspose_mulVec]
  have hD2_term : ∀ i j,
      star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) 0) *ᵥ ψ =
        (star ψ ⬝ᵥ φ₁ j) * star (star ψ ⬝ᵥ φ₁ i) +
          (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ φ₁ j) := fun i j => by
    rw [hpart2_mat0 i j, Matrix.add_mulVec, dotProduct_add,
      dotProduct_vecMulVec_mulVec, dotProduct_vecMulVec_mulVec]
  have heval : star ψ ⬝ᵥ (G.applyTensor k ρ 0) *ᵥ ψ =
      ∑ α : A, ∑ β : A, G.D0 α β * (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ Lk β *ᵥ φ₀) -
      ((2 : ℂ)⁻¹) * ∑ i : C, ∑ α : A,
        (star (G.D1 i α) * (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ φ₁ i) +
          G.D1 i α * (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ Lk α *ᵥ φ₀)) +
      ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
        ((star ψ ⬝ᵥ φ₁ j) * star (star ψ ⬝ᵥ φ₁ i) +
          (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ φ₁ j)) := by
    simp only [ContinuousCQGenerator.applyTensor, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_sum, smul_eq_mul]
    change (-Complex.I) * (star ψ ⬝ᵥ (Hk * ρ 0) *ᵥ ψ - star ψ ⬝ᵥ (ρ 0 * Hk) *ᵥ ψ) +
      (∑ α : A, ∑ β : A, G.D0 α β *
        (star ψ ⬝ᵥ (Lk α * ρ 0 * (Lk β)ᴴ) *ᵥ ψ -
          (2 : ℂ)⁻¹ * (star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ 0) *ᵥ ψ +
            star ψ ⬝ᵥ (ρ 0 * (Lk β)ᴴ * Lk α) *ᵥ ψ))) -
      (∑ i : C, ((G.v i : ℝ) : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ 0) *ᵥ ψ)) -
      (2 : ℂ)⁻¹ * (∑ i : C, ∑ α : A,
        (star (G.D1 i α) * (star ψ ⬝ᵥ (Lk α * matrixPartial i ρ 0) *ᵥ ψ) +
          G.D1 i α * (star ψ ⬝ᵥ (matrixPartial i ρ 0 * (Lk α)ᴴ) *ᵥ ψ))) +
      (2 : ℂ)⁻¹ * (∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
        (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) 0) *ᵥ ψ)) = _
    rw [hH_zero1, hH_zero2, sub_self, mul_zero, zero_add]
    have hD0_sum :
        (∑ α : A, ∑ β : A, G.D0 α β *
          (star ψ ⬝ᵥ (Lk α * ρ 0 * (Lk β)ᴴ) *ᵥ ψ -
            (2 : ℂ)⁻¹ * (star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ 0) *ᵥ ψ +
              star ψ ⬝ᵥ (ρ 0 * (Lk β)ᴴ * Lk α) *ᵥ ψ))) =
        ∑ α : A, ∑ β : A, G.D0 α β * (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ Lk β *ᵥ φ₀) := by
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hD0_term α β, hanti_zero1 α β, hanti_zero2 α β, add_zero, mul_zero, sub_zero, mul_assoc]
    have hv_sum : (∑ i : C, ((G.v i : ℝ) : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ 0) *ᵥ ψ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hdrift_zero i, mul_zero]
    have hD1_sum :
        (∑ i : C, ∑ α : A,
          (star (G.D1 i α) * (star ψ ⬝ᵥ (Lk α * matrixPartial i ρ 0) *ᵥ ψ) +
            G.D1 i α * (star ψ ⬝ᵥ (matrixPartial i ρ 0 * (Lk α)ᴴ) *ᵥ ψ))) =
        ∑ i : C, ∑ α : A,
          (star (G.D1 i α) * (star ψ ⬝ᵥ Lk α *ᵥ φ₀) * star (star ψ ⬝ᵥ φ₁ i) +
            G.D1 i α * (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ Lk α *ᵥ φ₀)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
      rw [hD1_term1 i α, hD1_term2 i α, mul_assoc, mul_assoc]
    have hD2_sum :
        (∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
          (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) 0) *ᵥ ψ)) =
        ∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
          ((star ψ ⬝ᵥ φ₁ j) * star (star ψ ⬝ᵥ φ₁ i) +
            (star ψ ⬝ᵥ φ₁ i) * star (star ψ ⬝ᵥ φ₁ j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hD2_term i j]
    rw [hD0_sum, hv_sum, sub_zero, hD1_sum, hD2_sum]
  dsimp only
  rw [← heval]
  exact hineq

private lemma psd_block_real_top_left_decomp
    {C A : Type} [Fintype C] [Finite A]
    {D2 : Matrix C C ℝ} {B : Matrix C A ℂ} {D0 : Matrix A A ℂ}
    (hBlock : (Matrix.fromBlocks (D2.map Complex.ofReal) B Bᴴ D0).PosSemidef) :
    ∃ (u : C → (C → ℝ)) (c : C → (A → ℂ)) (R : Matrix A A ℂ),
      R.PosSemidef ∧
      (∀ i j : C, ((D2 i j : ℝ) : ℂ) = ∑ k : C, (u k i : ℂ) * (u k j : ℂ)) ∧
      (∀ (i : C) (α : A), B i α = ∑ k : C, (u k i : ℂ) * star (c k α)) ∧
      (∀ α β : A, D0 α β = R α β + ∑ k : C, c k α * star (c k β)) := by
  classical
  have : Fintype A := Fintype.ofFinite A
  have hD2C_psd : (D2.map Complex.ofReal).PosSemidef := by
    have hsub := hBlock.submatrix (Sum.inl : C → C ⊕ A)
    have heq : (Matrix.fromBlocks (D2.map Complex.ofReal) B Bᴴ D0).submatrix Sum.inl Sum.inl =
        D2.map Complex.ofReal := by
      ext i j; rfl
    rwa [heq] at hsub
  have hD0_psd : D0.PosSemidef := by
    have hsub := hBlock.submatrix (Sum.inr : A → C ⊕ A)
    have heq : (Matrix.fromBlocks (D2.map Complex.ofReal) B Bᴴ D0).submatrix Sum.inr Sum.inr =
        D0 := by
      ext α β; rfl
    rwa [heq] at hsub
  have hD2H : D2.IsHermitian := by
    ext i j
    have h := congrFun₂ hD2C_psd.isHermitian.eq i j
    simp only [Matrix.conjTranspose_apply, Matrix.map_apply, Complex.star_def,
      Complex.conj_ofReal] at h
    exact Complex.ofReal_injective h
  have hD2_psd : D2.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hD2H, fun x => ?_⟩
    have hq := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hD2C_psd).2 (fun i => (x i : ℂ))
    have heq : star (fun i : C => (x i : ℂ)) ⬝ᵥ (D2.map Complex.ofReal) *ᵥ (fun i : C => (x i : ℂ)) =
        ((star x ⬝ᵥ D2 *ᵥ x : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.map_apply, Pi.star_apply, star_trivial,
        Complex.star_def, Complex.conj_ofReal, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [heq] at hq
    simpa [Complex.le_def] using hq
  let U : Matrix C C ℝ := (hD2H.eigenvectorUnitary : Matrix C C ℝ)
  let lam : C → ℝ := hD2H.eigenvalues
  have hlam : ∀ k : C, 0 ≤ lam k := hD2_psd.eigenvalues_nonneg
  have hD2_spec : ∀ i j : C, D2 i j = ∑ k : C, lam k * U i k * U j k := fun i j => by
    have hs := hD2H.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hij := congrFun₂ hs i j
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Function.comp_apply, RCLike.ofReal_real_eq_id,
      id_eq, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hij
    rw [hij]
    refine Finset.sum_congr rfl fun k _ => by ring
  have hU_row : ∀ i j : C, (∑ k : C, U i k * U j k) = if i = j then 1 else 0 := fun i j => by
    have h := congrFun₂ (Unitary.coe_mul_star_self hD2H.eigenvectorUnitary) i j
    simpa only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] using h
  have hU_col : ∀ k l : C, (∑ i : C, U i k * U i l) = if k = l then 1 else 0 := fun k l => by
    have h := congrFun₂ (Unitary.coe_star_mul_self hD2H.eigenvectorUnitary) k l
    simpa only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, star_trivial, Matrix.one_apply] using h
  have hD2_eig : ∀ k : C,
      (D2.map Complex.ofReal) *ᵥ (fun i => (U i k : ℂ)) =
        ((lam k : ℝ) : ℂ) • (fun i => (U i k : ℂ)) := fun k => by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : ∀ j : C, ((D2 i j : ℝ) : ℂ) * (U j k : ℂ) =
        ∑ l : C, ((lam l : ℝ) : ℂ) * (U i l : ℂ) * ((U j l : ℂ) * (U j k : ℂ)) := fun j => by
      rw [hD2_spec i j, Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Complex.ofReal_mul]
      ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have h2 : ∀ l : C,
        (∑ j : C, ((lam l : ℝ) : ℂ) * (U i l : ℂ) * ((U j l : ℂ) * (U j k : ℂ))) =
        if l = k then ((lam k : ℝ) : ℂ) * (U i k : ℂ) else 0 := fun l => by
      rw [← Finset.mul_sum]
      have hcol : (∑ j : C, (U j l : ℂ) * (U j k : ℂ)) = if l = k then 1 else 0 := by
        have hc := congrArg Complex.ofReal (hU_col l k)
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero] at hc
        exact hc
      rw [hcol]
      by_cases hlk : l = k
      · subst hlk; simp
      · simp [hlk]
    simp_rw [h2]
    simp
  have hSwap : (Matrix.fromBlocks D0 Bᴴ B (D2.map Complex.ofReal)).PosSemidef := by
    have hsub := hBlock.submatrix (Sum.swap : A ⊕ C → C ⊕ A)
    have heq : (Matrix.fromBlocks (D2.map Complex.ofReal) B Bᴴ D0).submatrix Sum.swap Sum.swap =
        Matrix.fromBlocks D0 Bᴴ B (D2.map Complex.ofReal) := by
      ext r c
      cases r <;> cases c <;> simp [Matrix.submatrix_apply]
    rwa [heq] at hsub
  have hker : ∀ k : C, lam k = 0 → Bᴴ *ᵥ (fun i => (U i k : ℂ)) = 0 := fun k hk => by
    have hzero : (D2.map Complex.ofReal) *ᵥ (fun i => (U i k : ℂ)) = 0 := by
      rw [hD2_eig k, hk, Complex.ofReal_zero, zero_smul]
    exact PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff.block_psd_no_backreaction_without_decoherence
      (B := Bᴴ) (by simpa [Matrix.conjTranspose_conjTranspose] using hSwap) hzero
  let u : C → (C → ℝ) := fun k i => Real.sqrt (lam k) * U i k
  let c : C → (A → ℂ) := fun k α =>
    if lam k = 0 then 0
    else (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * (Bᴴ *ᵥ (fun i => (U i k : ℂ))) α
  let R₀ : Matrix A A ℂ := Matrix.of fun α β => ∑ k : C, c k α * star (c k β)
  let R : Matrix A A ℂ := D0 - R₀
  have hu_eq : ∀ i j : C, ((D2 i j : ℝ) : ℂ) = ∑ k : C, (u k i : ℂ) * (u k j : ℂ) := fun i j => by
    rw [hD2_spec i j, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [u, Complex.ofReal_mul]
    have hsq : ((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ) = ((lam k : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hlam k)]
    calc ((lam k : ℝ) : ℂ) * (U i k : ℂ) * (U j k : ℂ)
        = (((Real.sqrt (lam k) : ℝ) : ℂ) * ((Real.sqrt (lam k) : ℝ) : ℂ)) * (U i k : ℂ) * (U j k : ℂ) := by rw [hsq]
      _ = ((Real.sqrt (lam k) : ℝ) : ℂ) * (U i k : ℂ) * (((Real.sqrt (lam k) : ℝ) : ℂ) * (U j k : ℂ)) := by ring
  have hB_eq : ∀ (i : C) (α : A), B i α = ∑ k : C, (u k i : ℂ) * star (c k α) := fun i α => by
    have hterm : ∀ k : C,
        (u k i : ℂ) * star (c k α) = (U i k : ℂ) * (∑ j : C, (U j k : ℂ) * B j α) := fun k => by
      by_cases hk : lam k = 0
      · have hbk : (Bᴴ *ᵥ (fun j => (U j k : ℂ))) α = 0 := congrFun (hker k hk) α
        have hsum0 : (∑ j : C, (U j k : ℂ) * B j α) = 0 := by
          have hs := congrArg star hbk
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
            Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal, star_zero] at hs
          simpa only [mul_comm] using hs
        simp [u, c, hk, hsum0]
      · have hsq_pos : 0 < Real.sqrt (lam k) :=
          Real.sqrt_pos.mpr (lt_of_le_of_ne (hlam k) (Ne.symm hk))
        have hcancel : ((Real.sqrt (lam k) : ℝ) : ℂ) * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) = 1 := by
          rw [← Complex.ofReal_mul, mul_inv_cancel₀ hsq_pos.ne', Complex.ofReal_one]
        have hst : star ((Bᴴ *ᵥ (fun j => (U j k : ℂ))) α) = ∑ j : C, (U j k : ℂ) * B j α := by
          simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
            Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal]
          refine Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [u, c, hk, ite_false, Complex.ofReal_mul, star_mul', Complex.star_def,
          Complex.conj_ofReal]
        rw [show (starRingEnd ℂ) ((Bᴴ *ᵥ fun j => (U j k : ℂ)) α) =
            star ((Bᴴ *ᵥ fun j => (U j k : ℂ)) α) from rfl, hst]
        calc ((Real.sqrt (lam k) : ℝ) : ℂ) * (U i k : ℂ) *
            ((((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * ∑ j : C, (U j k : ℂ) * B j α)
            = (((Real.sqrt (lam k) : ℝ) : ℂ) * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) *
              ((U i k : ℂ) * ∑ j : C, (U j k : ℂ) * B j α) := by ring
          _ = (U i k : ℂ) * ∑ j : C, (U j k : ℂ) * B j α := by rw [hcancel, one_mul]
    simp_rw [hterm]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∀ j : C, (∑ k : C, (U i k : ℂ) * ((U j k : ℂ) * B j α)) =
        if i = j then B j α else 0 := fun j => by
      have hfac : (∑ k : C, (U i k : ℂ) * ((U j k : ℂ) * B j α)) =
          (∑ k : C, (U i k : ℂ) * (U j k : ℂ)) * B j α := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hfac]
      have hrow : (∑ k : C, (U i k : ℂ) * (U j k : ℂ)) = if i = j then 1 else 0 := by
        have hr := congrArg Complex.ofReal (hU_row i j)
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
          Complex.ofReal_one, Complex.ofReal_zero] at hr
        exact hr
      rw [hrow]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    simp_rw [h2]
    simp
  have hR_psd : R.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · change (D0 - R₀)ᴴ = D0 - R₀
      rw [Matrix.conjTranspose_sub, hD0_psd.isHermitian.eq]
      congr 1
      ext α β
      simp only [Matrix.conjTranspose_apply, R₀, Matrix.of_apply, star_sum, star_mul', star_star]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    · intro y
      let a : C → ℂ := fun k => ∑ j : C, (U j k : ℂ) * (B *ᵥ y) j
      let x : C → ℂ := fun i =>
        - ∑ k : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k * (U i k : ℂ)
      have ha_zero : ∀ k : C, lam k = 0 → a k = 0 := fun k hk => by
        have h1 : a k = star (Bᴴ *ᵥ (fun j => (U j k : ℂ))) ⬝ᵥ y := by
          simp only [a, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
            star_sum, star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => by ring
        rw [h1, hker k hk]
        simp
      have hD2x : (D2.map Complex.ofReal) *ᵥ x = -(B *ᵥ y) := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, x, Pi.neg_apply, mul_neg,
          Finset.sum_neg_distrib]
        congr 1
        have h1 : ∀ j : C, ((D2 i j : ℝ) : ℂ) *
            (∑ k : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k * (U j k : ℂ)) =
            ∑ k : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k *
              (((D2 i j : ℝ) : ℂ) * (U j k : ℂ)) := fun j => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => by ring
        simp_rw [h1]
        rw [Finset.sum_comm]
        have h2 : ∀ k : C,
            (∑ j : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k *
              (((D2 i j : ℝ) : ℂ) * (U j k : ℂ))) = a k * (U i k : ℂ) := fun k => by
          rw [← Finset.mul_sum]
          have heig := congrFun (hD2_eig k) i
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at heig
          rw [heig]
          by_cases hk : lam k = 0
          · simp [hk, ha_zero k hk]
          · simp only [hk, ite_false]
            have hinv : (((lam k)⁻¹ : ℝ) : ℂ) * ((lam k : ℝ) : ℂ) = 1 := by
              rw [← Complex.ofReal_mul, inv_mul_cancel₀ hk, Complex.ofReal_one]
            calc (((lam k)⁻¹ : ℝ) : ℂ) * a k * (((lam k : ℝ) : ℂ) * (U i k : ℂ))
                = ((((lam k)⁻¹ : ℝ) : ℂ) * ((lam k : ℝ) : ℂ)) * (a k * (U i k : ℂ)) := by ring
              _ = a k * (U i k : ℂ) := by rw [hinv, one_mul]
        simp_rw [h2]
        simp only [a, Finset.sum_mul]
        rw [Finset.sum_comm]
        have h3 : ∀ j : C, (∑ k : C, (U j k : ℂ) * (B *ᵥ y) j * (U i k : ℂ)) =
            if j = i then (B *ᵥ y) j else 0 := fun j => by
          have hfac : (∑ k : C, (U j k : ℂ) * (B *ᵥ y) j * (U i k : ℂ)) =
              (∑ k : C, (U j k : ℂ) * (U i k : ℂ)) * (B *ᵥ y) j := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [hfac]
          have hrow : (∑ k : C, (U j k : ℂ) * (U i k : ℂ)) = if j = i then 1 else 0 := by
            have hr := congrArg Complex.ofReal (hU_row j i)
            simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
              Complex.ofReal_one, Complex.ofReal_zero] at hr
            exact hr
          rw [hrow]
          by_cases hji : j = i
          · subst hji; simp
          · simp [hji]
        simp_rw [h3]
        simp
        rfl
      have hBhyx : star y ⬝ᵥ Bᴴ *ᵥ x = -(star y ⬝ᵥ R₀ *ᵥ y) := by
        have h1 : star y ⬝ᵥ Bᴴ *ᵥ x = star (B *ᵥ y) ⬝ᵥ x := by
          have h := dotProduct_conjTranspose_mulVec y Bᴴ x
          rw [Matrix.conjTranspose_conjTranspose] at h
          exact h.symm
        rw [h1]
        have h2 : star (B *ᵥ y) ⬝ᵥ x =
            - ∑ k : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k * star (a k) := by
          simp only [dotProduct, x, Pi.star_apply, mul_neg, Finset.sum_neg_distrib]
          congr 1
          have hdist : (∑ i : C, star ((B *ᵥ y) i) *
              ∑ k : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k * (U i k : ℂ)) =
              ∑ i : C, ∑ k : C, star ((B *ᵥ y) i) *
                ((if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k * (U i k : ℂ)) :=
            Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
          rw [hdist, Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hst : star (a k) = ∑ i : C, star ((B *ᵥ y) i) * (U i k : ℂ) := by
            simp only [a, star_sum, star_mul', Complex.star_def, Complex.conj_ofReal]
            refine Finset.sum_congr rfl fun i _ => mul_comm _ _
          rw [hst]
          conv_rhs => rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        have h3 : star y ⬝ᵥ R₀ *ᵥ y =
            ∑ k : C, (if lam k = 0 then (0 : ℂ) else (((lam k)⁻¹ : ℝ) : ℂ)) * a k * star (a k) := by
          simp only [dotProduct, Matrix.mulVec, R₀, Matrix.of_apply, Pi.star_apply, Finset.mul_sum,
            Finset.sum_mul]
          have hswap : (∑ α : A, ∑ β : A, ∑ k : C, star (y α) * (c k α * star (c k β) * y β)) =
              ∑ k : C, (∑ α : A, star (y α) * c k α) * (∑ β : A, star (c k β) * y β) := by
            have hs1 : ∀ α : A,
                (∑ β : A, ∑ k : C, star (y α) * (c k α * star (c k β) * y β)) =
                ∑ k : C, ∑ β : A, star (y α) * (c k α * star (c k β) * y β) := fun _ => Finset.sum_comm
            simp_rw [hs1]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun β _ => by ring
          rw [hswap]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : lam k = 0
          · simp [c, hk]
          · simp only [c, hk, ite_false]
            have hsq : (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) =
                (((lam k)⁻¹ : ℝ) : ℂ) := by
              rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (hlam k)]
            have hsum_β : (∑ β : A, star ((((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) *
                (Bᴴ *ᵥ (fun i => (U i k : ℂ))) β) * y β) =
                (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * a k := by
              have h1 : (∑ β : A, star ((Bᴴ *ᵥ (fun i => (U i k : ℂ))) β) * y β) = a k := by
                simp only [a, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
                  star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
                  Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun i _ => by ring
              rw [← h1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun β _ => ?_
              simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
              ring
            have hsum_α : (∑ α : A, star (y α) * ((((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) *
                (Bᴴ *ᵥ (fun i => (U i k : ℂ))) α)) =
                (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * star (a k) := by
              have h1 : (∑ α : A, star (y α) * (Bᴴ *ᵥ (fun i => (U i k : ℂ))) α) = star (a k) := by
                have hs := congrArg star (by
                  simp only [a, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum,
                    star_mul', Complex.star_def, starRingEnd_self_apply, Complex.conj_ofReal,
                    Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun i _ => by ring :
                  (∑ α : A, star ((Bᴴ *ᵥ (fun i => (U i k : ℂ))) α) * y α) = a k)
                simp only [star_sum, star_mul', star_star] at hs
                rw [← hs]
                refine Finset.sum_congr rfl fun α _ => mul_comm _ _
              rw [← h1, Finset.mul_sum]
              refine Finset.sum_congr rfl fun α _ => by ring
            rw [hsum_α, hsum_β]
            calc (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * star (a k) *
                ((((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * a k)
                = ((((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ) * (((Real.sqrt (lam k))⁻¹ : ℝ) : ℂ)) *
                  a k * star (a k) := by ring
              _ = (((lam k)⁻¹ : ℝ) : ℂ) * a k * star (a k) := by rw [hsq]
        rw [h2, h3]
      let z : C ⊕ A → ℂ := Sum.elim x y
      have hz := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hBlock).2 z
      have hstar_z : star z = Sum.elim (star x) (star y) := by
        ext p; cases p <;> rfl
      have hcalc : star z ⬝ᵥ (Matrix.fromBlocks (D2.map Complex.ofReal) B Bᴴ D0) *ᵥ z =
          star y ⬝ᵥ R *ᵥ y := by
        have hzl : z ∘ Sum.inl = x := rfl
        have hzr : z ∘ Sum.inr = y := rfl
        rw [hstar_z, Matrix.fromBlocks_mulVec, hzl, hzr]
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
        change star x ⬝ᵥ ((D2.map Complex.ofReal) *ᵥ x + B *ᵥ y) +
            star y ⬝ᵥ (Bᴴ *ᵥ x + D0 *ᵥ y) = star y ⬝ᵥ (D0 - R₀) *ᵥ y
        rw [hD2x, neg_add_cancel, dotProduct_zero, zero_add, dotProduct_add, hBhyx,
          Matrix.sub_mulVec, dotProduct_sub]
        ring
      rw [← hcalc]
      exact hz
  refine ⟨u, c, R, hR_psd, hu_eq, hB_eq, fun α β => ?_⟩
  simp [R, R₀]

private lemma psd_bilinear_sum_nonneg
    {A m : Type} [Fintype A] [Fintype m]
    {R : Matrix A A ℂ} (hR : R.PosSemidef)
    {M : Matrix m m ℂ} (hM : M.PosSemidef)
    (v : A → (m → ℂ)) :
    0 ≤ ∑ α : A, ∑ β : A, R α β * (star (v α) ⬝ᵥ M *ᵥ v β) := by
  classical
  have hRH := hR.isHermitian
  let U : Matrix A A ℂ := (hRH.eigenvectorUnitary : Matrix A A ℂ)
  let lam : A → ℝ := hRH.eigenvalues
  have hlam : ∀ r : A, 0 ≤ lam r := hR.eigenvalues_nonneg
  have hR_spec : ∀ α β : A, R α β = ∑ r : A, ((lam r : ℝ) : ℂ) * U α r * star (U β r) := fun α β => by
    have hs := hRH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    have hαβ := congrFun₂ hs α β
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_apply, Function.comp_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at hαβ
    rw [hαβ]
    refine Finset.sum_congr rfl fun r _ => ?_
    dsimp only [U, lam]
    rw [show RCLike.ofReal (hRH.eigenvalues r) = ((hRH.eigenvalues r : ℝ) : ℂ) from rfl]
    ring
  let w : A → (m → ℂ) := fun r => ∑ β : A, star (U β r) • v β
  have hsum_eq :
      (∑ α : A, ∑ β : A, R α β * (star (v α) ⬝ᵥ M *ᵥ v β)) =
      ∑ r : A, ((lam r : ℝ) : ℂ) * (star (w r) ⬝ᵥ M *ᵥ w r) := by
    have hterm : ∀ r : A,
        star (w r) ⬝ᵥ M *ᵥ w r =
          ∑ α : A, ∑ β : A, U α r * star (U β r) * (star (v α) ⬝ᵥ M *ᵥ v β) := fun r => by
      have hsw : star (w r) = ∑ α : A, U α r • star (v α) := by
        ext i
        simp only [w, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum,
          star_mul', star_star]
      rw [hsw, Matrix.mulVec_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [dotProduct_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    simp_rw [hterm, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [hR_spec α β, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hsum_eq]
  refine Finset.sum_nonneg fun r _ => ?_
  have h1 : (0 : ℂ) ≤ ((lam r : ℝ) : ℂ) := by
    rw [Complex.le_def]
    exact ⟨by simpa using hlam r, by simp⟩
  have h2 : (0 : ℂ) ≤ star (w r) ⬝ᵥ M *ᵥ w r :=
    ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hM).2 (w r)
  exact mul_nonneg h1 h2

private lemma ccp_of_tradeoffBlock_posSemidef
    {Q C A : Type} [Fintype Q] [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A)
    (hPSD : G.tradeoffBlock.PosSemidef) :
    G.IsConditionallyCompletelyPositive := by
  obtain ⟨u, c, R, hR_psd, hu_eq, hB_eq, hD0_eq⟩ := psd_block_real_top_left_decomp hPSD
  intro k ρ z₀ ψ hC2 hρPSD hzero
  have hkill := psd_dotProduct_eq_zero_imp_mulVec_eq_zero (hρPSD z₀) hzero
  let Hk := liftToAncilla k G.H
  let Lk : A → Matrix (Q × Fin k) (Q × Fin k) ℂ := fun α => liftToAncilla k (G.L α)
  let v : A → (Q × Fin k → ℂ) := fun α => (Lk α)ᴴ *ᵥ ψ
  let φ : C → (Q × Fin k → ℂ) := fun r => ∑ α : A, star (c r α) • v α
  have hH_zero1 : star ψ ⬝ᵥ (Hk * ρ z₀) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, hkill.1, Matrix.mulVec_zero, dotProduct_zero]
  have hH_zero2 : star ψ ⬝ᵥ (ρ z₀ * Hk) *ᵥ ψ = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hkill.2, zero_dotProduct]
  have hanti_zero1 : ∀ α β : A, star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ z₀) *ᵥ ψ = 0 := fun α β => by
    rw [← Matrix.mulVec_mulVec, hkill.1, Matrix.mulVec_zero, dotProduct_zero]
  have hanti_zero2 : ∀ α β : A, star ψ ⬝ᵥ (ρ z₀ * (Lk β)ᴴ * Lk α) *ᵥ ψ = 0 := fun α β => by
    rw [Matrix.mul_assoc (ρ z₀), ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hkill.2,
      zero_dotProduct]
  have hdrift_zero : ∀ i : C, star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ = 0 := fun i =>
    complex_quad_first_partial_zero hC2 hρPSD hzero i
  have hD1_eq : ∀ (i : C) (α : A),
      ((2 : ℂ)⁻¹) * G.D1 i α = ∑ r : C, (u r i : ℂ) * star (c r α) := fun i α => by
    simpa [Matrix.smul_apply, smul_eq_mul] using hB_eq i α
  have hD1star_eq : ∀ (i : C) (α : A),
      ((2 : ℂ)⁻¹) * star (G.D1 i α) = ∑ r : C, (u r i : ℂ) * c r α := fun i α => by
    have hs := congrArg star (hD1_eq i α)
    have h2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
      rw [this, Complex.star_def, Complex.conj_ofReal]
    simp only [star_mul', h2, star_sum, Complex.star_def, starRingEnd_self_apply,
      Complex.conj_ofReal] at hs
    exact hs
  have hφ_quad : ∀ r : C,
      star (φ r) ⬝ᵥ (ρ z₀) *ᵥ φ r =
        ∑ α : A, ∑ β : A, c r α * star (c r β) * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β) := fun r => by
    have hsf : star (φ r) = ∑ α : A, c r α • star (v α) := by
      ext q
      simp only [φ, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum,
        star_mul', star_star]
    rw [hsf, Matrix.mulVec_sum, sum_dotProduct]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hφ_part1 : ∀ (r : C) (i : C),
      star (φ r) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ =
        ∑ α : A, c r α * (star (v α) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) := fun r i => by
    have hsf : star (φ r) = ∑ α : A, c r α • star (v α) := by
      ext q
      simp only [φ, Pi.star_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, star_sum,
        star_mul', star_star]
    rw [hsf, sum_dotProduct]
    refine Finset.sum_congr rfl fun α _ => by rw [smul_dotProduct, smul_eq_mul]
  have hφ_part2 : ∀ (r : C) (i : C),
      star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ r =
        ∑ α : A, star (c r α) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ v α) := fun r i => by
    rw [Matrix.mulVec_sum, dotProduct_sum]
    refine Finset.sum_congr rfl fun α _ => by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have hsplit : star ψ ⬝ᵥ (G.applyTensor k ρ z₀) *ᵥ ψ =
      (∑ α : A, ∑ β : A, R α β * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β)) +
      ∑ r : C, (star (φ r) ⬝ᵥ (ρ z₀) *ᵥ φ r -
        ∑ i : C, (u r i : ℂ) * (star (φ r) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) -
        ∑ i : C, (u r i : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ r) +
        ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, (u r i : ℂ) * (u r j : ℂ) *
          (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ)) := by
    simp only [ContinuousCQGenerator.applyTensor, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, Matrix.sum_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul,
      dotProduct_sum, smul_eq_mul]
    change (-Complex.I) * (star ψ ⬝ᵥ (Hk * ρ z₀) *ᵥ ψ - star ψ ⬝ᵥ (ρ z₀ * Hk) *ᵥ ψ) +
      (∑ α : A, ∑ β : A, G.D0 α β *
        (star ψ ⬝ᵥ (Lk α * ρ z₀ * (Lk β)ᴴ) *ᵥ ψ -
          (2 : ℂ)⁻¹ * (star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ z₀) *ᵥ ψ +
            star ψ ⬝ᵥ (ρ z₀ * (Lk β)ᴴ * Lk α) *ᵥ ψ))) -
      (∑ i : C, ((G.v i : ℝ) : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ)) -
      (2 : ℂ)⁻¹ * (∑ i : C, ∑ α : A,
        (star (G.D1 i α) * (star ψ ⬝ᵥ (Lk α * matrixPartial i ρ z₀) *ᵥ ψ) +
          G.D1 i α * (star ψ ⬝ᵥ (matrixPartial i ρ z₀ * (Lk α)ᴴ) *ᵥ ψ))) +
      (2 : ℂ)⁻¹ * (∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
        (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ)) = _
    rw [hH_zero1, hH_zero2, sub_self, mul_zero, zero_add]
    have hD0_lhs :
        (∑ α : A, ∑ β : A, G.D0 α β *
          (star ψ ⬝ᵥ (Lk α * ρ z₀ * (Lk β)ᴴ) *ᵥ ψ -
            (2 : ℂ)⁻¹ * (star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ z₀) *ᵥ ψ +
              star ψ ⬝ᵥ (ρ z₀ * (Lk β)ᴴ * Lk α) *ᵥ ψ))) =
        (∑ α : A, ∑ β : A, R α β * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β)) +
          ∑ r : C, star (φ r) ⬝ᵥ (ρ z₀) *ᵥ φ r := by
      have h1 : ∀ α β : A,
          G.D0 α β * (star ψ ⬝ᵥ (Lk α * ρ z₀ * (Lk β)ᴴ) *ᵥ ψ -
            (2 : ℂ)⁻¹ * (star ψ ⬝ᵥ ((Lk β)ᴴ * Lk α * ρ z₀) *ᵥ ψ +
              star ψ ⬝ᵥ (ρ z₀ * (Lk β)ᴴ * Lk α) *ᵥ ψ)) =
          R α β * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β) +
            ∑ r : C, c r α * star (c r β) * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β) := fun α β => by
        rw [hanti_zero1 α β, hanti_zero2 α β, add_zero, mul_zero, sub_zero, Matrix.mul_assoc,
          dotProduct_mul_mulVec_eq, ← Matrix.mulVec_mulVec, hD0_eq α β, add_mul, Finset.sum_mul]
      simp_rw [h1, Finset.sum_add_distrib]
      congr 1
      simp_rw [hφ_quad]
      have hswap : ∀ α : A,
          (∑ β : A, ∑ r : C, c r α * star (c r β) * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β)) =
          ∑ r : C, ∑ β : A, c r α * star (c r β) * (star (v α) ⬝ᵥ (ρ z₀) *ᵥ v β) := fun _ =>
        Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    have hv_lhs : (∑ i : C, ((G.v i : ℝ) : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ)) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hdrift_zero i, mul_zero]
    have hD1_lhs :
        ((2 : ℂ)⁻¹) * (∑ i : C, ∑ α : A,
          (star (G.D1 i α) * (star ψ ⬝ᵥ (Lk α * matrixPartial i ρ z₀) *ᵥ ψ) +
            G.D1 i α * (star ψ ⬝ᵥ (matrixPartial i ρ z₀ * (Lk α)ᴴ) *ᵥ ψ))) =
        (∑ r : C, ∑ i : C, (u r i : ℂ) * (star (φ r) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ)) +
        (∑ r : C, ∑ i : C, (u r i : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ r)) := by
      rw [Finset.mul_sum]
      have hsplit1 :
          (∑ i : C, (2 : ℂ)⁻¹ * ∑ α : A,
            (star (G.D1 i α) * (star ψ ⬝ᵥ (Lk α * matrixPartial i ρ z₀) *ᵥ ψ) +
              G.D1 i α * (star ψ ⬝ᵥ (matrixPartial i ρ z₀ * (Lk α)ᴴ) *ᵥ ψ))) =
          (∑ i : C, ∑ α : A, ((2 : ℂ)⁻¹ * star (G.D1 i α)) * (star (v α) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ)) +
          (∑ i : C, ∑ α : A, ((2 : ℂ)⁻¹ * G.D1 i α) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ v α)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [dotProduct_mul_mulVec_eq, ← Matrix.mulVec_mulVec]
        ring
      rw [hsplit1]
      congr 1
      · simp_rw [hD1star_eq, Finset.sum_mul]
        have hs : ∀ i : C,
            (∑ α : A, ∑ r : C, (u r i : ℂ) * c r α * (star (v α) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ)) =
            ∑ r : C, (u r i : ℂ) * (star (φ r) ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ ψ) := fun i => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hφ_part1 r i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        simp_rw [hs]
        exact Finset.sum_comm
      · simp_rw [hD1_eq, Finset.sum_mul]
        have hs : ∀ i : C,
            (∑ α : A, ∑ r : C, (u r i : ℂ) * star (c r α) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ v α)) =
            ∑ r : C, (u r i : ℂ) * (star ψ ⬝ᵥ (matrixPartial i ρ z₀) *ᵥ φ r) := fun i => by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hφ_part2 r i, Finset.mul_sum]
          refine Finset.sum_congr rfl fun α _ => by ring
        simp_rw [hs]
        exact Finset.sum_comm
    have hD2_lhs :
        ((2 : ℂ)⁻¹) * (∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
          (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ)) =
        ∑ r : C, ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, (u r i : ℂ) * (u r j : ℂ) *
          (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ) := by
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [hu_eq, Finset.sum_mul]
      have hs : ∀ i : C,
          (∑ j : C, ∑ r : C, (u r i : ℂ) * (u r j : ℂ) *
            (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ)) =
          ∑ r : C, ∑ j : C, (u r i : ℂ) * (u r j : ℂ) *
            (star ψ ⬝ᵥ (matrixPartial i (matrixPartial j ρ) z₀) *ᵥ ψ) := fun _ => Finset.sum_comm
      simp_rw [hs]
      exact Finset.sum_comm
    rw [hD0_lhs, hv_lhs, sub_zero, hD1_lhs, hD2_lhs]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  refine add_nonneg (psd_bilinear_sum_nonneg hR_psd (hρPSD z₀) v) ?_
  exact Finset.sum_nonneg fun r _ => matrix_line_second_deriv_nonneg hC2 hρPSD hzero

private lemma exists_trace_dual_matrix
    {Q C A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype A]
    (G : ContinuousCQGenerator Q C A)
    (hIndep : G.CouplingIndepOfIdentity)
    (c : A → ℂ) :
    ∃ B : Matrix Q Q ℂ, B.trace = 0 ∧ ∀ α : A, (G.L α * B).trace = star (c α) := by
  classical
  let v : Option A → Matrix Q Q ℂ := fun o =>
    match o with
    | none => (1 : Matrix Q Q ℂ)
    | some α => G.L α
  have hv : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : g none • (1 : Matrix Q Q ℂ) + ∑ α : A, g (some α) • G.L α = 0 := by
      simpa [v, Fintype.sum_option] using hg
    have hsome : ∀ α : A, g (some α) = 0 := hIndep (g none) (fun α => g (some α)) hsum
    have hnone : g none = 0 := by
      have h1 : g none • (1 : Matrix Q Q ℂ) = 0 := by
        simpa [hsome] using hsum
      obtain ⟨q₀⟩ := ‹Nonempty Q›
      have hq := congrFun₂ h1 q₀ q₀
      simpa using hq
    intro o
    cases o with
    | none => exact hnone
    | some α => exact hsome α
  let b := Module.Basis.span hv
  let target : Option A → ℂ := fun o =>
    match o with
    | none => 0
    | some α => star (c α)
  let f₀ : Submodule.span ℂ (Set.range v) →ₗ[ℂ] ℂ := b.constr ℂ target
  obtain ⟨φ, hφ⟩ := f₀.exists_extend
  let B : Matrix Q Q ℂ := Matrix.of fun j i => φ (Matrix.single i j (1 : ℂ))
  have htrace : ∀ X : Matrix Q Q ℂ, (X * B).trace = φ X := fun X => by
    have hX : X = ∑ i : Q, ∑ j : Q, X i j • Matrix.single i j (1 : ℂ) := by
      ext r s
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
      rw [Finset.sum_eq_single r]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro j _ hjs; simp [hjs]
        · intro hs; exact absurd (Finset.mem_univ s) hs
      · intro i _ hir
        apply Finset.sum_eq_zero
        intro j _
        simp [hir]
      · intro hr; exact absurd (Finset.mem_univ r) hr
    conv_rhs => rw [hX]
    simp only [map_sum, map_smul, smul_eq_mul, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      B, Matrix.of_apply]
  have hφ_v : ∀ o : Option A, φ (v o) = target o := fun o => by
    have hmem : v o ∈ Submodule.span ℂ (Set.range v) := Submodule.subset_span ⟨o, rfl⟩
    have h1 := LinearMap.congr_fun hφ ⟨v o, hmem⟩
    have h2 : (⟨v o, hmem⟩ : Submodule.span ℂ (Set.range v)) = b o := by
      ext
      simp [b, Module.Basis.span_apply]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, f₀, h2,
      Module.Basis.constr_basis] at h1
    simpa [b, Module.Basis.span_apply] using h1
  refine ⟨B, ?_, fun α => ?_⟩
  · calc B.trace = ((1 : Matrix Q Q ℂ) * B).trace := by rw [Matrix.one_mul]
      _ = φ (v none) := htrace 1
      _ = 0 := hφ_v none
  · calc (G.L α * B).trace = φ (v (some α)) := htrace (G.L α)
      _ = star (c α) := hφ_v (some α)

private lemma tradeoffBlock_posSemidef_of_ccp
    {Q C A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator Q C A)
    (hD2 : G.D2.IsSymm)
    (hIndep : G.CouplingIndepOfIdentity)
    (hCP : G.IsConditionallyCompletelyPositive) :
    G.tradeoffBlock.PosSemidef := by
  classical
  have hquad : ∀ w : C ⊕ A → ℂ, 0 ≤ star w ⬝ᵥ G.tradeoffBlock *ᵥ w := by
    intro w
    let u : C → ℂ := w ∘ Sum.inl
    let c : A → ℂ := w ∘ Sum.inr
    obtain ⟨B, hBtr, hBL⟩ := exists_trace_dual_matrix G hIndep c
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    let A_mat : C → Matrix Q Q ℂ := fun i => Matrix.single q₀ q₀ (-star (u i))
    let k : ℕ := Fintype.card Q
    let e : Q ≃ Fin k := Fintype.equivFin Q
    let ψ : Q × Fin k → ℂ := fun p => if e p.1 = p.2 then 1 else 0
    let φ₀ : Q × Fin k → ℂ := (liftToAncilla k B) *ᵥ ψ
    let φ₁ : C → (Q × Fin k → ℂ) := fun i => (liftToAncilla k (A_mat i)) *ᵥ ψ
    have hlift_dot : ∀ X Y : Matrix Q Q ℂ,
        star ψ ⬝ᵥ (liftToAncilla k Y) *ᵥ ((liftToAncilla k X) *ᵥ ψ) = (Y * X).trace := by
      intro X Y
      have hmul : (liftToAncilla k Y) *ᵥ ((liftToAncilla k X) *ᵥ ψ) =
          (liftToAncilla k (Y * X)) *ᵥ ψ := by
        rw [Matrix.mulVec_mulVec]
        congr 1
        simp only [liftToAncilla]
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      rw [hmul]
      simp only [dotProduct, Matrix.mulVec, liftToAncilla, Matrix.kroneckerMap_apply,
        Matrix.one_apply, ψ, Pi.star_apply, Fintype.sum_prod_type]
      have hinner : ∀ q : Q, ∀ j : Fin k,
          (∑ q' : Q, ∑ j' : Fin k, (Y * X) q q' * (if j = j' then (1 : ℂ) else 0) *
            (if e q' = j' then (1 : ℂ) else 0)) = (Y * X) q (e.symm j) := fun q j => by
        have h1 : ∀ q' : Q,
            (∑ j' : Fin k, (Y * X) q q' * (if j = j' then (1 : ℂ) else 0) *
              (if e q' = j' then (1 : ℂ) else 0)) =
            if q' = e.symm j then (Y * X) q (e.symm j) else 0 := fun q' => by
          have h2 : ∀ j' : Fin k,
              (Y * X) q q' * (if j = j' then (1 : ℂ) else 0) *
                (if e q' = j' then (1 : ℂ) else 0) =
              if j' = j then (if e q' = j then (Y * X) q q' else 0) else 0 := fun j' => by
            by_cases hjj : j' = j
            · subst hjj; by_cases heq : e q' = j' <;> simp [heq]
            · simp [Ne.symm hjj, hjj]
          simp_rw [h2]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          by_cases hq : q' = e.symm j
          · subst hq; simp
          · have hne : e q' ≠ j := fun h => hq (e.symm_apply_eq.mpr h.symm).symm
            simp [hq, hne]
        simp_rw [h1]
        simp
      simp_rw [hinner]
      have houter : ∀ q : Q,
          (∑ j : Fin k, star (if e q = j then (1 : ℂ) else 0) * (Y * X) q (e.symm j)) =
          (Y * X) q q := fun q => by
        have h1 : ∀ j : Fin k,
            star (if e q = j then (1 : ℂ) else 0) * (Y * X) q (e.symm j) =
            if j = e q then (Y * X) q q else 0 := fun j => by
          by_cases hj : j = e q
          · subst hj; simp
          · simp [Ne.symm hj, hj]
        simp_rw [h1]
        simp
      simp_rw [houter]
      rfl
    have h0 : star ψ ⬝ᵥ φ₀ = 0 := by
      have h := hlift_dot B 1
      have h1 : liftToAncilla k (1 : Matrix Q Q ℂ) = 1 := by
        ext ⟨q₁, j₁⟩ ⟨q₂, j₂⟩
        by_cases hq : q₁ = q₂ <;> by_cases hj : j₁ = j₂ <;>
          simp [liftToAncilla, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hq, hj]
      rw [h1, Matrix.one_mulVec, Matrix.one_mul] at h
      exact h.trans hBtr
    have hA_dot : ∀ i : C, star ψ ⬝ᵥ φ₁ i = -star (u i) := fun i => by
      have h := hlift_dot (A_mat i) 1
      have h1 : liftToAncilla k (1 : Matrix Q Q ℂ) = 1 := by
        ext ⟨q₁, j₁⟩ ⟨q₂, j₂⟩
        by_cases hq : q₁ = q₂ <;> by_cases hj : j₁ = j₂ <;>
          simp [liftToAncilla, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq, hq, hj]
      rw [h1, Matrix.one_mulVec, Matrix.one_mul] at h
      rw [h]
      simp only [Matrix.trace, Matrix.diag, A_mat, Matrix.single_apply]
      have ht : ∀ q : Q, (if q₀ = q ∧ q₀ = q then -star (u i) else (0 : ℂ)) =
          if q = q₀ then -star (u i) else 0 := fun q => by
        by_cases hq : q = q₀
        · subst hq; simp
        · simp [Ne.symm hq, hq]
      simp_rw [ht]
      simp
    have hL_dot : ∀ α : A, star ψ ⬝ᵥ (liftToAncilla k (G.L α)) *ᵥ φ₀ = star (c α) := fun α => by
      rw [hlift_dot B (G.L α), hBL α]
    have hineq := affine_rankOne_ccp_ineq G hCP k ψ φ₀ φ₁ h0
    simp only [hL_dot, hA_dot, star_neg, star_star] at hineq
    have hD2_symm_sum :
        ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
          ((-star (u j)) * (-u i) + (-star (u i)) * (-u j)) =
        ∑ i : C, ∑ j : C, star (u i) * ((G.D2 i j : ℝ) : ℂ) * u j := by
      have hsplit :
          (∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
            ((-star (u j)) * (-u i) + (-star (u i)) * (-u j))) =
          (∑ i : C, ∑ j : C, star (u j) * ((G.D2 i j : ℝ) : ℂ) * u i) +
          (∑ i : C, ∑ j : C, star (u i) * ((G.D2 i j : ℝ) : ℂ) * u j) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hswap :
          (∑ i : C, ∑ j : C, star (u j) * ((G.D2 i j : ℝ) : ℂ) * u i) =
          ∑ i : C, ∑ j : C, star (u i) * ((G.D2 i j : ℝ) : ℂ) * u j := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hs : G.D2 j i = G.D2 i j := congrFun₂ hD2.eq i j
        rw [hs]
      rw [hsplit, hswap]
      ring
    have hquad_eq : star w ⬝ᵥ G.tradeoffBlock *ᵥ w =
        ∑ α : A, ∑ β : A, G.D0 α β * star (c α) * c β -
        ((2 : ℂ)⁻¹) * ∑ i : C, ∑ α : A,
          (star (G.D1 i α) * star (c α) * (-u i) + G.D1 i α * (-star (u i)) * c α) +
        ((2 : ℂ)⁻¹) * ∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
          ((-star (u j)) * (-u i) + (-star (u i)) * (-u j)) := by
      rw [hD2_symm_sum]
      have hw : w = Sum.elim u c := by ext p; cases p <;> rfl
      have hsw : star w = Sum.elim (star u) (star c) := by ext p; cases p <;> rfl
      rw [hsw, hw, ContinuousCQGenerator.tradeoffBlock, Matrix.fromBlocks_mulVec]
      have h1 : Sum.elim u c ∘ Sum.inl = u := rfl
      have h2 : Sum.elim u c ∘ Sum.inr = c := rfl
      rw [h1, h2]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      change star u ⬝ᵥ (G.D2Complex *ᵥ u + (((2 : ℂ)⁻¹) • G.D1) *ᵥ c) +
          star c ⬝ᵥ ((((2 : ℂ)⁻¹) • G.D1)ᴴ *ᵥ u + G.D0 *ᵥ c) = _
      rw [dotProduct_add, dotProduct_add]
      have hA1 : star u ⬝ᵥ G.D2Complex *ᵥ u =
          ∑ i : C, ∑ j : C, star (u i) * ((G.D2 i j : ℝ) : ℂ) * u j := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ContinuousCQGenerator.D2Complex,
          Matrix.map_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hA4 : star c ⬝ᵥ G.D0 *ᵥ c =
          ∑ α : A, ∑ β : A, G.D0 α β * star (c α) * c β := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
      have hA23 :
          star u ⬝ᵥ (((2 : ℂ)⁻¹) • G.D1) *ᵥ c + star c ⬝ᵥ (((2 : ℂ)⁻¹) • G.D1)ᴴ *ᵥ u =
          -((2 : ℂ)⁻¹ * ∑ i : C, ∑ α : A,
            (star (G.D1 i α) * star (c α) * -u i + G.D1 i α * -star (u i) * c α)) := by
        have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
          rw [this, Complex.star_def, Complex.conj_ofReal]
        have hL : star u ⬝ᵥ (((2 : ℂ)⁻¹) • G.D1) *ᵥ c =
            ∑ i : C, ∑ α : A, star (u i) * ((2 : ℂ)⁻¹ * G.D1 i α * c α) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.smul_apply, smul_eq_mul,
            Finset.mul_sum]
        have hR : star c ⬝ᵥ (((2 : ℂ)⁻¹) • G.D1)ᴴ *ᵥ u =
            ∑ i : C, ∑ α : A, star (c α) * ((2 : ℂ)⁻¹ * star (G.D1 i α) * u i) := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
            Matrix.smul_apply, smul_eq_mul, star_mul', h2s, Finset.mul_sum]
          rw [Finset.sum_comm]
        rw [hL, hR, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun α _ => by ring
      rw [hA1, hA4]
      linear_combination hA23
    rw [hquad_eq]
    exact hineq
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, hquad⟩
  exact hermitian_of_quad_im_eq_zero fun w => (Complex.le_def.mp (hquad w)).2.symm

theorem continuousCQ_ccp_iff_block_psd_and_tradeoffs
    {Q C A : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q]
    [Fintype C] [DecidableEq C] [Fintype A] [DecidableEq A]
    (G : ContinuousCQGenerator Q C A)
    (hD2 : G.D2.IsSymm)
    (hIndep : G.CouplingIndepOfIdentity) :
    (G.IsConditionallyCompletelyPositive ↔ G.tradeoffBlock.PosSemidef) ∧
    (G.IsConditionallyCompletelyPositive →
      G.D2Complex.PosSemidef ∧
      G.D0.PosSemidef ∧
      (∀ (i : C) (α : A),
        0 ≤ G.D2 i i ∧
        0 ≤ (G.D0 α α).re ∧
        ‖G.D1 i α‖ ^ 2 / 4 ≤ G.D2 i i * (G.D0 α α).re) ∧
      (∀ (D2inv : Matrix C C ℝ), G.D2 * D2inv = 1 →
        (G.D0 - ((4 : ℂ)⁻¹) • (G.D1ᴴ * D2inv.map Complex.ofReal * G.D1)).PosSemidef) ∧
      (∀ (D0inv : Matrix A A ℂ), G.D0 * D0inv = 1 →
        (G.D2Complex - ((4 : ℂ)⁻¹) • (G.D1 * D0inv * G.D1ᴴ)).PosSemidef)) := by
  have hiff : G.IsConditionallyCompletelyPositive ↔ G.tradeoffBlock.PosSemidef :=
    ⟨tradeoffBlock_posSemidef_of_ccp G hD2 hIndep, ccp_of_tradeoffBlock_posSemidef G⟩
  refine ⟨hiff, fun hCP => ?_⟩
  have hPSD : G.tradeoffBlock.PosSemidef := hiff.mp hCP
  have hD2C_psd : G.D2Complex.PosSemidef := by
    have hsub := hPSD.submatrix (Sum.inl : C → C ⊕ A)
    have heq : G.tradeoffBlock.submatrix Sum.inl Sum.inl = G.D2Complex := by ext i j; rfl
    rwa [heq] at hsub
  have hD0_psd : G.D0.PosSemidef := by
    have hsub := hPSD.submatrix (Sum.inr : A → C ⊕ A)
    have heq : G.tradeoffBlock.submatrix Sum.inr Sum.inr = G.D0 := by ext α β; rfl
    rwa [heq] at hsub
  refine ⟨hD2C_psd, hD0_psd, ?_, ?_, ?_⟩
  · intro i α
    have hQ := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hPSD).2
    let ei : C → ℂ := Pi.single i 1
    let eα : A → ℂ := Pi.single α 1
    have hpair : ∀ x y : ℂ,
        star (Sum.elim (x • ei) (y • eα)) ⬝ᵥ G.tradeoffBlock *ᵥ (Sum.elim (x • ei) (y • eα)) =
        star x * x * ((G.D2 i i : ℝ) : ℂ) +
          ((2 : ℂ)⁻¹) * star x * y * G.D1 i α +
          ((2 : ℂ)⁻¹) * star y * x * star (G.D1 i α) +
          star y * y * G.D0 α α := fun x y => by
      have hs : star (Sum.elim (x • ei) (y • eα)) =
          Sum.elim (star x • star ei) (star y • star eα) := by
        ext p
        cases p <;> simp [Pi.star_apply, star_mul']
      rw [hs, ContinuousCQGenerator.tradeoffBlock, Matrix.fromBlocks_mulVec]
      have h1 : Sum.elim (x • ei) (y • eα) ∘ Sum.inl = x • ei := rfl
      have h2 : Sum.elim (x • ei) (y • eα) ∘ Sum.inr = y • eα := rfl
      rw [h1, h2]
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      change (star x • star ei) ⬝ᵥ
            (G.D2Complex *ᵥ (x • ei) + (((2 : ℂ)⁻¹) • G.D1) *ᵥ (y • eα)) +
          (star y • star eα) ⬝ᵥ
            ((((2 : ℂ)⁻¹) • G.D1)ᴴ *ᵥ (x • ei) + G.D0 *ᵥ (y • eα)) = _
      rw [dotProduct_add, dotProduct_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        Matrix.mulVec_smul, Matrix.mulVec_smul, smul_dotProduct, smul_dotProduct,
        smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
        dotProduct_smul, dotProduct_smul]
      have hd1 : star ei ⬝ᵥ G.D2Complex *ᵥ ei = ((G.D2 i i : ℝ) : ℂ) :=
        dotProduct_single_single G.D2Complex i i
      have hd2 : star ei ⬝ᵥ (((2 : ℂ)⁻¹) • G.D1) *ᵥ eα = ((2 : ℂ)⁻¹) * G.D1 i α :=
        dotProduct_single_single (((2 : ℂ)⁻¹) • G.D1) i α
      have hd3 : star eα ⬝ᵥ (((2 : ℂ)⁻¹) • G.D1)ᴴ *ᵥ ei = ((2 : ℂ)⁻¹) * star (G.D1 i α) := by
        have h := dotProduct_single_single ((((2 : ℂ)⁻¹) • G.D1)ᴴ) α i
        have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
          rw [this, Complex.star_def, Complex.conj_ofReal]
        rw [h]
        simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_mul', h2s]
      have hd4 : star eα ⬝ᵥ G.D0 *ᵥ eα = G.D0 α α := dotProduct_single_single G.D0 α α
      rw [hd1, hd2, hd3, hd4]
      simp only [smul_eq_mul]
      ring
    have hD2_nn : 0 ≤ G.D2 i i := by
      have h := hQ (Sum.elim ((1 : ℂ) • ei) ((0 : ℂ) • eα))
      rw [hpair 1 0] at h
      simpa [Complex.le_def] using h
    have hD0_raw : (0 : ℂ) ≤ G.D0 α α := by
      have h := hQ (Sum.elim ((0 : ℂ) • ei) ((1 : ℂ) • eα))
      rw [hpair 0 1] at h
      simpa using h
    have hD0_le := Complex.le_def.mp hD0_raw
    have hD0_nn : 0 ≤ (G.D0 α α).re := by simpa using hD0_le.1
    have hD0_im : (G.D0 α α).im = 0 := by simpa using hD0_le.2.symm
    have hD0_real : G.D0 α α = (((G.D0 α α).re : ℝ) : ℂ) := Complex.ext rfl hD0_im
    refine ⟨hD2_nn, hD0_nn, ?_⟩
    have hquad_re : ∀ t : ℝ,
        0 ≤ t ^ 2 * ‖G.D1 i α‖ ^ 2 * G.D2 i i - t * ‖G.D1 i α‖ ^ 2 + (G.D0 α α).re := fun t => by
      have h := (Complex.le_def.mp
        (hQ (Sum.elim (((t : ℂ) * G.D1 i α) • ei) ((-1 : ℂ) • eα)))).1
      rw [hpair ((t : ℂ) * G.D1 i α) (-1)] at h
      have hnorm : star (G.D1 i α) * G.D1 i α = ((‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hcalc :
          star ((t : ℂ) * G.D1 i α) * ((t : ℂ) * G.D1 i α) * ((G.D2 i i : ℝ) : ℂ) +
            (2 : ℂ)⁻¹ * star ((t : ℂ) * G.D1 i α) * (-1) * G.D1 i α +
            (2 : ℂ)⁻¹ * star (-1 : ℂ) * ((t : ℂ) * G.D1 i α) * star (G.D1 i α) +
            star (-1 : ℂ) * (-1) * G.D0 α α =
          (((t ^ 2 * ‖G.D1 i α‖ ^ 2 * G.D2 i i - t * ‖G.D1 i α‖ ^ 2 + (G.D0 α α).re : ℝ) : ℂ)) := by
        rw [hD0_real]
        simp only [star_mul', star_neg, star_one, Complex.star_def, Complex.conj_ofReal]
        have h1 : (t : ℂ) * (starRingEnd ℂ) (G.D1 i α) * ((t : ℂ) * G.D1 i α) =
            ((t ^ 2 * ‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := by
          have : (starRingEnd ℂ) (G.D1 i α) * G.D1 i α = ((‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := hnorm
          calc (t : ℂ) * (starRingEnd ℂ) (G.D1 i α) * ((t : ℂ) * G.D1 i α)
              = ((t : ℂ) * (t : ℂ)) * ((starRingEnd ℂ) (G.D1 i α) * G.D1 i α) := by ring
            _ = ((t ^ 2 * ‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := by rw [this]; push_cast; ring
        have h2 : (2 : ℂ)⁻¹ * ((t : ℂ) * (starRingEnd ℂ) (G.D1 i α)) * (-1) * G.D1 i α +
            (2 : ℂ)⁻¹ * (-1) * ((t : ℂ) * G.D1 i α) * (starRingEnd ℂ) (G.D1 i α) =
            -((t * ‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := by
          have : (starRingEnd ℂ) (G.D1 i α) * G.D1 i α = ((‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := hnorm
          calc (2 : ℂ)⁻¹ * ((t : ℂ) * (starRingEnd ℂ) (G.D1 i α)) * (-1) * G.D1 i α +
              (2 : ℂ)⁻¹ * (-1) * ((t : ℂ) * G.D1 i α) * (starRingEnd ℂ) (G.D1 i α)
              = -((t : ℂ) * ((starRingEnd ℂ) (G.D1 i α) * G.D1 i α)) := by ring
            _ = -((t * ‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) := by rw [this]; push_cast; ring
        calc (t : ℂ) * (starRingEnd ℂ) (G.D1 i α) * ((t : ℂ) * G.D1 i α) * ((G.D2 i i : ℝ) : ℂ) +
              (2 : ℂ)⁻¹ * ((t : ℂ) * (starRingEnd ℂ) (G.D1 i α)) * (-1) * G.D1 i α +
              (2 : ℂ)⁻¹ * (-1) * ((t : ℂ) * G.D1 i α) * (starRingEnd ℂ) (G.D1 i α) +
              (-1) * (-1) * (((G.D0 α α).re : ℝ) : ℂ)
            = ((t ^ 2 * ‖G.D1 i α‖ ^ 2 : ℝ) : ℂ) * ((G.D2 i i : ℝ) : ℂ) +
              (-((t * ‖G.D1 i α‖ ^ 2 : ℝ) : ℂ)) + (((G.D0 α α).re : ℝ) : ℂ) := by
                rw [h1]
                linear_combination h2
          _ = (((t ^ 2 * ‖G.D1 i α‖ ^ 2 * G.D2 i i - t * ‖G.D1 i α‖ ^ 2 + (G.D0 α α).re : ℝ) : ℂ)) := by
                push_cast; ring
      rw [hcalc, Complex.zero_re, Complex.ofReal_re] at h
      exact h
    by_cases hD2z : G.D2 i i = 0
    · by_cases h1z : ‖G.D1 i α‖ = 0
      · rw [h1z, hD2z]; norm_num
      · have h1pos : 0 < ‖G.D1 i α‖ ^ 2 := sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1z))
        have hbad := hquad_re (((G.D0 α α).re + 1) / ‖G.D1 i α‖ ^ 2)
        rw [hD2z, mul_zero, zero_sub] at hbad
        have hmul : ((G.D0 α α).re + 1) / ‖G.D1 i α‖ ^ 2 * ‖G.D1 i α‖ ^ 2 = (G.D0 α α).re + 1 :=
          div_mul_cancel₀ _ h1pos.ne'
        linarith
    · have hD2pos : 0 < G.D2 i i := lt_of_le_of_ne hD2_nn (Ne.symm hD2z)
      have hmin := hquad_re (1 / (2 * G.D2 i i))
      have hmul : (1 / (2 * G.D2 i i)) ^ 2 * ‖G.D1 i α‖ ^ 2 * G.D2 i i -
          1 / (2 * G.D2 i i) * ‖G.D1 i α‖ ^ 2 = -(‖G.D1 i α‖ ^ 2 / (4 * G.D2 i i)) := by
        field_simp [hD2pos.ne']
        ring
      rw [hmul] at hmin
      have hle : ‖G.D1 i α‖ ^ 2 / (4 * G.D2 i i) ≤ (G.D0 α α).re := by linarith
      have hmul2 := mul_le_mul_of_nonneg_left hle hD2pos.le
      have hcancel : G.D2 i i * (‖G.D1 i α‖ ^ 2 / (4 * G.D2 i i)) = ‖G.D1 i α‖ ^ 2 / 4 := by
        field_simp [hD2pos.ne']
      linarith
  · intro D2inv hD2inv
    have hD2invC : G.D2Complex * D2inv.map Complex.ofReal = 1 := by
      ext i j
      have hij := congrFun₂ hD2inv i j
      have hc := congrArg Complex.ofReal hij
      simpa only [ContinuousCQGenerator.D2Complex, Matrix.mul_apply, Matrix.map_apply,
        Matrix.one_apply, Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
        Complex.ofReal_one, Complex.ofReal_zero] using hc
    have hD2invH : (D2inv.map Complex.ofReal).IsHermitian :=
      isHermitian_inv_of_isHermitian hD2C_psd.isHermitian hD2invC
    have hSwap : (Matrix.fromBlocks G.D0 (((2 : ℂ)⁻¹) • G.D1)ᴴ (((2 : ℂ)⁻¹) • G.D1)
        G.D2Complex).PosSemidef := by
      have hsub := hPSD.submatrix (Sum.swap : A ⊕ C → C ⊕ A)
      have heq : G.tradeoffBlock.submatrix Sum.swap Sum.swap =
          Matrix.fromBlocks G.D0 (((2 : ℂ)⁻¹) • G.D1)ᴴ (((2 : ℂ)⁻¹) • G.D1) G.D2Complex := by
        ext r c
        cases r <;> cases c <;> simp [ContinuousCQGenerator.tradeoffBlock, Matrix.submatrix_apply]
      rwa [heq] at hsub
    have hschur := PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff.block_psd_schur_complement
      (B := (((2 : ℂ)⁻¹) • G.D1)ᴴ)
      (by simpa [Matrix.conjTranspose_conjTranspose] using hSwap)
      hD2invC hD2invH
    have heq : (((2 : ℂ)⁻¹) • G.D1)ᴴ * D2inv.map Complex.ofReal * (((2 : ℂ)⁻¹) • G.D1)ᴴᴴ =
        ((4 : ℂ)⁻¹) • (G.D1ᴴ * D2inv.map Complex.ofReal * G.D1) := by
      rw [Matrix.conjTranspose_conjTranspose]
      have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [this, Complex.star_def, Complex.conj_ofReal]
      ext α β
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul', h2s, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
    rwa [heq] at hschur
  · intro D0inv hD0inv
    have hD0invH : D0inv.IsHermitian :=
      isHermitian_inv_of_isHermitian hD0_psd.isHermitian hD0inv
    have hschur := PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff.block_psd_schur_complement
      hPSD hD0inv hD0invH
    have heq : (((2 : ℂ)⁻¹) • G.D1) * D0inv * (((2 : ℂ)⁻¹) • G.D1)ᴴ =
        ((4 : ℂ)⁻¹) • (G.D1 * D0inv * G.D1ᴴ) := by
      have h2s : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
        have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
        rw [this, Complex.star_def, Complex.conj_ofReal]
      ext i j
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
        star_mul', h2s, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun α _ => by ring
    rwa [heq] at hschur

end Generator

section TwoMassWitness

def ContinuousCQGenerator.branchDrift {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (i : C) (b : Fin 2) : ℝ :=
  G.v i + (∑ α : A, G.D1 i α * star (G.L α b b)).re

def ContinuousCQGenerator.branchDriftDiff {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (i : C) : ℝ :=
  G.branchDrift i 0 - G.branchDrift i 1

def ContinuousCQGenerator.branchDecoherenceRate {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) : ℝ :=
  -(G.quantumGenerator (Matrix.single 0 1 1) 0 1).re

def newtonianAccelDiff (G_N m₁ r₀ Δx : ℝ) : ℝ :=
  G_N * m₁ / r₀ ^ 2 - G_N * m₁ / (r₀ + Δx) ^ 2

private lemma newtonianAccelDiff_eq (G_N m₁ r₀ Δx : ℝ)
    (hr₀ : 0 < r₀) (hΔx : 0 < Δx) :
    newtonianAccelDiff G_N m₁ r₀ Δx =
      G_N * m₁ * Δx * (2 * r₀ + Δx) / (r₀ ^ 2 * (r₀ + Δx) ^ 2) := by
  unfold newtonianAccelDiff
  have h1 : r₀ ≠ 0 := hr₀.ne'
  have h2 : r₀ + Δx ≠ 0 := by linarith
  field_simp [h1, h2]
  ring

private lemma branchDriftDiff_eq {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (i : C) :
    G.branchDriftDiff i =
      (∑ α : A, G.D1 i α * star (G.L α 0 0 - G.L α 1 1)).re := by
  simp only [ContinuousCQGenerator.branchDriftDiff, ContinuousCQGenerator.branchDrift,
    add_sub_add_left_eq_sub, ← Complex.sub_re, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [star_sub, mul_sub]

private lemma branchDecoherenceRate_eq {C A : Type} [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A)
    (hH : G.H.IsHermitian) (hD0 : G.D0.IsHermitian) :
    G.branchDecoherenceRate =
      ((2 : ℝ)⁻¹) * (∑ α : A, ∑ β : A, G.D0 α β *
        ((G.L α 0 0 - G.L α 1 1) * star (G.L β 0 0 - G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) +
          G.L α 0 1 * star (G.L β 0 1))).re := by
  unfold ContinuousCQGenerator.branchDecoherenceRate ContinuousCQGenerator.quantumGenerator
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Matrix.sub_apply,
    smul_eq_mul, Complex.add_re, Complex.re_sum]
  have hH_im : ∀ b : Fin 2, (G.H b b).im = 0 := fun b => by
    have h := congrArg Complex.im (congrFun₂ hH.eq b b)
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h
    linarith
  let E01 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  have hH_term : ((-Complex.I) * ((G.H * E01) 0 1 - (E01 * G.H) 0 1)).re = 0 := by
    have h1 : (G.H * E01) 0 1 = G.H 0 0 := by
      simp [E01, Matrix.mul_apply, Matrix.single_apply]
    have h2 : (E01 * G.H) 0 1 = G.H 1 1 := by
      simp [E01, Matrix.mul_apply, Matrix.single_apply]
    rw [h1, h2, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im,
      Complex.sub_im, hH_im 0, hH_im 1]
    ring
  change -(((-Complex.I) * ((G.H * E01) 0 1 - (E01 * G.H) 0 1)).re +
    ∑ α : A, ∑ β : A, (G.D0 α β * ((G.L α * E01 * (G.L β)ᴴ) 0 1 -
      (2 : ℂ)⁻¹ * (((G.L β)ᴴ * G.L α * E01) 0 1 + (E01 * (G.L β)ᴴ * G.L α) 0 1))).re) = _
  rw [hH_term, zero_add]
  have hmat : ∀ α β : A,
      (G.L α * E01 * (G.L β)ᴴ) 0 1 -
        (2 : ℂ)⁻¹ * (((G.L β)ᴴ * G.L α * E01) 0 1 + (E01 * (G.L β)ᴴ * G.L α) 0 1) =
      G.L α 0 0 * star (G.L β 1 1) -
        (2 : ℂ)⁻¹ * (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)) := fun α β => by
    have h1 : (G.L α * E01 * (G.L β)ᴴ) 0 1 = G.L α 0 0 * star (G.L β 1 1) := by
      simp [E01, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    have h2 : ((G.L β)ᴴ * G.L α * E01) 0 1 =
        star (G.L β 0 0) * G.L α 0 0 + star (G.L β 1 0) * G.L α 1 0 := by
      simp [E01, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    have h3 : (E01 * (G.L β)ᴴ * G.L α) 0 1 =
        star (G.L β 0 1) * G.L α 0 1 + star (G.L β 1 1) * G.L α 1 1 := by
      simp [E01, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
    rw [h1, h2, h3]
    ring
  simp_rw [hmat]
  let S1 : ℂ := ∑ α : A, ∑ β : A, G.D0 α β * (G.L α 0 0 * star (G.L β 1 1))
  let S2 : ℂ := ∑ α : A, ∑ β : A, G.D0 α β * (G.L α 1 1 * star (G.L β 0 0))
  have hS12 : star S1 = S2 := by
    simp only [S1, S2, star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    have hD : star (G.D0 β α) = G.D0 α β := by
      simpa [Matrix.conjTranspose_apply] using congrFun₂ hD0.eq α β
    rw [hD]
    ring
  have hS12_re : S1.re = S2.re := by
    have h := congrArg Complex.re hS12
    simpa [Complex.star_def, Complex.conj_re] using h
  have h2inv : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
  have hLHS :
      (∑ α : A, ∑ β : A, (G.D0 α β * (G.L α 0 0 * star (G.L β 1 1) -
        (2 : ℂ)⁻¹ * (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)))).re) =
      S1.re - ((2 : ℝ)⁻¹) * (∑ α : A, ∑ β : A, (G.D0 α β *
        (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)))).re := by
    have hsum_eq :
        (∑ α : A, ∑ β : A, G.D0 α β * (G.L α 0 0 * star (G.L β 1 1) -
          (2 : ℂ)⁻¹ * (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
            G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)))) =
        S1 - ((2 : ℂ)⁻¹) * (∑ α : A, ∑ β : A, G.D0 α β *
          (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
            G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1))) := by
      simp only [S1, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    have hre := congrArg Complex.re hsum_eq
    rw [Complex.re_sum] at hre
    simp_rw [Complex.re_sum] at hre
    have hre' :
        (∑ α : A, ∑ β : A, (G.D0 α β * (G.L α 0 0 * star (G.L β 1 1) -
          (2 : ℂ)⁻¹ * (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
            G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)))).re) =
        (S1 - ((2 : ℂ)⁻¹) * (∑ α : A, ∑ β : A, G.D0 α β *
          (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
            G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)))).re := by
      have h := congrArg Complex.re hsum_eq
      simpa only [Complex.re_sum] using h
    rw [hre', Complex.sub_re, h2inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  have hRHS :
      (∑ α : A, ∑ β : A, G.D0 α β *
        ((G.L α 0 0 - G.L α 1 1) * star (G.L β 0 0 - G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1))) =
      (∑ α : A, ∑ β : A, G.D0 α β *
        (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1))) - S1 - S2 := by
    simp only [S1, S2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [star_sub]
    ring
  rw [hLHS]
  have hRHS_re :
      (∑ x : A, ∑ i : A, (G.D0 x i *
        ((G.L x 0 0 - G.L x 1 1) * star (G.L i 0 0 - G.L i 1 1) +
          G.L x 1 0 * star (G.L i 1 0) + G.L x 0 1 * star (G.L i 0 1))).re) =
      (∑ α : A, ∑ β : A, G.D0 α β *
        (G.L α 0 0 * star (G.L β 0 0) + G.L α 1 1 * star (G.L β 1 1) +
          G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1))).re - S1.re - S2.re := by
    have h := congrArg Complex.re hRHS
    simpa only [Complex.re_sum, Complex.sub_re] using h
  rw [hRHS_re]
  linarith

private lemma twoMass_phase_ineq {C A : Type} [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (pIdx : C)
    (hCP : G.IsConditionallyCompletelyPositive)
    (u c : ℝ) (ζ : ℂ) (hζ : star ζ * ζ = 1) :
    let w : A → ℂ := fun α =>
      (c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + ζ * G.L α 0 1 - star ζ * G.L α 1 0)
    0 ≤ (∑ α : A, ∑ β : A, G.D0 α β * w α * star (w β)).re -
      (2 * u) * (∑ α : A, G.D1 pIdx α * star (w α)).re +
      4 * u ^ 2 * G.D2 pIdx pIdx := by
  let ψ : Fin 2 × Fin 1 → ℂ := fun p => if p.1 = 0 then 1 else -ζ
  let φ₀ : Fin 2 × Fin 1 → ℂ := fun p => if p.1 = 0 then (c : ℂ) else ζ * (c : ℂ)
  let φ₁ : C → (Fin 2 × Fin 1 → ℂ) := fun i p =>
    if i = pIdx then (if p.1 = 0 then (u : ℂ) else -ζ * (u : ℂ)) else 0
  have h0 : star ψ ⬝ᵥ φ₀ = 0 := by
    simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Pi.star_apply, ψ, φ₀, ite_true, Fin.one_eq_zero_iff, star_one, one_mul]
    simp only [Nat.reduceEqDiff, ite_false, star_neg]
    calc (c : ℂ) + -(star ζ) * (ζ * (c : ℂ)) = (c : ℂ) - (star ζ * ζ) * (c : ℂ) := by ring
      _ = 0 := by rw [hζ]; ring
  have hφ1_dot : ∀ i : C, star ψ ⬝ᵥ φ₁ i = if i = pIdx then (2 : ℂ) * (u : ℂ) else 0 := fun i => by
    by_cases hi : i = pIdx
    · simp only [hi, ite_true, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
        Pi.star_apply, ψ, φ₁, Fin.one_eq_zero_iff, star_one, one_mul]
      simp only [Nat.reduceEqDiff, ite_false, star_neg]
      calc (u : ℂ) + -(star ζ) * (-ζ * (u : ℂ)) = (u : ℂ) + (star ζ * ζ) * (u : ℂ) := by ring
        _ = (2 : ℂ) * (u : ℂ) := by rw [hζ]; ring
    · simp [dotProduct, φ₁, hi]
  let w : A → ℂ := fun α =>
    (c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + ζ * G.L α 0 1 - star ζ * G.L α 1 0)
  have hL_dot : ∀ α : A, star ψ ⬝ᵥ (liftToAncilla 1 (G.L α)) *ᵥ φ₀ = w α := fun α => by
    simp only [dotProduct, Matrix.mulVec, liftToAncilla, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
      Pi.star_apply, ψ, φ₀, w, ite_true, Fin.one_eq_zero_iff, star_one, one_mul, mul_one]
    simp only [Nat.reduceEqDiff, ite_false, star_neg]
    calc (G.L α 0 0 * (c : ℂ) + G.L α 0 1 * (ζ * (c : ℂ))) +
          -(star ζ) * (G.L α 1 0 * (c : ℂ) + G.L α 1 1 * (ζ * (c : ℂ)))
        = (c : ℂ) * (G.L α 0 0 + ζ * G.L α 0 1 - star ζ * G.L α 1 0) -
          (star ζ * ζ) * (c : ℂ) * G.L α 1 1 := by ring
      _ = (c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + ζ * G.L α 0 1 - star ζ * G.L α 1 0) := by
          rw [hζ]; ring
  have hineq := (Complex.le_def.mp (affine_rankOne_ccp_ineq G hCP 1 ψ φ₀ φ₁ h0)).1
  simp only [hL_dot, hφ1_dot, Complex.zero_re] at hineq
  have hD1_sum :
      (∑ i : C, ∑ α : A,
        (star (G.D1 i α) * w α * star (if i = pIdx then (2 : ℂ) * (u : ℂ) else 0) +
          G.D1 i α * (if i = pIdx then (2 : ℂ) * (u : ℂ) else 0) * star (w α))) =
      (2 : ℂ) * (u : ℂ) * ∑ α : A, (star (G.D1 pIdx α) * w α + G.D1 pIdx α * star (w α)) := by
    rw [Finset.sum_eq_single pIdx]
    · simp only [ite_true, star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => by ring
    · intro i _ hi
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ pIdx) h
  have hD2_sum :
      (∑ i : C, ∑ j : C, ((G.D2 i j : ℝ) : ℂ) *
        ((if j = pIdx then (2 : ℂ) * (u : ℂ) else 0) *
            star (if i = pIdx then (2 : ℂ) * (u : ℂ) else 0) +
          (if i = pIdx then (2 : ℂ) * (u : ℂ) else 0) *
            star (if j = pIdx then (2 : ℂ) * (u : ℂ) else 0))) =
      ((8 * u ^ 2 * G.D2 pIdx pIdx : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single pIdx]
    · rw [Finset.sum_eq_single pIdx]
      · simp only [ite_true, star_mul', Complex.star_def, Complex.conj_ofReal, map_ofNat]
        push_cast
        ring
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ pIdx) h
    · intro i _ hi
      apply Finset.sum_eq_zero
      intro j _
      simp [hi]
    · intro h; exact absurd (Finset.mem_univ pIdx) h
  rw [hD1_sum, hD2_sum] at hineq
  have h2inv : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
  have hD1_re :
      (((2 : ℂ)⁻¹) * ((2 : ℂ) * (u : ℂ) *
        ∑ α : A, (star (G.D1 pIdx α) * w α + G.D1 pIdx α * star (w α)))).re =
      (2 * u) * (∑ α : A, G.D1 pIdx α * star (w α)).re := by
    have h1 : ((2 : ℂ)⁻¹) * ((2 : ℂ) * (u : ℂ) *
        ∑ α : A, (star (G.D1 pIdx α) * w α + G.D1 pIdx α * star (w α))) =
        (u : ℂ) * ∑ α : A, (star (G.D1 pIdx α) * w α + G.D1 pIdx α * star (w α)) := by ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum, Complex.re_sum]
    have h2 : (∑ α : A, (star (G.D1 pIdx α) * w α + G.D1 pIdx α * star (w α)).re) =
        2 * ∑ α : A, (G.D1 pIdx α * star (w α)).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      have hconj : (star (G.D1 pIdx α) * w α).re = (G.D1 pIdx α * star (w α)).re := by
        have hst : star (G.D1 pIdx α * star (w α)) = star (G.D1 pIdx α) * w α := by
          rw [star_mul', star_star, mul_comm]
        rw [← hst, Complex.star_def, Complex.conj_re]
      rw [Complex.add_re, hconj]
      ring
    rw [h2]
    ring
  have hD2_re : (((2 : ℂ)⁻¹) * ((8 * u ^ 2 * G.D2 pIdx pIdx : ℝ) : ℂ)).re =
      4 * u ^ 2 * G.D2 pIdx pIdx := by
    rw [h2inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [Complex.add_re, Complex.sub_re, hD1_re, hD2_re] at hineq
  exact hineq

private lemma twoMass_quadratic_ineq {C A : Type} [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (pIdx : C)
    (hCP : G.IsConditionallyCompletelyPositive)
    (hH : G.H.IsHermitian) (hD0 : G.D0.IsHermitian) (u c : ℝ) :
    0 ≤ 2 * u ^ 2 * G.D2 pIdx pIdx - u * c * G.branchDriftDiff pIdx +
      c ^ 2 * G.branchDecoherenceRate := by
  have h1 := twoMass_phase_ineq G pIdx hCP u c (1 : ℂ) (by simp)
  have h2 := twoMass_phase_ineq G pIdx hCP u c (-1 : ℂ) (by simp)
  have h3 := twoMass_phase_ineq G pIdx hCP u c Complex.I (by
    simp only [Complex.star_def, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg])
  have h4 := twoMass_phase_ineq G pIdx hCP u c (-Complex.I) (by
    simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, mul_neg, Complex.I_mul_I, neg_neg])
  have htot : 0 ≤
      ((∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (1 : ℂ) * G.L α 0 1 - star (1 : ℂ) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (1 : ℂ) * G.L β 0 1 - star (1 : ℂ) * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-1 : ℂ) * G.L α 0 1 - star (-1 : ℂ) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (-1 : ℂ) * G.L β 0 1 - star (-1 : ℂ) * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + Complex.I * G.L α 0 1 - star Complex.I * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + Complex.I * G.L β 0 1 - star Complex.I * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-Complex.I) * G.L α 0 1 - star (-Complex.I) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (-Complex.I) * G.L β 0 1 - star (-Complex.I) * G.L β 1 0)))).re -
      (2 * u) *
        ((∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (1 : ℂ) * G.L α 0 1 - star (1 : ℂ) * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-1 : ℂ) * G.L α 0 1 - star (-1 : ℂ) * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + Complex.I * G.L α 0 1 - star Complex.I * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-Complex.I) * G.L α 0 1 - star (-Complex.I) * G.L α 1 0)))).re +
      16 * u ^ 2 * G.D2 pIdx pIdx := by
    simp only [Complex.add_re]
    linarith
  have hD0_avg :
      ((∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (1 : ℂ) * G.L α 0 1 - star (1 : ℂ) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (1 : ℂ) * G.L β 0 1 - star (1 : ℂ) * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-1 : ℂ) * G.L α 0 1 - star (-1 : ℂ) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (-1 : ℂ) * G.L β 0 1 - star (-1 : ℂ) * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + Complex.I * G.L α 0 1 - star Complex.I * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + Complex.I * G.L β 0 1 - star Complex.I * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-Complex.I) * G.L α 0 1 - star (-Complex.I) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (-Complex.I) * G.L β 0 1 - star (-Complex.I) * G.L β 1 0)))).re =
      8 * c ^ 2 * G.branchDecoherenceRate := by
    have hsum :
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (1 : ℂ) * G.L α 0 1 - star (1 : ℂ) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (1 : ℂ) * G.L β 0 1 - star (1 : ℂ) * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-1 : ℂ) * G.L α 0 1 - star (-1 : ℂ) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (-1 : ℂ) * G.L β 0 1 - star (-1 : ℂ) * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + Complex.I * G.L α 0 1 - star Complex.I * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + Complex.I * G.L β 0 1 - star Complex.I * G.L β 1 0))) +
        (∑ α : A, ∑ β : A, G.D0 α β *
          ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-Complex.I) * G.L α 0 1 - star (-Complex.I) * G.L α 1 0)) *
          star ((c : ℂ) * ((G.L β 0 0 - G.L β 1 1) + (-Complex.I) * G.L β 0 1 - star (-Complex.I) * G.L β 1 0))) =
        ((4 * c ^ 2 : ℝ) : ℂ) * ∑ α : A, ∑ β : A, G.D0 α β *
          ((G.L α 0 0 - G.L α 1 1) * star (G.L β 0 0 - G.L β 1 1) +
            G.L α 1 0 * star (G.L β 1 0) + G.L α 0 1 * star (G.L β 0 1)) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      simp only [star_mul', star_add, star_sub, star_neg, star_one, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring_nf
      simp only [Complex.I_sq]
      ring
    rw [hsum, branchDecoherenceRate_eq G hH hD0, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hD1_avg :
      ((∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (1 : ℂ) * G.L α 0 1 - star (1 : ℂ) * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-1 : ℂ) * G.L α 0 1 - star (-1 : ℂ) * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + Complex.I * G.L α 0 1 - star Complex.I * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-Complex.I) * G.L α 0 1 - star (-Complex.I) * G.L α 1 0)))).re =
      4 * c * G.branchDriftDiff pIdx := by
    have hsum :
        (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (1 : ℂ) * G.L α 0 1 - star (1 : ℂ) * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-1 : ℂ) * G.L α 0 1 - star (-1 : ℂ) * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + Complex.I * G.L α 0 1 - star Complex.I * G.L α 1 0))) +
          (∑ α : A, G.D1 pIdx α *
            star ((c : ℂ) * ((G.L α 0 0 - G.L α 1 1) + (-Complex.I) * G.L α 0 1 - star (-Complex.I) * G.L α 1 0))) =
        ((4 * c : ℝ) : ℂ) * ∑ α : A, G.D1 pIdx α * star (G.L α 0 0 - G.L α 1 1) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      simp only [star_mul', star_add, star_sub, star_neg, star_one, Complex.star_def,
        Complex.conj_I, Complex.conj_ofReal]
      push_cast
      ring
    rw [hsum, branchDriftDiff_eq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero]
  rw [hD0_avg, hD1_avg] at htot
  linarith

theorem twoMass_newtonian_jitter_decoherence_bound
    {C A : Type} [Fintype C] [DecidableEq C] [Fintype A]
    (G : ContinuousCQGenerator (Fin 2) C A) (pIdx : C)
    (G_N m₁ m₂ r₀ Δx : ℝ)
    (hCP : G.IsConditionallyCompletelyPositive)
    (hH : G.H.IsHermitian)
    (hD0 : G.D0.IsHermitian)
    (hGN : 0 < G_N) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hr₀ : 0 < r₀) (hΔx : 0 < Δx)
    (hForce : G.branchDriftDiff pIdx = m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) :
    let Δa := newtonianAccelDiff G_N m₁ r₀ Δx
    0 < Δa ∧
    0 < G.branchDriftDiff pIdx ∧
    0 < G.D2 pIdx pIdx ∧
    0 < G.branchDecoherenceRate ∧
    Δa = G_N * m₁ * Δx * (2 * r₀ + Δx) / (r₀ ^ 2 * (r₀ + Δx) ^ 2) ∧
    (m₂ * Δa) ^ 2 / 8 ≤ G.D2 pIdx pIdx * G.branchDecoherenceRate ∧
    Δa ^ 2 / 8 ≤ (G.D2 pIdx pIdx / m₂ ^ 2) * G.branchDecoherenceRate := by
  dsimp only
  have hΔa_eq : newtonianAccelDiff G_N m₁ r₀ Δx =
      G_N * m₁ * Δx * (2 * r₀ + Δx) / (r₀ ^ 2 * (r₀ + Δx) ^ 2) :=
    newtonianAccelDiff_eq G_N m₁ r₀ Δx hr₀ hΔx
  have hΔa_pos : 0 < newtonianAccelDiff G_N m₁ r₀ Δx := by
    rw [hΔa_eq]
    positivity
  have hF_pos : 0 < G.branchDriftDiff pIdx := by
    rw [hForce]
    exact mul_pos hm₂ hΔa_pos
  have hD2_nn : 0 ≤ G.D2 pIdx pIdx := by
    have h := twoMass_quadratic_ineq G pIdx hCP hH hD0 1 0
    linarith
  have hΓ_nn : 0 ≤ G.branchDecoherenceRate := by
    have h := twoMass_quadratic_ineq G pIdx hCP hH hD0 0 1
    linarith
  have hD2_pos : 0 < G.D2 pIdx pIdx := by
    by_contra hle
    push Not at hle
    have h0 : G.D2 pIdx pIdx = 0 := le_antisymm hle hD2_nn
    have h := twoMass_quadratic_ineq G pIdx hCP hH hD0
      ((G.branchDecoherenceRate + 1) / G.branchDriftDiff pIdx) 1
    rw [h0] at h
    have hcancel : (G.branchDecoherenceRate + 1) / G.branchDriftDiff pIdx * 1 *
        G.branchDriftDiff pIdx = G.branchDecoherenceRate + 1 := by
      rw [mul_one]
      exact div_mul_cancel₀ _ hF_pos.ne'
    linarith
  have hΓ_pos : 0 < G.branchDecoherenceRate := by
    by_contra hle
    push Not at hle
    have h0 : G.branchDecoherenceRate = 0 := le_antisymm hle hΓ_nn
    have h := twoMass_quadratic_ineq G pIdx hCP hH hD0
      1 ((2 * G.D2 pIdx pIdx + 1) / G.branchDriftDiff pIdx)
    rw [h0] at h
    have hcancel : 1 * ((2 * G.D2 pIdx pIdx + 1) / G.branchDriftDiff pIdx) *
        G.branchDriftDiff pIdx = 2 * G.D2 pIdx pIdx + 1 := by
      rw [one_mul]
      exact div_mul_cancel₀ _ hF_pos.ne'
    linarith
  have hbound : (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) ^ 2 / 8 ≤
      G.D2 pIdx pIdx * G.branchDecoherenceRate := by
    have h := twoMass_quadratic_ineq G pIdx hCP hH hD0
      (G.branchDriftDiff pIdx) (4 * G.D2 pIdx pIdx)
    rw [hForce] at h
    have hfac : 2 * (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) ^ 2 * G.D2 pIdx pIdx -
        (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) * (4 * G.D2 pIdx pIdx) *
          (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) +
        (4 * G.D2 pIdx pIdx) ^ 2 * G.branchDecoherenceRate =
        2 * G.D2 pIdx pIdx *
          (8 * G.D2 pIdx pIdx * G.branchDecoherenceRate -
            (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) ^ 2) := by ring
    rw [hfac] at h
    have hnonneg : 0 ≤ 8 * G.D2 pIdx pIdx * G.branchDecoherenceRate -
        (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) ^ 2 := by nlinarith
    linarith
  have hbound_accel : newtonianAccelDiff G_N m₁ r₀ Δx ^ 2 / 8 ≤
      (G.D2 pIdx pIdx / m₂ ^ 2) * G.branchDecoherenceRate := by
    have hm2sq : 0 < m₂ ^ 2 := sq_pos_of_pos hm₂
    have h1 := div_le_div_of_nonneg_right hbound hm2sq.le
    have hlhs : (m₂ * newtonianAccelDiff G_N m₁ r₀ Δx) ^ 2 / 8 / m₂ ^ 2 =
        newtonianAccelDiff G_N m₁ r₀ Δx ^ 2 / 8 := by
      field_simp [hm2sq.ne']
    have hrhs : G.D2 pIdx pIdx * G.branchDecoherenceRate / m₂ ^ 2 =
        (G.D2 pIdx pIdx / m₂ ^ 2) * G.branchDecoherenceRate := by ring
    rwa [hlhs, hrhs] at h1
  exact ⟨hΔa_pos, hF_pos, hD2_pos, hΓ_pos, hΔa_eq, hbound, hbound_accel⟩

end TwoMassWitness

section WitnessesAndNegativeControls

def branchZeroProj : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![(1 : ℂ), 0], ![0, 0]]

def saturatingTwoMassGenerator (D2_val ΔF : ℝ) :
    ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1) where
  H := 0
  v := 0
  L := fun _ => branchZeroProj
  D0 := Matrix.of ![![(((ΔF ^ 2 / (4 * D2_val)) : ℝ) : ℂ)]]
  D1 := Matrix.of ![![((ΔF : ℝ) : ℂ)]]
  D2 := Matrix.of ![![D2_val]]

def subthresholdTwoMassGenerator (D2_val ΔF : ℝ) :
    ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1) where
  H := 0
  v := 0
  L := fun _ => branchZeroProj
  D0 := Matrix.of ![![(((ΔF ^ 2 / (8 * D2_val)) : ℝ) : ℂ)]]
  D1 := Matrix.of ![![((ΔF : ℝ) : ℂ)]]
  D2 := Matrix.of ![![D2_val]]

def zeroCouplingTwoMassGenerator :
    ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1) where
  H := 0
  v := 0
  L := fun _ => branchZeroProj
  D0 := 0
  D1 := 0
  D2 := 0

private lemma branchZeroProj_indep
    (G : ContinuousCQGenerator (Fin 2) (Fin 1) (Fin 1))
    (hL : G.L = fun _ => branchZeroProj) :
    G.CouplingIndepOfIdentity := by
  intro c₀ c h α
  fin_cases α
  have h11 := congrFun₂ h 1 1
  simp only [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_one,
    Matrix.one_apply, Matrix.zero_apply, hL, branchZeroProj, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, smul_eq_mul, ite_true, mul_one, mul_zero,
    add_zero] at h11
  have h00 := congrFun₂ h 0 0
  simp only [Matrix.add_apply, Matrix.smul_apply, Fin.sum_univ_one,
    Matrix.one_apply, Matrix.zero_apply, hL, branchZeroProj, Matrix.of_apply,
    Matrix.cons_val_zero, smul_eq_mul, ite_true, mul_one, h11, zero_add] at h00
  exact h00

theorem continuousCQ_witnesses_and_negative_controls
    (D2_val G_N m₁ m₂ r₀ Δx : ℝ)
    (hD2 : 0 < D2_val) (hGN : 0 < G_N) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hr₀ : 0 < r₀) (hΔx : 0 < Δx) :
    let Δa := newtonianAccelDiff G_N m₁ r₀ Δx
    let S := saturatingTwoMassGenerator D2_val (m₂ * Δa)
    let N := subthresholdTwoMassGenerator D2_val (m₂ * Δa)
    let Z := zeroCouplingTwoMassGenerator
    (S.IsConditionallyCompletelyPositive ∧
      S.D2.IsSymm ∧ S.H.IsHermitian ∧ S.D0.IsHermitian ∧ S.CouplingIndepOfIdentity ∧
      S.branchDriftDiff 0 = m₂ * Δa ∧
      0 < S.D2 0 0 ∧ 0 < (S.D0 0 0).re ∧ 0 < S.branchDecoherenceRate ∧
      S.D2 0 0 * (S.D0 0 0).re = ‖S.D1 0 0‖ ^ 2 / 4 ∧
      S.D2 0 0 * S.branchDecoherenceRate = (m₂ * Δa) ^ 2 / 8 ∧
      (S.D2 0 0 / m₂ ^ 2) * S.branchDecoherenceRate = Δa ^ 2 / 8) ∧
    (¬ N.IsConditionallyCompletelyPositive ∧
      ¬ N.tradeoffBlock.PosSemidef ∧
      N.D2.IsSymm ∧ N.H.IsHermitian ∧ N.D0.IsHermitian ∧ N.CouplingIndepOfIdentity ∧
      N.branchDriftDiff 0 = m₂ * Δa ∧
      0 < N.D2 0 0 ∧ 0 < (N.D0 0 0).re ∧ 0 < N.branchDecoherenceRate ∧
      N.D2 0 0 * (N.D0 0 0).re < ‖N.D1 0 0‖ ^ 2 / 4 ∧
      N.D2 0 0 * N.branchDecoherenceRate < (m₂ * Δa) ^ 2 / 8) ∧
    (Z.IsConditionallyCompletelyPositive ∧
      Z.D2.IsSymm ∧ Z.H.IsHermitian ∧ Z.D0.IsHermitian ∧ Z.CouplingIndepOfIdentity ∧
      newtonianAccelDiff G_N m₁ r₀ 0 = 0 ∧
      Z.branchDriftDiff 0 = m₂ * newtonianAccelDiff G_N m₁ r₀ 0 ∧
      Z.D2 0 0 = 0 ∧ Z.branchDecoherenceRate = 0) := by
  dsimp only
  let Δa := newtonianAccelDiff G_N m₁ r₀ Δx
  let ΔF := m₂ * Δa
  let S := saturatingTwoMassGenerator D2_val ΔF
  let N := subthresholdTwoMassGenerator D2_val ΔF
  let Z := zeroCouplingTwoMassGenerator
  have hΔa_eq : Δa = G_N * m₁ * Δx * (2 * r₀ + Δx) / (r₀ ^ 2 * (r₀ + Δx) ^ 2) :=
    newtonianAccelDiff_eq G_N m₁ r₀ Δx hr₀ hΔx
  have hΔa_pos : 0 < Δa := by rw [hΔa_eq]; positivity
  have hΔF_pos : 0 < ΔF := mul_pos hm₂ hΔa_pos
  have hS_symm : S.D2.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hS_H : S.H.IsHermitian := by simp [S, saturatingTwoMassGenerator]
  have hS_D0H : S.D0.IsHermitian := by
    ext i j; fin_cases i; fin_cases j
    simp [S, saturatingTwoMassGenerator, Matrix.conjTranspose_apply]
  have hS_indep : S.CouplingIndepOfIdentity := branchZeroProj_indep S rfl
  have hS_psd : S.tradeoffBlock.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext r c
      cases r with
      | inl i =>
        cases c with
        | inl j =>
          fin_cases i; fin_cases j
          simp [S, saturatingTwoMassGenerator, ContinuousCQGenerator.tradeoffBlock,
            ContinuousCQGenerator.D2Complex, Matrix.conjTranspose_apply]
        | inr β =>
          fin_cases i; fin_cases β
          simp [S, saturatingTwoMassGenerator, ContinuousCQGenerator.tradeoffBlock,
            Matrix.conjTranspose_apply]
      | inr α =>
        cases c with
        | inl j =>
          fin_cases α; fin_cases j
          simp [S, saturatingTwoMassGenerator, ContinuousCQGenerator.tradeoffBlock,
            Matrix.conjTranspose_apply]
        | inr β =>
          fin_cases α; fin_cases β
          simp [S, saturatingTwoMassGenerator, ContinuousCQGenerator.tradeoffBlock,
            Matrix.conjTranspose_apply]
    · intro w
      let x : ℂ := w (Sum.inl 0)
      let y : ℂ := w (Sum.inr 0)
      let v : ℂ := ((Real.sqrt D2_val : ℝ) : ℂ) * x +
        (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) * y
      have hsq : ((Real.sqrt D2_val : ℝ) : ℂ) * ((Real.sqrt D2_val : ℝ) : ℂ) = (D2_val : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD2.le]
      have hsq_pos : 0 < Real.sqrt D2_val := Real.sqrt_pos.mpr hD2
      have hcalc : star w ⬝ᵥ S.tradeoffBlock *ᵥ w = star v * v := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_one,
          Pi.star_apply, ContinuousCQGenerator.tradeoffBlock, ContinuousCQGenerator.D2Complex,
          S, saturatingTwoMassGenerator, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply,
          Matrix.smul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero,
          smul_eq_mul, star_mul', Complex.star_def, Complex.conj_ofReal]
        have h2s : (starRingEnd ℂ) ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
          have : ((2 : ℂ)⁻¹) = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by norm_num
          rw [this, Complex.conj_ofReal]
        rw [h2s]
        have hv : star v * v =
            ((D2_val : ℂ)) * ((starRingEnd ℂ) x * x) +
            ((2 : ℂ)⁻¹ * (ΔF : ℂ)) * ((starRingEnd ℂ) x * y) +
            ((2 : ℂ)⁻¹ * (ΔF : ℂ)) * ((starRingEnd ℂ) y * x) +
            (((ΔF ^ 2 / (4 * D2_val)) : ℝ) : ℂ) * ((starRingEnd ℂ) y * y) := by
          simp only [v, Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
          have h1 : (Real.sqrt D2_val : ℝ) * (ΔF / (2 * Real.sqrt D2_val)) = ΔF / 2 := by
            field_simp [hsq_pos.ne']
          have h2 : (ΔF / (2 * Real.sqrt D2_val)) * (ΔF / (2 * Real.sqrt D2_val)) =
              ΔF ^ 2 / (4 * D2_val) := by
            have hsq' : Real.sqrt D2_val ^ 2 = D2_val := Real.sq_sqrt hD2.le
            field_simp [hsq_pos.ne']
            rw [hsq']
            ring
          have h1c : ((Real.sqrt D2_val : ℝ) : ℂ) * (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) =
              (2 : ℂ)⁻¹ * (ΔF : ℂ) := by
            rw [← Complex.ofReal_mul, h1]
            push_cast; ring
          have h2c : (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) *
              (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) =
              (((ΔF ^ 2 / (4 * D2_val)) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, h2]
          calc (((Real.sqrt D2_val : ℝ) : ℂ) * (starRingEnd ℂ) x +
                (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) * (starRingEnd ℂ) y) *
                (((Real.sqrt D2_val : ℝ) : ℂ) * x +
                (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) * y)
              = (((Real.sqrt D2_val : ℝ) : ℂ) * ((Real.sqrt D2_val : ℝ) : ℂ)) *
                  ((starRingEnd ℂ) x * x) +
                (((Real.sqrt D2_val : ℝ) : ℂ) * (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ)) *
                  ((starRingEnd ℂ) x * y) +
                (((Real.sqrt D2_val : ℝ) : ℂ) * (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ)) *
                  ((starRingEnd ℂ) y * x) +
                ((((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ) *
                  (((ΔF / (2 * Real.sqrt D2_val)) : ℝ) : ℂ)) *
                  ((starRingEnd ℂ) y * y) := by ring
            _ = _ := by rw [hsq, h1c, h2c]
        rw [show (starRingEnd ℂ) v * v = star v * v from rfl, hv]
        change (starRingEnd ℂ) x * ((D2_val : ℂ) * x + (2 : ℂ)⁻¹ * (ΔF : ℂ) * y) +
          (starRingEnd ℂ) y * ((2 : ℂ)⁻¹ * (ΔF : ℂ) * x + (((ΔF ^ 2 / (4 * D2_val)) : ℝ) : ℂ) * y) = _
        ring
      rw [hcalc, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.le_def,
        Complex.zero_re, Complex.zero_im, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨sq_nonneg ‖v‖, rfl⟩
  have hS_cp : S.IsConditionallyCompletelyPositive :=
    (continuousCQ_ccp_iff_block_psd_and_tradeoffs S hS_symm hS_indep).1.mpr hS_psd
  have hS_drift : S.branchDriftDiff 0 = ΔF := by
    rw [branchDriftDiff_eq]
    simp [S, saturatingTwoMassGenerator, branchZeroProj]
  have hS_D2 : S.D2 0 0 = D2_val := rfl
  have hS_D0re : (S.D0 0 0).re = ΔF ^ 2 / (4 * D2_val) := by
    change (((ΔF ^ 2 / (4 * D2_val) : ℝ) : ℂ)).re = ΔF ^ 2 / (4 * D2_val)
    exact Complex.ofReal_re _
  have hS_D1norm : ‖S.D1 0 0‖ = ΔF := by
    simp [S, saturatingTwoMassGenerator, Real.norm_of_nonneg hΔF_pos.le]
  have hS_rate : S.branchDecoherenceRate = ΔF ^ 2 / (8 * D2_val) := by
    rw [branchDecoherenceRate_eq S hS_H hS_D0H]
    simp only [Fin.sum_univ_one, S, saturatingTwoMassGenerator, branchZeroProj, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, star_one, mul_one, zero_mul, add_zero,
      Complex.ofReal_re]
    ring
  have hS_part : S.IsConditionallyCompletelyPositive ∧
      S.D2.IsSymm ∧ S.H.IsHermitian ∧ S.D0.IsHermitian ∧ S.CouplingIndepOfIdentity ∧
      S.branchDriftDiff 0 = ΔF ∧
      0 < S.D2 0 0 ∧ 0 < (S.D0 0 0).re ∧ 0 < S.branchDecoherenceRate ∧
      S.D2 0 0 * (S.D0 0 0).re = ‖S.D1 0 0‖ ^ 2 / 4 ∧
      S.D2 0 0 * S.branchDecoherenceRate = ΔF ^ 2 / 8 ∧
      (S.D2 0 0 / m₂ ^ 2) * S.branchDecoherenceRate = Δa ^ 2 / 8 := by
    refine ⟨hS_cp, hS_symm, hS_H, hS_D0H, hS_indep, hS_drift, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hS_D2]; exact hD2
    · rw [hS_D0re]; positivity
    · rw [hS_rate]; positivity
    · rw [hS_D2, hS_D0re, hS_D1norm]; field_simp [hD2.ne']
    · rw [hS_D2, hS_rate]; field_simp [hD2.ne']
    · rw [hS_D2, hS_rate]; simp only [ΔF]; field_simp [hD2.ne', hm₂.ne']
  have hN_symm : N.D2.IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hN_H : N.H.IsHermitian := by simp [N, subthresholdTwoMassGenerator]
  have hN_D0H : N.D0.IsHermitian := by
    ext i j; fin_cases i; fin_cases j
    simp [N, subthresholdTwoMassGenerator, Matrix.conjTranspose_apply]
  have hN_indep : N.CouplingIndepOfIdentity := branchZeroProj_indep N rfl
  have hN_drift : N.branchDriftDiff 0 = ΔF := by
    rw [branchDriftDiff_eq]
    simp [N, subthresholdTwoMassGenerator, branchZeroProj]
  have hN_D2 : N.D2 0 0 = D2_val := rfl
  have hN_D0re : (N.D0 0 0).re = ΔF ^ 2 / (8 * D2_val) := by
    change (((ΔF ^ 2 / (8 * D2_val) : ℝ) : ℂ)).re = ΔF ^ 2 / (8 * D2_val)
    exact Complex.ofReal_re _
  have hN_D1norm : ‖N.D1 0 0‖ = ΔF := by
    simp [N, subthresholdTwoMassGenerator, Real.norm_of_nonneg hΔF_pos.le]
  have hN_rate : N.branchDecoherenceRate = ΔF ^ 2 / (16 * D2_val) := by
    rw [branchDecoherenceRate_eq N hN_H hN_D0H]
    simp only [Fin.sum_univ_one, N, subthresholdTwoMassGenerator, branchZeroProj, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero, star_one, mul_one, zero_mul, add_zero,
      Complex.ofReal_re]
    ring
  have hN_strict1 : N.D2 0 0 * (N.D0 0 0).re < ‖N.D1 0 0‖ ^ 2 / 4 := by
    rw [hN_D2, hN_D0re, hN_D1norm]
    have hmul : D2_val * (ΔF ^ 2 / (8 * D2_val)) = ΔF ^ 2 / 8 := by field_simp [hD2.ne']
    rw [hmul]
    have hsq : 0 < ΔF ^ 2 := sq_pos_of_pos hΔF_pos
    linarith
  have hN_strict2 : N.D2 0 0 * N.branchDecoherenceRate < ΔF ^ 2 / 8 := by
    rw [hN_D2, hN_rate]
    have hmul : D2_val * (ΔF ^ 2 / (16 * D2_val)) = ΔF ^ 2 / 16 := by field_simp [hD2.ne']
    rw [hmul]
    have hsq : 0 < ΔF ^ 2 := sq_pos_of_pos hΔF_pos
    linarith
  have hN_not_cp : ¬ N.IsConditionallyCompletelyPositive := by
    intro hNcp
    have hbound := ((continuousCQ_ccp_iff_block_psd_and_tradeoffs N hN_symm hN_indep).2 hNcp).2.2.1 0 0
    linarith [hbound.2.2]
  have hN_not_psd : ¬ N.tradeoffBlock.PosSemidef := fun hpsd =>
    hN_not_cp ((continuousCQ_ccp_iff_block_psd_and_tradeoffs N hN_symm hN_indep).1.mpr hpsd)
  have hN_part : ¬ N.IsConditionallyCompletelyPositive ∧
      ¬ N.tradeoffBlock.PosSemidef ∧
      N.D2.IsSymm ∧ N.H.IsHermitian ∧ N.D0.IsHermitian ∧ N.CouplingIndepOfIdentity ∧
      N.branchDriftDiff 0 = ΔF ∧
      0 < N.D2 0 0 ∧ 0 < (N.D0 0 0).re ∧ 0 < N.branchDecoherenceRate ∧
      N.D2 0 0 * (N.D0 0 0).re < ‖N.D1 0 0‖ ^ 2 / 4 ∧
      N.D2 0 0 * N.branchDecoherenceRate < ΔF ^ 2 / 8 := by
    refine ⟨hN_not_cp, hN_not_psd, hN_symm, hN_H, hN_D0H, hN_indep, hN_drift, ?_, ?_, ?_,
      hN_strict1, hN_strict2⟩
    · rw [hN_D2]; exact hD2
    · rw [hN_D0re]; positivity
    · rw [hN_rate]; positivity
  have hZ_symm : Z.D2.IsSymm := by ext i j; simp [Z, zeroCouplingTwoMassGenerator]
  have hZ_H : Z.H.IsHermitian := by simp [Z, zeroCouplingTwoMassGenerator]
  have hZ_D0H : Z.D0.IsHermitian := by simp [Z, zeroCouplingTwoMassGenerator]
  have hZ_indep : Z.CouplingIndepOfIdentity := branchZeroProj_indep Z rfl
  have hZ_psd : Z.tradeoffBlock.PosSemidef := by
    have h0 : Z.tradeoffBlock = 0 := by
      ext r c
      cases r <;> cases c <;>
        simp [Z, zeroCouplingTwoMassGenerator, ContinuousCQGenerator.tradeoffBlock,
          ContinuousCQGenerator.D2Complex]
    rw [h0]
    exact Matrix.PosSemidef.zero
  have hZ_cp : Z.IsConditionallyCompletelyPositive :=
    (continuousCQ_ccp_iff_block_psd_and_tradeoffs Z hZ_symm hZ_indep).1.mpr hZ_psd
  have hZ_accel0 : newtonianAccelDiff G_N m₁ r₀ 0 = 0 := by
    simp [newtonianAccelDiff]
  have hZ_drift : Z.branchDriftDiff 0 = m₂ * newtonianAccelDiff G_N m₁ r₀ 0 := by
    rw [hZ_accel0, mul_zero, branchDriftDiff_eq]
    simp [Z, zeroCouplingTwoMassGenerator]
  have hZ_D2 : Z.D2 0 0 = 0 := rfl
  have hZ_rate : Z.branchDecoherenceRate = 0 := by
    rw [branchDecoherenceRate_eq Z hZ_H hZ_D0H]
    simp [Z, zeroCouplingTwoMassGenerator]
  exact ⟨hS_part, hN_part,
    ⟨hZ_cp, hZ_symm, hZ_H, hZ_D0H, hZ_indep, hZ_accel0, hZ_drift, hZ_D2, hZ_rate⟩⟩

end WitnessesAndNegativeControls

assert_no_sorry continuousCQ_ccp_iff_block_psd_and_tradeoffs
assert_no_sorry twoMass_newtonian_jitter_decoherence_bound
assert_no_sorry continuousCQ_witnesses_and_negative_controls

assert_pure_kernel continuousCQ_ccp_iff_block_psd_and_tradeoffs
assert_pure_kernel twoMass_newtonian_jitter_decoherence_bound
assert_pure_kernel continuousCQ_witnesses_and_negative_controls

assert_statement_coupled continuousCQ_ccp_iff_block_psd_and_tradeoffs
  [ContinuousCQGenerator.IsConditionallyCompletelyPositive, ContinuousCQGenerator.tradeoffBlock,
   ContinuousCQGenerator.D2Complex, ContinuousCQGenerator.CouplingIndepOfIdentity]
assert_statement_coupled twoMass_newtonian_jitter_decoherence_bound
  [ContinuousCQGenerator.IsConditionallyCompletelyPositive, ContinuousCQGenerator.branchDriftDiff,
   ContinuousCQGenerator.branchDecoherenceRate, newtonianAccelDiff]
assert_statement_coupled continuousCQ_witnesses_and_negative_controls
  [ContinuousCQGenerator.IsConditionallyCompletelyPositive, ContinuousCQGenerator.tradeoffBlock,
   saturatingTwoMassGenerator, subthresholdTwoMassGenerator, zeroCouplingTwoMassGenerator,
   newtonianAccelDiff]

end PhysProof.Physics.QuantumGravity.ContinuousClassicalQuantumTradeoff
