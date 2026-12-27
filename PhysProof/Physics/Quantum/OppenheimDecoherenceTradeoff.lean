import PhysProof.QuantumInfo.Channel
import Mathlib.LinearAlgebra.Matrix.Block
import PhysProof.Util.AssertPureKernel

/-! CQ Decoherence-Diffusion Trade-Off — D₁D₀⁻¹D₁ᴴ ≤ 2D₂ for finitely many jumps with positive rate matrices; D₀ is the sum of the rates, D₂ half their second moment. No time evolution, no fields, no gravity. -/

set_option linter.style.longLine false
set_option linter.unusedFintypeInType false
set_option linter.unusedDecidableInType false

noncomputable section

open scoped BigOperators ComplexOrder Matrix

namespace PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff

section Helpers

private theorem elim_dotProduct_elim {m n : Type*} [Fintype m] [Fintype n]
    (a₁ b₁ : m → ℂ) (a₂ b₂ : n → ℂ) :
    Sum.elim a₁ a₂ ⬝ᵥ Sum.elim b₁ b₂ = a₁ ⬝ᵥ b₁ + a₂ ⬝ᵥ b₂ := by
  simp [dotProduct, Fintype.sum_sum_type]

private theorem single_dotProduct_mulVec_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (p : ι) :
    star (Pi.single p (1 : ℂ) : ι → ℂ) ⬝ᵥ M *ᵥ (Pi.single p (1 : ℂ) : ι → ℂ) = M p p := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
  have hrow : ∀ x : ι, (∑ y : ι, M x y * (Pi.single p (1 : ℂ) : ι → ℂ) y) = M x p := fun x => by
    have : ∀ y : ι, M x y * (Pi.single p (1 : ℂ) : ι → ℂ) y = if y = p then M x p else 0 := fun y => by
      by_cases hy : y = p
      · subst hy; simp
      · simp [hy]
    simp_rw [this]
    simp
  simp_rw [hrow]
  have hcol : ∀ x : ι, star ((Pi.single p (1 : ℂ) : ι → ℂ) x) * M x p = if x = p then M p p else 0 := fun x => by
    by_cases hx : x = p
    · subst hx; simp
    · simp [hx]
  simp_rw [hcol]
  simp

private theorem mulVec_single_apply {m n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix m n ℂ) (p : m) (α : n) :
    (M *ᵥ (Pi.single α (1 : ℂ) : n → ℂ)) p = M p α := by
  simp only [Matrix.mulVec, dotProduct]
  have : ∀ y : n, M p y * (Pi.single α (1 : ℂ) : n → ℂ) y = if y = α then M p α else 0 := fun y => by
    by_cases hy : y = α
    · subst hy; simp
    · simp [hy]
  simp_rw [this]
  simp

end Helpers

section CQKramersMoyal

variable {ι αIdx μIdx iIdx : Type*}
  [Fintype ι] [Fintype αIdx] [Fintype μIdx] [Fintype iIdx]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure RawCQJumpData (ι αIdx μIdx iIdx : Type*)
    [Fintype ι] [Fintype αIdx] [Fintype μIdx] [Fintype iIdx] where
  embed : αIdx ↪ μIdx
  jump : ι → (iIdx → ℝ)
  rate : ι → Matrix μIdx μIdx ℂ

def RawCQJumpData.D0 (R : RawCQJumpData ι αIdx μIdx iIdx) : Matrix αIdx αIdx ℂ :=
  Matrix.of fun α β => ∑ ω : ι, R.rate ω (R.embed α) (R.embed β)

def RawCQJumpData.D1 (R : RawCQJumpData ι αIdx μIdx iIdx) :
    Matrix (μIdx × iIdx) αIdx ℂ :=
  Matrix.of fun p β => ∑ ω : ι, ((R.jump ω p.2 : ℝ) : ℂ) * R.rate ω p.1 (R.embed β)

def RawCQJumpData.D2 (R : RawCQJumpData ι αIdx μIdx iIdx) :
    Matrix (μIdx × iIdx) (μIdx × iIdx) ℂ :=
  Matrix.of fun p q =>
    ((2 : ℂ)⁻¹) * ∑ ω : ι,
      ((R.jump ω p.2 : ℝ) : ℂ) * ((R.jump ω q.2 : ℝ) : ℂ) * R.rate ω p.1 q.1

def RawCQJumpData.tradeoffBlock (R : RawCQJumpData ι αIdx μIdx iIdx) :
    Matrix ((μIdx × iIdx) ⊕ αIdx) ((μIdx × iIdx) ⊕ αIdx) ℂ :=
  Matrix.fromBlocks ((2 : ℂ) • R.D2) R.D1 R.D1ᴴ R.D0

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure CQJumpKernel (ι αIdx μIdx iIdx : Type*)
    [Fintype ι] [Fintype αIdx] [Fintype μIdx] [Fintype iIdx]
    extends RawCQJumpData ι αIdx μIdx iIdx where
  rate_psd : ∀ ω : ι, (rate ω).PosSemidef

private def CQJumpKernel.jumpCongruence [DecidableEq μIdx]
    (K : CQJumpKernel ι αIdx μIdx iIdx) (ω : ι) :
    Matrix μIdx ((μIdx × iIdx) ⊕ αIdx) ℂ :=
  Matrix.of fun μ col =>
    match col with
    | Sum.inl (ν, i) => if μ = ν then ((K.jump ω i : ℝ) : ℂ) else 0
    | Sum.inr α => if μ = K.embed α then 1 else 0

private theorem CQJumpKernel.tradeoffBlock_eq_sum_congruence [DecidableEq μIdx]
    (K : CQJumpKernel ι αIdx μIdx iIdx) :
    K.tradeoffBlock = ∑ ω : ι, (K.jumpCongruence ω)ᴴ * K.rate ω * K.jumpCongruence ω := by
  ext r c
  rw [Matrix.sum_apply]
  have hmul : ∀ ω : ι,
      ((K.jumpCongruence ω)ᴴ * K.rate ω * K.jumpCongruence ω) r c =
      match r, c with
      | Sum.inl (μ, i), Sum.inl (ν, j) =>
          ((K.jump ω i : ℝ) : ℂ) * ((K.jump ω j : ℝ) : ℂ) * K.rate ω μ ν
      | Sum.inl (μ, i), Sum.inr β =>
          ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ (K.embed β)
      | Sum.inr α, Sum.inl (ν, j) =>
          ((K.jump ω j : ℝ) : ℂ) * K.rate ω (K.embed α) ν
      | Sum.inr α, Sum.inr β =>
          K.rate ω (K.embed α) (K.embed β) := fun ω => by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, CQJumpKernel.jumpCongruence,
      Matrix.of_apply]
    cases r with
    | inl p =>
      rcases p with ⟨μ, i⟩
      cases c with
      | inl q =>
        rcases q with ⟨ν, j⟩
        have h1 : ∀ y : μIdx,
            (∑ x : μIdx, star (if x = μ then ((K.jump ω i : ℝ) : ℂ) else 0) * K.rate ω x y) =
            ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ y := fun y => by
          have : ∀ x : μIdx, star (if x = μ then ((K.jump ω i : ℝ) : ℂ) else 0) * K.rate ω x y =
              if x = μ then ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ y else 0 := fun x => by
            by_cases hx : x = μ
            · subst hx; simp
            · simp [hx]
          simp_rw [this]
          simp
        simp_rw [h1]
        have h2 : ∀ y : μIdx,
            ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ y * (if y = ν then ((K.jump ω j : ℝ) : ℂ) else 0) =
            if y = ν then ((K.jump ω i : ℝ) : ℂ) * ((K.jump ω j : ℝ) : ℂ) * K.rate ω μ ν else 0 := fun y => by
          by_cases hy : y = ν
          · subst hy; simp; ring
          · simp [hy]
        simp_rw [h2]
        simp
      | inr β =>
        have h1 : ∀ y : μIdx,
            (∑ x : μIdx, star (if x = μ then ((K.jump ω i : ℝ) : ℂ) else 0) * K.rate ω x y) =
            ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ y := fun y => by
          have : ∀ x : μIdx, star (if x = μ then ((K.jump ω i : ℝ) : ℂ) else 0) * K.rate ω x y =
              if x = μ then ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ y else 0 := fun x => by
            by_cases hx : x = μ
            · subst hx; simp
            · simp [hx]
          simp_rw [this]
          simp
        simp_rw [h1]
        have h2 : ∀ y : μIdx,
            ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ y * (if y = K.embed β then (1 : ℂ) else 0) =
            if y = K.embed β then ((K.jump ω i : ℝ) : ℂ) * K.rate ω μ (K.embed β) else 0 := fun y => by
          by_cases hy : y = K.embed β
          · subst hy; simp
          · simp [hy]
        simp_rw [h2]
        simp
    | inr α =>
      cases c with
      | inl q =>
        rcases q with ⟨ν, j⟩
        have h1 : ∀ y : μIdx,
            (∑ x : μIdx, star (if x = K.embed α then (1 : ℂ) else 0) * K.rate ω x y) =
            K.rate ω (K.embed α) y := fun y => by
          have : ∀ x : μIdx, star (if x = K.embed α then (1 : ℂ) else 0) * K.rate ω x y =
              if x = K.embed α then K.rate ω (K.embed α) y else 0 := fun x => by
            by_cases hx : x = K.embed α
            · subst hx; simp
            · simp [hx]
          simp_rw [this]
          simp
        simp_rw [h1]
        have h2 : ∀ y : μIdx,
            K.rate ω (K.embed α) y * (if y = ν then ((K.jump ω j : ℝ) : ℂ) else 0) =
            if y = ν then ((K.jump ω j : ℝ) : ℂ) * K.rate ω (K.embed α) ν else 0 := fun y => by
          by_cases hy : y = ν
          · subst hy; simp [mul_comm]
          · simp [hy]
        simp_rw [h2]
        simp
      | inr β =>
        have h1 : ∀ y : μIdx,
            (∑ x : μIdx, star (if x = K.embed α then (1 : ℂ) else 0) * K.rate ω x y) =
            K.rate ω (K.embed α) y := fun y => by
          have : ∀ x : μIdx, star (if x = K.embed α then (1 : ℂ) else 0) * K.rate ω x y =
              if x = K.embed α then K.rate ω (K.embed α) y else 0 := fun x => by
            by_cases hx : x = K.embed α
            · subst hx; simp
            · simp [hx]
          simp_rw [this]
          simp
        simp_rw [h1]
        have h2 : ∀ y : μIdx,
            K.rate ω (K.embed α) y * (if y = K.embed β then (1 : ℂ) else 0) =
            if y = K.embed β then K.rate ω (K.embed α) (K.embed β) else 0 := fun y => by
          by_cases hy : y = K.embed β
          · subst hy; simp
          · simp [hy]
        simp_rw [h2]
        simp
  simp_rw [hmul]
  cases r with
  | inl p =>
    rcases p with ⟨μ, i⟩
    cases c with
    | inl q =>
      rcases q with ⟨ν, j⟩
      simp only [RawCQJumpData.tradeoffBlock, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply,
        RawCQJumpData.D2, Matrix.of_apply, smul_eq_mul]
      ring
    | inr β =>
      simp [RawCQJumpData.tradeoffBlock, RawCQJumpData.D1]
  | inr α =>
    cases c with
    | inl q =>
      rcases q with ⟨ν, j⟩
      simp only [RawCQJumpData.tradeoffBlock, Matrix.fromBlocks_apply₂₁, Matrix.conjTranspose_apply,
        RawCQJumpData.D1, Matrix.of_apply, star_sum, star_mul', Complex.star_def,
        Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun ω _ => ?_
      have hH := (K.rate_psd ω).isHermitian
      have hent : (starRingEnd ℂ) (K.rate ω ν (K.embed α)) = K.rate ω (K.embed α) ν := by
        simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun₂ hH.eq (K.embed α) ν
      rw [hent, mul_comm]
    | inr β =>
      simp [RawCQJumpData.tradeoffBlock, RawCQJumpData.D0]

theorem CQJumpKernel.tradeoffBlock_posSemidef (K : CQJumpKernel ι αIdx μIdx iIdx) :
    K.tradeoffBlock.PosSemidef := by
  classical
  rw [K.tradeoffBlock_eq_sum_congruence]
  exact Matrix.posSemidef_sum Finset.univ fun ω _ =>
    (K.rate_psd ω).conjTranspose_mul_mul_same (K.jumpCongruence ω)

theorem CQJumpKernel.D0_posSemidef (K : CQJumpKernel ι αIdx μIdx iIdx) :
    K.D0.PosSemidef := by
  have hsum : K.D0 = ∑ ω : ι, (K.rate ω).submatrix K.embed K.embed := by
    ext α β
    simp [RawCQJumpData.D0, Matrix.sum_apply, Matrix.submatrix_apply]
  rw [hsum]
  exact Matrix.posSemidef_sum Finset.univ fun ω _ => (K.rate_psd ω).submatrix K.embed

theorem CQJumpKernel.D2_posSemidef (K : CQJumpKernel ι αIdx μIdx iIdx) :
    K.D2.PosSemidef := by
  have h2D2 : ((2 : ℂ) • K.D2).PosSemidef := by
    have hsub := K.tradeoffBlock_posSemidef.submatrix (Sum.inl : (μIdx × iIdx) → (μIdx × iIdx) ⊕ αIdx)
    have heq : K.tradeoffBlock.submatrix Sum.inl Sum.inl = (2 : ℂ) • K.D2 := by
      ext p q; rfl
    rwa [heq] at hsub
  have hsmul : (((2 : ℝ)⁻¹ : ℝ) • ((2 : ℂ) • K.D2)).PosSemidef :=
    h2D2.smul (by norm_num : (0 : ℝ) ≤ (2 : ℝ)⁻¹)
  have heq : ((2 : ℝ)⁻¹ : ℝ) • ((2 : ℂ) • K.D2) = K.D2 := by
    ext p q
    simp only [Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rwa [heq] at hsmul

end CQKramersMoyal

section SchurComplementAndTradeoff

variable {m n : Type*} [Fintype m] [Fintype n]

theorem block_psd_no_backreaction_without_decoherence
    {A : Matrix m m ℂ} {B : Matrix m n ℂ} {C : Matrix n n ℂ}
    (hBlock : (Matrix.fromBlocks A B Bᴴ C).PosSemidef)
    {u : n → ℂ} (hCu : C *ᵥ u = 0) :
    B *ᵥ u = 0 := by
  have hQ := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hBlock).2
  by_contra hne
  let w : m → ℂ := B *ᵥ u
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
  have hw_real : star w ⬝ᵥ w = ((star w ⬝ᵥ w).re : ℂ) := by
    have h0 : (star w ⬝ᵥ w).im = 0 := by
      simp only [dotProduct, Pi.star_apply, Complex.im_sum, Complex.star_def]
      apply Finset.sum_eq_zero
      intro i _
      rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_im]
    exact Complex.ext rfl h0
  let Aw : ℝ := (star w ⬝ᵥ A *ᵥ w).re
  let t : ℝ := (|Aw| + 1) / (2 * (star w ⬝ᵥ w).re)
  let z : m ⊕ n → ℂ := Sum.elim w ((-(t : ℂ)) • u)
  have hnonneg : 0 ≤ (star z ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C) *ᵥ z).re :=
    (Complex.le_def.mp (hQ z)).1
  have hcalc : star z ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C) *ᵥ z =
      (star w ⬝ᵥ A *ᵥ w) - ((2 * t : ℝ) : ℂ) * (star w ⬝ᵥ w) := by
    have hstar : star z = Sum.elim (star w) ((-(t : ℂ)) • star u) := by
      ext x; cases x with
      | inl i => rfl
      | inr j => simp [z, Pi.star_apply]
    have hzl : z ∘ Sum.inl = w := rfl
    have hzr : z ∘ Sum.inr = (-(t : ℂ)) • u := rfl
    rw [hstar, Matrix.fromBlocks_mulVec, hzl, hzr, elim_dotProduct_elim, dotProduct_add, dotProduct_add]
    have hCu' : C *ᵥ ((-(t : ℂ)) • u) = 0 := by rw [Matrix.mulVec_smul, hCu, smul_zero]
    have hBu : B *ᵥ ((-(t : ℂ)) • u) = (-(t : ℂ)) • w := by rw [Matrix.mulVec_smul]
    have hBhw : star u ⬝ᵥ Bᴴ *ᵥ w = star w ⬝ᵥ w := by
      have h1 : star (star u ⬝ᵥ Bᴴ *ᵥ w) = star w ⬝ᵥ B *ᵥ u := by
        simp only [dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply, Pi.star_apply,
          star_sum, star_mul', star_star, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have h2 : star (star w ⬝ᵥ w) = star w ⬝ᵥ w := by
        rw [hw_real, Complex.star_def, Complex.conj_ofReal]
      have h3 := congrArg star h1
      rw [star_star] at h3
      exact h3.trans h2
    rw [hCu', dotProduct_zero, add_zero, hBu, dotProduct_smul, smul_dotProduct, hBhw]
    simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  rw [hcalc, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hnonneg
  have hcancel : 2 * t * (star w ⬝ᵥ w).re = |Aw| + 1 := by
    simp only [t]
    have hne0 : (star w ⬝ᵥ w).re ≠ 0 := hw_pos.ne'
    field_simp [hne0]
  rw [hcancel] at hnonneg
  have hle : Aw ≤ |Aw| := le_abs_self Aw
  linarith

theorem block_psd_schur_complement [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix m n ℂ} {C Cinv : Matrix n n ℂ}
    (hBlock : (Matrix.fromBlocks A B Bᴴ C).PosSemidef)
    (hCinv : C * Cinv = 1)
    (hCinvH : Cinv.IsHermitian) :
    (A - B * Cinv * Bᴴ).PosSemidef := by
  have hBlockH : (Matrix.fromBlocks A B Bᴴ C)ᴴ = Matrix.fromBlocks A B Bᴴ C :=
    hBlock.isHermitian.eq
  have hAH : Aᴴ = A := by
    ext i j
    have hij := congrFun₂ hBlockH (Sum.inl i) (Sum.inl j)
    simpa [Matrix.fromBlocks_conjTranspose] using hij
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · change (A - B * Cinv * Bᴴ)ᴴ = A - B * Cinv * Bᴴ
    rw [Matrix.conjTranspose_sub, hAH, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hCinvH.eq, Matrix.mul_assoc]
  · intro w
    let u : n → ℂ := -(Cinv *ᵥ (Bᴴ *ᵥ w))
    let z : m ⊕ n → ℂ := Sum.elim w u
    have hz_nonneg := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hBlock).2 z
    have hstar : star z = Sum.elim (star w) (star u) := by
      ext x; cases x <;> rfl
    have hzl : z ∘ Sum.inl = w := rfl
    have hzr : z ∘ Sum.inr = u := rfl
    have hcalc : star z ⬝ᵥ (Matrix.fromBlocks A B Bᴴ C) *ᵥ z =
        star w ⬝ᵥ (A - B * Cinv * Bᴴ) *ᵥ w := by
      rw [hstar, Matrix.fromBlocks_mulVec, hzl, hzr, elim_dotProduct_elim, dotProduct_add, dotProduct_add]
      have hCu : C *ᵥ u = -(Bᴴ *ᵥ w) := by
        simp only [u, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hCinv,
          Matrix.one_mul]
      have hBu : B *ᵥ u = -((B * Cinv * Bᴴ) *ᵥ w) := by
        simp only [u, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hCu, dotProduct_neg, add_neg_cancel, add_zero, hBu, dotProduct_neg,
        Matrix.sub_mulVec, dotProduct_sub]
      ring
    rw [← hcalc]
    exact hz_nonneg

theorem oppenheim_matrix_schur_tradeoff
    {ι αIdx μIdx iIdx : Type*}
    [Fintype ι] [Fintype αIdx] [DecidableEq αIdx]
    [Fintype μIdx] [Fintype iIdx]
    (K : CQJumpKernel ι αIdx μIdx iIdx)
    (D0inv : Matrix αIdx αIdx ℂ)
    (hD0inv : K.D0 * D0inv = 1)
    (hD0invH : D0inv.IsHermitian) :
    ((2 : ℂ) • K.D2 - K.D1 * D0inv * K.D1ᴴ).PosSemidef :=
  block_psd_schur_complement K.tradeoffBlock_posSemidef hD0inv hD0invH

theorem oppenheim_no_backreaction_if_zero_decoherence
    {ι αIdx μIdx iIdx : Type*}
    [Fintype ι] [Fintype αIdx] [DecidableEq αIdx]
    [Fintype μIdx] [Fintype iIdx]
    (K : CQJumpKernel ι αIdx μIdx iIdx)
    (hD0zero : K.D0 = 0) :
    K.D1 = 0 := by
  ext p α
  have hvec : K.D1 *ᵥ (Pi.single α (1 : ℂ)) = 0 :=
    block_psd_no_backreaction_without_decoherence K.tradeoffBlock_posSemidef
      (by simp [hD0zero])
  have hp := congrFun hvec p
  rw [mulVec_single_apply] at hp
  exact hp

theorem oppenheim_scalar_tradeoff
    {ι μIdx iIdx : Type*}
    [Fintype ι] [Fintype μIdx] [DecidableEq μIdx] [Fintype iIdx] [DecidableEq iIdx]
    (K : CQJumpKernel ι (Fin 1) μIdx iIdx) (μ : μIdx) (i : iIdx) :
    let d0 : ℝ := (K.D0 0 0).re
    let d2 : ℝ := (K.D2 (μ, i) (μ, i)).re
    let d1 : ℂ := K.D1 (μ, i) 0
    0 ≤ d0 ∧ 0 ≤ d2 ∧ ‖d1‖ ^ 2 ≤ 2 * d2 * d0 := by
  have hd0_nonneg : 0 ≤ (K.D0 0 0).re := by
    have h := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp K.D0_posSemidef).2 (Pi.single 0 1)
    rw [single_dotProduct_mulVec_single] at h
    exact (Complex.le_def.mp h).1
  have hd2_nonneg : 0 ≤ (K.D2 (μ, i) (μ, i)).re := by
    have h := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp K.D2_posSemidef).2
      (Pi.single (μ, i) 1)
    rw [single_dotProduct_mulVec_single] at h
    exact (Complex.le_def.mp h).1
  refine ⟨hd0_nonneg, hd2_nonneg, ?_⟩
  let d0 : ℝ := (K.D0 0 0).re
  let d2 : ℝ := (K.D2 (μ, i) (μ, i)).re
  let d1 : ℂ := K.D1 (μ, i) 0
  have hd0_im : (K.D0 0 0).im = 0 := by
    have h := congrFun₂ K.D0_posSemidef.isHermitian.eq 0 0
    have him := congrArg Complex.im h
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have hd2_im : (K.D2 (μ, i) (μ, i)).im = 0 := by
    have h := congrFun₂ K.D2_posSemidef.isHermitian.eq (μ, i) (μ, i)
    have him := congrArg Complex.im h
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have hd0_eq : K.D0 0 0 = (d0 : ℂ) := Complex.ext rfl hd0_im
  have hd2_eq : K.D2 (μ, i) (μ, i) = (d2 : ℂ) := Complex.ext rfl hd2_im
  by_cases hd0z : d0 = 0
  · have hD0z : K.D0 = 0 := by
      ext a b
      fin_cases a; fin_cases b
      change K.D0 0 0 = 0
      rw [hd0_eq, hd0z]; rfl
    have hD1z := oppenheim_no_backreaction_if_zero_decoherence K hD0z
    have hd1z : K.D1 (μ, i) 0 = 0 := congrFun₂ hD1z (μ, i) 0
    have hd0z' : (K.D0 0 0).re = 0 := hd0z
    rw [hd1z, norm_zero, zero_pow (by decide : 2 ≠ 0), hd0z', mul_zero]
  · have hd0_pos : 0 < d0 := lt_of_le_of_ne hd0_nonneg (Ne.symm hd0z)
    let D0inv : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => ((d0⁻¹ : ℝ) : ℂ)
    have hD0inv : K.D0 * D0inv = 1 := by
      ext a b
      fin_cases a; fin_cases b
      change (∑ k : Fin 1, K.D0 0 k * D0inv k 0) = (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 0
      simp only [Fin.sum_univ_one, hd0_eq, D0inv, Matrix.of_apply, Matrix.one_apply_eq,
        ← Complex.ofReal_mul]
      rw [mul_inv_cancel₀ hd0_pos.ne']
      simp
    have hD0invH : D0inv.IsHermitian := by
      ext a b; simp [D0inv, Matrix.conjTranspose_apply]
    have hschur := oppenheim_matrix_schur_tradeoff K D0inv hD0inv hD0invH
    have hq := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hschur).2
      (Pi.single (μ, i) 1)
    rw [single_dotProduct_mulVec_single] at hq
    have hdiag : (((2 : ℂ) • K.D2 - K.D1 * D0inv * K.D1ᴴ) (μ, i) (μ, i)) =
        ((2 * d2 - ‖d1‖ ^ 2 * d0⁻¹ : ℝ) : ℂ) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        D0inv, Matrix.of_apply, Fin.sum_univ_one, smul_eq_mul, hd2_eq]
      have hd1sq : d1 * ((d0⁻¹ : ℝ) : ℂ) * star d1 = ((‖d1‖ ^ 2 * d0⁻¹ : ℝ) : ℂ) := by
        have h1 : d1 * star d1 = ((‖d1‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc d1 * ((d0⁻¹ : ℝ) : ℂ) * star d1 = (d1 * star d1) * ((d0⁻¹ : ℝ) : ℂ) := by ring
          _ = ((‖d1‖ ^ 2 : ℝ) : ℂ) * ((d0⁻¹ : ℝ) : ℂ) := by rw [h1]
          _ = ((‖d1‖ ^ 2 * d0⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      change (2 : ℂ) * (d2 : ℂ) - d1 * ((d0⁻¹ : ℝ) : ℂ) * star d1 = _
      rw [hd1sq]
      push_cast
      ring
    rw [hdiag] at hq
    have hre : 0 ≤ 2 * d2 - ‖d1‖ ^ 2 * d0⁻¹ := by
      have h1 := (Complex.le_def.mp hq).1
      simpa only [Complex.zero_re, Complex.ofReal_re] using h1
    have hmul : 0 ≤ (2 * d2 - ‖d1‖ ^ 2 * d0⁻¹) * d0 := mul_nonneg hre hd0_pos.le
    have heq : (2 * d2 - ‖d1‖ ^ 2 * d0⁻¹) * d0 = 2 * d2 * d0 - ‖d1‖ ^ 2 := by
      field_simp [hd0_pos.ne']
    linarith

def RawCQJumpData.ofMatrixMapsInBasis
    {ι dIn dOut μIdx iIdx αIdx : Type*}
    [Fintype ι] [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [Fintype μIdx] [Fintype iIdx] [Fintype αIdx]
    (basis : Matrix (dOut × dIn) μIdx ℂ)
    (embed : αIdx ↪ μIdx)
    (jump : ι → (iIdx → ℝ))
    (Φ : ι → MatrixMap dIn dOut ℂ) :
    RawCQJumpData ι αIdx μIdx iIdx where
  embed := embed
  jump := jump
  rate := fun ω => basisᴴ * (Φ ω).choi_matrix * basis

def RawCQJumpData.ofMatrixMaps
    {ι dIn dOut iIdx αIdx : Type*}
    [Fintype ι] [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [Fintype iIdx] [Fintype αIdx]
    (embed : αIdx ↪ dOut × dIn)
    (jump : ι → (iIdx → ℝ))
    (Φ : ι → MatrixMap dIn dOut ℂ) :
    RawCQJumpData ι αIdx (dOut × dIn) iIdx where
  embed := embed
  jump := jump
  rate := fun ω => (Φ ω).choi_matrix

def CQJumpKernel.ofCPMapsInBasis
    {ι dIn dOut μIdx iIdx αIdx : Type*}
    [Fintype ι] [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [Fintype μIdx] [Fintype iIdx] [Fintype αIdx]
    (basis : Matrix (dOut × dIn) μIdx ℂ)
    (embed : αIdx ↪ μIdx)
    (jump : ι → (iIdx → ℝ))
    (Φ : ι → MatrixMap dIn dOut ℂ)
    (hcp : ∀ ω : ι, (Φ ω).IsCompletelyPositive) :
    CQJumpKernel ι αIdx μIdx iIdx where
  toRawCQJumpData := RawCQJumpData.ofMatrixMapsInBasis basis embed jump Φ
  rate_psd := fun ω =>
    (MatrixMap.choi_posSemidef_of_isCompletelyPositive (hcp ω)).conjTranspose_mul_mul_same basis

def CQJumpKernel.ofCPMaps
    {ι dIn dOut iIdx αIdx : Type*}
    [Fintype ι] [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [Fintype iIdx] [Fintype αIdx]
    (embed : αIdx ↪ dOut × dIn)
    (jump : ι → (iIdx → ℝ))
    (Φ : ι → MatrixMap dIn dOut ℂ)
    (hcp : ∀ ω : ι, (Φ ω).IsCompletelyPositive) :
    CQJumpKernel ι αIdx (dOut × dIn) iIdx where
  toRawCQJumpData := RawCQJumpData.ofMatrixMaps embed jump Φ
  rate_psd := fun ω => MatrixMap.choi_posSemidef_of_isCompletelyPositive (hcp ω)

theorem cp_maps_in_basis_induce_tradeoffBlock_posSemidef
    {ι dIn dOut μIdx iIdx αIdx : Type*}
    [Fintype ι] [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [Fintype μIdx] [Fintype iIdx] [Fintype αIdx]
    (basis : Matrix (dOut × dIn) μIdx ℂ)
    (embed : αIdx ↪ μIdx)
    (jump : ι → (iIdx → ℝ))
    (Φ : ι → MatrixMap dIn dOut ℂ)
    (hcp : ∀ ω : ι, (Φ ω).IsCompletelyPositive) :
    (CQJumpKernel.ofCPMapsInBasis basis embed jump Φ hcp).tradeoffBlock.PosSemidef :=
  (CQJumpKernel.ofCPMapsInBasis basis embed jump Φ hcp).tradeoffBlock_posSemidef

theorem cp_maps_induce_tradeoffBlock_posSemidef
    {ι dIn dOut iIdx αIdx : Type*}
    [Fintype ι] [Fintype dIn] [DecidableEq dIn]
    [Fintype dOut] [DecidableEq dOut] [Fintype iIdx] [Fintype αIdx]
    (embed : αIdx ↪ dOut × dIn)
    (jump : ι → (iIdx → ℝ))
    (Φ : ι → MatrixMap dIn dOut ℂ)
    (hcp : ∀ ω : ι, (Φ ω).IsCompletelyPositive) :
    (CQJumpKernel.ofCPMaps embed jump Φ hcp).tradeoffBlock.PosSemidef :=
  (CQJumpKernel.ofCPMaps embed jump Φ hcp).tradeoffBlock_posSemidef

end SchurComplementAndTradeoff

section SharpnessAndNegativeControl

def sharpRankOneKernel (g0 g1 : ℂ) (Δ : ℝ) : CQJumpKernel (Fin 1) (Fin 1) (Fin 2) (Fin 1) where
  embed := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩
  jump := fun _ _ => Δ
  rate := fun _ => Matrix.vecMulVec ![g0, g1] (star ![g0, g1])
  rate_psd := fun _ => Matrix.PosSemidef.outer_self_conj _

theorem oppenheim_tradeoff_sharp_witness (g0 g1 : ℂ) (Δ : ℝ)
    (hg0 : g0 ≠ 0) (hg1 : g1 ≠ 0) (hΔ : 0 < Δ) :
    let K := sharpRankOneKernel g0 g1 Δ
    let μ0 : Fin 2 := 0
    let d0 : ℝ := (K.D0 0 0).re
    let d2 : ℝ := (K.D2 (μ0, 0) (μ0, 0)).re
    let d1 : ℂ := K.D1 (μ0, 0) 0
    μ0 ≠ K.embed 0 ∧ 0 < d0 ∧ 0 < d2 ∧ 0 < ‖d1‖ ∧ ‖d1‖ ^ 2 = 2 * d2 * d0 := by
  have hem : (sharpRankOneKernel g0 g1 Δ).embed 0 = 1 := rfl
  have hneq : (0 : Fin 2) ≠ (sharpRankOneKernel g0 g1 Δ).embed 0 := by
    rw [hem]; decide
  have h0 : (sharpRankOneKernel g0 g1 Δ).D0 0 0 = ((‖g1‖ ^ 2 : ℝ) : ℂ) := by
    unfold RawCQJumpData.D0
    rw [Matrix.of_apply, Fin.sum_univ_one]
    change (Matrix.vecMulVec ![g0, g1] (star ![g0, g1])) 1 1 = _
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : (sharpRankOneKernel g0 g1 Δ).D2 (0, 0) (0, 0) =
      (((Δ ^ 2 * ‖g0‖ ^ 2) / 2 : ℝ) : ℂ) := by
    unfold RawCQJumpData.D2
    rw [Matrix.of_apply, Fin.sum_univ_one]
    change ((2 : ℂ)⁻¹) * (((Δ : ℂ) * (Δ : ℂ)) *
      (Matrix.vecMulVec ![g0, g1] (star ![g0, g1])) 0 0) = _
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero,
      Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; ring
  have h1 : (sharpRankOneKernel g0 g1 Δ).D1 (0, 0) 0 = (Δ : ℂ) * g0 * star g1 := by
    unfold RawCQJumpData.D1
    rw [Matrix.of_apply, Fin.sum_univ_one]
    change (Δ : ℂ) * (Matrix.vecMulVec ![g0, g1] (star ![g0, g1])) 0 1 = _
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hg0pos : 0 < ‖g0‖ := norm_pos_iff.mpr hg0
  have hg1pos : 0 < ‖g1‖ := norm_pos_iff.mpr hg1
  have hnorm1 : ‖(sharpRankOneKernel g0 g1 Δ).D1 (0, 0) 0‖ = Δ * ‖g0‖ * ‖g1‖ := by
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hΔ.le, norm_star]
  dsimp only
  rw [h0, h2, Complex.ofReal_re, Complex.ofReal_re, hnorm1]
  refine ⟨hneq, by positivity, by positivity, by positivity, by ring⟩

def transposeMap : MatrixMap (Fin 2) (Fin 2) ℂ where
  toFun X := Xᵀ
  map_add' _ _ := Matrix.transpose_add _ _
  map_smul' _ _ := Matrix.transpose_smul _ _

theorem transposeMap_not_completely_positive :
    ¬ transposeMap.IsCompletelyPositive := by
  intro hcp
  have hpsd := MatrixMap.choi_posSemidef_of_isCompletelyPositive hcp
  let v : Fin 2 × Fin 2 → ℂ := fun p =>
    if p = (0, 1) then 1 else if p = (1, 0) then -1 else 0
  have hq := ((Matrix.posSemidef_iff_dotProduct_mulVec).mp hpsd).2 v
  have hnonneg : 0 ≤ (star v ⬝ᵥ transposeMap.choi_matrix *ᵥ v).re :=
    (Complex.le_def.mp hq).1
  have hval : star v ⬝ᵥ transposeMap.choi_matrix *ᵥ v = (-2 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, MatrixMap.choi_matrix, transposeMap,
      Matrix.of_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.transpose_apply,
      Matrix.single_apply, v, Fintype.sum_prod_type, Fin.sum_univ_two]
    norm_num
  rw [hval] at hnonneg
  norm_num at hnonneg

def nonCPTransposeJumpData : RawCQJumpData (Fin 1) (Fin 1) (Fin 2 × Fin 2) (Fin 1) :=
  RawCQJumpData.ofMatrixMaps
    ⟨fun _ => (1, 0), fun a b _ => Subsingleton.elim a b⟩
    (fun _ _ => 1)
    (fun _ => transposeMap)

theorem non_cp_negative_control_violates_tradeoff :
    let R := nonCPTransposeJumpData
    let μ0 : Fin 2 × Fin 2 := (0, 1)
    ¬ transposeMap.IsCompletelyPositive ∧
    μ0 ≠ R.embed 0 ∧
    R.D0 = 0 ∧
    R.D2 (μ0, 0) (μ0, 0) = 0 ∧
    R.D1 (μ0, 0) 0 = 1 ∧
    2 * (R.D2 (μ0, 0) (μ0, 0)).re * (R.D0 0 0).re < ‖R.D1 (μ0, 0) 0‖ ^ 2 ∧
    ¬ R.tradeoffBlock.PosSemidef := by
  have hneq : ((0, 1) : Fin 2 × Fin 2) ≠ nonCPTransposeJumpData.embed 0 := by decide
  have hD0 : nonCPTransposeJumpData.D0 = 0 := by
    ext a b
    fin_cases a; fin_cases b
    simp [nonCPTransposeJumpData, RawCQJumpData.ofMatrixMaps, RawCQJumpData.D0,
      MatrixMap.choi_matrix, transposeMap, Matrix.single_apply]
    decide
  have hD2 : nonCPTransposeJumpData.D2 ((0, 1), 0) ((0, 1), 0) = 0 := by
    simp [nonCPTransposeJumpData, RawCQJumpData.ofMatrixMaps, RawCQJumpData.D2,
      MatrixMap.choi_matrix, transposeMap, Matrix.single_apply]
  have hD1 : nonCPTransposeJumpData.D1 ((0, 1), 0) 0 = 1 := by
    simp [nonCPTransposeJumpData, RawCQJumpData.ofMatrixMaps, RawCQJumpData.D1,
      MatrixMap.choi_matrix, transposeMap, Matrix.single_apply]
    decide
  have hineq :
      2 * (nonCPTransposeJumpData.D2 ((0, 1), 0) ((0, 1), 0)).re *
        (nonCPTransposeJumpData.D0 0 0).re <
      ‖nonCPTransposeJumpData.D1 ((0, 1), 0) 0‖ ^ 2 := by
    rw [hD0, hD2, hD1]
    norm_num
  have hnotpsd : ¬ nonCPTransposeJumpData.tradeoffBlock.PosSemidef := by
    intro hpsd
    have hD1z := block_psd_no_backreaction_without_decoherence hpsd
      (u := Pi.single (0 : Fin 1) (1 : ℂ)) (by simp [hD0])
    have hp := congrFun hD1z ((0, 1), 0)
    rw [mulVec_single_apply, hD1] at hp
    exact one_ne_zero hp
  exact ⟨transposeMap_not_completely_positive, hneq, hD0, hD2, hD1, hineq, hnotpsd⟩

end SharpnessAndNegativeControl

assert_pure_kernel CQJumpKernel.D0_posSemidef
assert_pure_kernel CQJumpKernel.D2_posSemidef
assert_pure_kernel CQJumpKernel.tradeoffBlock_posSemidef
assert_pure_kernel block_psd_no_backreaction_without_decoherence
assert_pure_kernel block_psd_schur_complement
assert_pure_kernel oppenheim_matrix_schur_tradeoff
assert_pure_kernel oppenheim_no_backreaction_if_zero_decoherence
assert_pure_kernel oppenheim_scalar_tradeoff
assert_pure_kernel cp_maps_in_basis_induce_tradeoffBlock_posSemidef
assert_pure_kernel cp_maps_induce_tradeoffBlock_posSemidef
assert_pure_kernel oppenheim_tradeoff_sharp_witness
assert_pure_kernel transposeMap_not_completely_positive
assert_pure_kernel non_cp_negative_control_violates_tradeoff

end PhysProof.Physics.Quantum.OppenheimDecoherenceTradeoff
