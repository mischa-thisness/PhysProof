import PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
import PhysProof.Physics.Quantum.TsirelsonBound
import PhysProof.Analysis.UnboundedOperator.UnitaryBorelConjugation
import Mathlib.NumberTheory.ZetaValues

/-! Summers-Werner Vacuum Bell Violation — Maximal 2√2 CHSH violation for the 4D scalar vacuum. -/

namespace PhysProof.Physics.QFT.FreeField.VacuumBellViolation

open Filter MeasureTheory ProbabilityTheory Set Topology
open PhysProof.BoseFockSpace PhysProof.FockAntiunitary PhysProof.FreeScalarLocalAlgebras
open PhysProof.FreeScalarVacuumAlgebraNet PhysProof.ModularTheory.BoundedRecovery
open PhysProof.Analysis.ModularTheory.BorelSpectralBridge
open PhysProof.Physics.QFT.FreeField.CoherentStatesWeyl
open PhysProof.Physics.QFT.FreeField.BisognanoWichmannFreeScalar
open scoped BigOperators ComplexConjugate ENNReal NNReal

noncomputable section

private theorem norm_sub_sq_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) :
    ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  have h := norm_sub_sq (𝕜 := ℂ) x y
  simpa only [RCLike.re_to_complex] using h

private theorem norm_add_sq_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x y : H) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + 2 * (inner ℂ x y).re + ‖y‖ ^ 2 := by
  have h := norm_add_sq (𝕜 := ℂ) x y
  simpa only [RCLike.re_to_complex] using h

section AlgebraicBellCHSH

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def chshOp (A₁ A₂ B₁ B₂ : H →L[ℂ] H) : H →L[ℂ] H :=
  A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)

def IsSelfAdjointContraction (A : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧ ‖A‖ ≤ 1

def IsSelfAdjointInvolution (A : H →L[ℂ] H) : Prop :=
  IsSelfAdjoint A ∧ A * A = 1

omit [CompleteSpace H] in
theorem chshOp_eq_expanded (A₁ A₂ B₁ B₂ : H →L[ℂ] H) :
    chshOp A₁ A₂ B₁ B₂ = A₁ * B₁ + A₁ * B₂ + A₂ * B₁ - A₂ * B₂ := by
  simp only [chshOp, mul_add, mul_sub]
  abel

theorem IsSelfAdjointInvolution.isSelfAdjointContraction [Nontrivial H]
    {A : H →L[ℂ] H} (hA : IsSelfAdjointInvolution A) :
    IsSelfAdjointContraction A :=
  ⟨hA.1, PhysProof.Tsirelson.norm_selfAdjoint_involution_le_one A hA.1 hA.2⟩

theorem chshOp_isSelfAdjoint {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂)
    (h11 : Commute A₁ B₁) (h12 : Commute A₁ B₂)
    (h21 : Commute A₂ B₁) (h22 : Commute A₂ B₂) :
    IsSelfAdjoint (chshOp A₁ A₂ B₁ B₂) := by
  rw [chshOp_eq_expanded]
  change star (A₁ * B₁ + A₁ * B₂ + A₂ * B₁ - A₂ * B₂) =
    A₁ * B₁ + A₁ * B₂ + A₂ * B₁ - A₂ * B₂
  simp only [star_sub, star_add, star_mul, hA₁.star_eq, hA₂.star_eq, hB₁.star_eq, hB₂.star_eq]
  rw [h11.symm.eq, h12.symm.eq, h21.symm.eq, h22.symm.eq]

omit [CompleteSpace H] in
theorem landau_chsh_sq {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : A₁ * A₁ = 1) (hA₂ : A₂ * A₂ = 1)
    (hB₁ : B₁ * B₁ = 1) (hB₂ : B₂ * B₂ = 1)
    (h11 : Commute A₁ B₁) (h12 : Commute A₁ B₂)
    (h21 : Commute A₂ B₁) (h22 : Commute A₂ B₂) :
    chshOp A₁ A₂ B₁ B₂ * chshOp A₁ A₂ B₁ B₂ =
      4 - (A₁ * A₂ - A₂ * A₁) * (B₁ * B₂ - B₂ * B₁) := by
  rw [chshOp_eq_expanded]
  exact PhysProof.Tsirelson.chsh_operator_sq A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂ h11 h12 h21 h22

omit [CompleteSpace H] in
theorem chshOp_norm_le_two_sqrt_two {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : ‖A₁‖ ≤ 1) (hA₂ : ‖A₂‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) (hB₂ : ‖B₂‖ ≤ 1) :
    ‖chshOp A₁ A₂ B₁ B₂‖ ≤ 2 * Real.sqrt 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro ψ
  have h1 : ‖A₁ ((B₁ + B₂) ψ)‖ ≤ ‖(B₁ + B₂) ψ‖ :=
    (A₁.le_opNorm _).trans (by nlinarith [norm_nonneg ((B₁ + B₂) ψ)])
  have h2 : ‖A₂ ((B₁ - B₂) ψ)‖ ≤ ‖(B₁ - B₂) ψ‖ :=
    (A₂.le_opNorm _).trans (by nlinarith [norm_nonneg ((B₁ - B₂) ψ)])
  have htri : ‖chshOp A₁ A₂ B₁ B₂ ψ‖ ≤ ‖(B₁ + B₂) ψ‖ + ‖(B₁ - B₂) ψ‖ := by
    change ‖A₁ ((B₁ + B₂) ψ) + A₂ ((B₁ - B₂) ψ)‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have hpar : ‖(B₁ + B₂) ψ‖ ^ 2 + ‖(B₁ - B₂) ψ‖ ^ 2 = 2 * (‖B₁ ψ‖ ^ 2 + ‖B₂ ψ‖ ^ 2) := by
    have hp := parallelogram_law_with_norm ℂ (B₁ ψ) (B₂ ψ)
    change ‖B₁ ψ + B₂ ψ‖ ^ 2 + ‖B₁ ψ - B₂ ψ‖ ^ 2 = _
    nlinarith [hp]
  have hb1 : ‖B₁ ψ‖ ≤ ‖ψ‖ := (B₁.le_opNorm ψ).trans (by nlinarith [norm_nonneg ψ])
  have hb2 : ‖B₂ ψ‖ ≤ ‖ψ‖ := (B₂.le_opNorm ψ).trans (by nlinarith [norm_nonneg ψ])
  have hsq : ‖chshOp A₁ A₂ B₁ B₂ ψ‖ ^ 2 ≤ (2 * Real.sqrt 2 * ‖ψ‖) ^ 2 := by
    have hsum : (‖(B₁ + B₂) ψ‖ + ‖(B₁ - B₂) ψ‖) ^ 2 ≤
        2 * (‖(B₁ + B₂) ψ‖ ^ 2 + ‖(B₁ - B₂) ψ‖ ^ 2) := by
      nlinarith [sq_nonneg (‖(B₁ + B₂) ψ‖ - ‖(B₁ - B₂) ψ‖)]
    have hb1sq : ‖B₁ ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb1 2
    have hb2sq : ‖B₂ ψ‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hb2 2
    have hs2 : (2 * Real.sqrt 2 * ‖ψ‖) ^ 2 = 8 * ‖ψ‖ ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      ring
    have htri_sq : ‖chshOp A₁ A₂ B₁ B₂ ψ‖ ^ 2 ≤ (‖(B₁ + B₂) ψ‖ + ‖(B₁ - B₂) ψ‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [hpar, hsum, hb1sq, hb2sq, hs2, htri_sq]
  nlinarith [norm_nonneg (chshOp A₁ A₂ B₁ B₂ ψ),
    mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2) (norm_nonneg ψ), hsq]

theorem chshOp_norm_le_two_of_commute_involutions [Nontrivial H]
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : IsSelfAdjointInvolution A₁) (hA₂ : IsSelfAdjointInvolution A₂)
    (hB₁ : IsSelfAdjointInvolution B₁) (hB₂ : IsSelfAdjointInvolution B₂)
    (h11 : Commute A₁ B₁) (h12 : Commute A₁ B₂)
    (h21 : Commute A₂ B₁) (h22 : Commute A₂ B₂)
    (hcomm : Commute A₁ A₂ ∨ Commute B₁ B₂) :
    ‖chshOp A₁ A₂ B₁ B₂‖ ≤ 2 := by
  have hCsa := chshOp_isSelfAdjoint hA₁.1 hA₂.1 hB₁.1 hB₂.1 h11 h12 h21 h22
  have hsq := landau_chsh_sq hA₁.2 hA₂.2 hB₁.2 hB₂.2 h11 h12 h21 h22
  have hzero : (A₁ * A₂ - A₂ * A₁) * (B₁ * B₂ - B₂ * B₁) = 0 := by
    rcases hcomm with hA | hB
    · rw [hA.eq, sub_self, zero_mul]
    · rw [hB.eq, sub_self, mul_zero]
  rw [hzero, sub_zero] at hsq
  have hn : ‖chshOp A₁ A₂ B₁ B₂‖ ^ 2 ≤ 4 := by
    rw [← hCsa.norm_mul_self, hsq]
    have h4 := Nat.norm_cast_le (α := H →L[ℂ] H) 4
    rw [CStarRing.norm_one, mul_one, Nat.cast_ofNat] at h4
    exact h4
  nlinarith [norm_nonneg (chshOp A₁ A₂ B₁ B₂), hn]

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AlgebraicStateOn (M : StarSubalgebra ℂ (H →L[ℂ] H)) where
  toLinearMap : M →ₗ[ℂ] ℂ
  positive : ∀ a : M, 0 ≤ (toLinearMap (star a * a)).re ∧ (toLinearMap (star a * a)).im = 0
  map_one : toLinearMap 1 = 1

set_option genInjectivity false in
set_option genSizeOfSpec false in
structure AlgebraicState (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  toLinearMap : (H →L[ℂ] H) →ₗ[ℂ] ℂ
  positive : ∀ A : H →L[ℂ] H, 0 ≤ (toLinearMap (star A * A)).re ∧ (toLinearMap (star A * A)).im = 0
  map_one : toLinearMap 1 = 1

def AlgebraicState.restrict {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (ω : AlgebraicState H) : AlgebraicStateOn M where
  toLinearMap := ω.toLinearMap.comp M.subtype.toLinearMap
  positive a := ω.positive (a : H →L[ℂ] H)
  map_one := ω.map_one

def vectorState (ψ : H) (hψ : ‖ψ‖ = 1) : AlgebraicState H where
  toLinearMap :=
    { toFun := fun A => inner ℂ ψ (A ψ)
      map_add' := fun A B => by
        change inner ℂ ψ (A ψ + B ψ) = _
        exact inner_add_right _ _ _
      map_smul' := fun c A => by
        change inner ℂ ψ (c • A ψ) = c * inner ℂ ψ (A ψ)
        exact inner_smul_right _ _ _ }
  positive A := by
    change 0 ≤ (inner ℂ ψ ((star A * A) ψ)).re ∧ (inner ℂ ψ ((star A * A) ψ)).im = 0
    have h : inner ℂ ψ ((star A * A) ψ) = ((‖A ψ‖ ^ 2 : ℝ) : ℂ) := by
      change inner ℂ ψ ((star A) (A ψ)) = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
        inner_self_eq_norm_sq_to_K]
      exact (Complex.ofReal_pow ‖A ψ‖ 2).symm
    rw [h, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sq_nonneg _, rfl⟩
  map_one := by
    change inner ℂ ψ ψ = 1
    rw [inner_self_eq_norm_sq_to_K, hψ]
    norm_num

theorem AlgebraicStateOn.im_eq_zero_of_isSelfAdjoint {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (ω : AlgebraicStateOn M) {a : M} (ha : IsSelfAdjoint a) :
    (ω.toLinearMap a).im = 0 := by
  have h1 : star (a + 1) * (a + 1) - star (a - 1) * (a - 1) = (4 : ℂ) • a := by
    rw [star_add, star_sub, star_one, ha.star_eq]
    have h4 : (4 : ℂ) • a = a + a + a + a := by module
    rw [h4]
    noncomm_ring
  have hp := ω.positive (a + 1)
  have hm := ω.positive (a - 1)
  have hdiff := congrArg (fun x => (ω.toLinearMap x).im) h1
  simp only [map_sub, map_smul, Complex.sub_im, hp.2, hm.2, sub_self, smul_eq_mul,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero] at hdiff
  linarith

theorem AlgebraicStateOn.map_star {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (ω : AlgebraicStateOn M) (a : M) :
    ω.toLinearMap (star a) = starRingEnd ℂ (ω.toLinearMap a) := by
  let x : M := ((1 / 2 : ℂ)) • (a + star a)
  let y : M := ((-(Complex.I / 2)) : ℂ) • (a - star a)
  have hx : IsSelfAdjoint x := by
    change star x = x
    dsimp only [x]
    rw [star_smul, star_add, star_star, add_comm]
    congr 1; simp
  have hy : IsSelfAdjoint y := by
    change star y = y
    dsimp only [y]
    rw [star_smul, star_sub, star_star, Complex.star_def]
    have hc : (starRingEnd ℂ) (-(Complex.I / 2)) = Complex.I / 2 := by
      simp [Complex.conj_I, map_div₀, map_ofNat]
      ring
    rw [hc, neg_smul, ← smul_neg, neg_sub]
  have ha : a = x + Complex.I • y := by
    dsimp only [x, y]
    have hi : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
      linear_combination -(1 / 2 : ℂ) * Complex.I_sq
    rw [smul_smul, hi]
    module
  have hsa : star a = x - Complex.I • y := by
    conv_lhs => rw [ha]
    rw [star_add, hx.star_eq, star_smul, hy.star_eq, Complex.star_def, Complex.conj_I,
      neg_smul, sub_eq_add_neg]
  have himx := ω.im_eq_zero_of_isSelfAdjoint hx
  have himy := ω.im_eq_zero_of_isSelfAdjoint hy
  have h1 : ω.toLinearMap a = ω.toLinearMap x + Complex.I * ω.toLinearMap y := by
    conv_lhs => rw [ha]
    rw [map_add]
    congr 1
    rw [map_smul, smul_eq_mul]
  have h2 : ω.toLinearMap (star a) = ω.toLinearMap x - Complex.I * ω.toLinearMap y := by
    conv_lhs => rw [hsa]
    rw [map_sub]
    congr 1
    rw [map_smul, smul_eq_mul]
  rw [h1, h2]
  apply Complex.ext
  · simp [Complex.conj_re, himy]
  · simp [Complex.conj_im, himx]

theorem AlgebraicStateOn.cauchy_schwarz {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (ω : AlgebraicStateOn M) (a b : M) :
    ‖ω.toLinearMap (star a * b)‖ ^ 2 ≤
      (ω.toLinearMap (star a * a)).re * (ω.toLinearMap (star b * b)).re := by
  let z : ℂ := ω.toLinearMap (star a * b)
  let rA : ℝ := (ω.toLinearMap (star a * a)).re
  let rB : ℝ := (ω.toLinearMap (star b * b)).re
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * ‖z‖ ^ 2 * rA + 2 * t * ‖z‖ ^ 2 + rB := by
    let c : ℂ := (t : ℂ) * z
    have hp := (ω.positive (c • a + b)).1
    have hexp : star (c • a + b) * (c • a + b) =
        (starRingEnd ℂ c * c) • (star a * a) +
          (starRingEnd ℂ c) • (star a * b) +
          c • (star b * a) + star b * b := by
      rw [star_add, star_smul, mul_add, add_mul, add_mul, smul_mul_assoc, mul_smul_comm,
        smul_mul_assoc, mul_smul_comm, smul_smul, Complex.star_def]
      abel
    rw [hexp, map_add, map_add, map_add, map_smul, map_smul, map_smul] at hp
    have hba : ω.toLinearMap (star b * a) = starRingEnd ℂ z := by
      have hst : star (star a * b) = star b * a := by rw [star_mul, star_star]
      rw [← hst, ω.map_star]
    have hcc : starRingEnd ℂ c * c = (((t ^ 2 * ‖z‖ ^ 2 : ℝ)) : ℂ) := by
      dsimp only [c]
      rw [map_mul, Complex.conj_ofReal]
      have hz : starRingEnd ℂ z * z = ((‖z‖ : ℂ) ^ 2) := Complex.conj_mul' z
      push_cast; linear_combination (t : ℂ) ^ 2 * hz
    have hcz1 : starRingEnd ℂ c * z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      rw [map_mul, Complex.conj_ofReal]
      have hz : starRingEnd ℂ z * z = ((‖z‖ : ℂ) ^ 2) := Complex.conj_mul' z
      push_cast; linear_combination (t : ℂ) * hz
    have hcz2 : c * starRingEnd ℂ z = ((t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [c]
      have hz : z * starRingEnd ℂ z = ((‖z‖ : ℂ) ^ 2) := by
        rw [mul_comm]; exact Complex.conj_mul' z
      push_cast; linear_combination (t : ℂ) * hz
    change 0 ≤ ((starRingEnd ℂ c * c) * ω.toLinearMap (star a * a) +
      starRingEnd ℂ c * z + c * ω.toLinearMap (star b * a) +
      ω.toLinearMap (star b * b)).re at hp
    rw [hba, hcc, hcz1, hcz2] at hp
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hp
    linarith
  by_cases hz0 : ‖z‖ = 0
  · rw [hz0, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (ω.positive a).1 (ω.positive b).1
  · have hzpos : 0 < ‖z‖ ^ 2 := sq_pos_of_ne_zero hz0
    by_cases hrA : rA = 0
    · have hlin (t : ℝ) : 0 ≤ 2 * t * ‖z‖ ^ 2 + rB := by
        have h := hquad t; rw [hrA, mul_zero, zero_add] at h; exact h
      have hbad := hlin (-(rB + 1) / (2 * ‖z‖ ^ 2))
      have hne : 2 * ‖z‖ ^ 2 ≠ 0 := by positivity
      have hval : 2 * (-(rB + 1) / (2 * ‖z‖ ^ 2)) * ‖z‖ ^ 2 + rB = -1 := by
        field_simp [hne]; ring
      linarith
    · have hrApos : 0 < rA := lt_of_le_of_ne (ω.positive a).1 (Ne.symm hrA)
      have h := hquad (-(1 / rA))
      have hval : (-(1 / rA)) ^ 2 * ‖z‖ ^ 2 * rA + 2 * (-(1 / rA)) * ‖z‖ ^ 2 + rB =
          rB - ‖z‖ ^ 2 / rA := by
        field_simp [hrApos.ne']; ring
      rw [hval] at h
      exact ((div_le_iff₀ hrApos).mp (sub_nonneg.mp h)).trans_eq (mul_comm rB rA)

theorem AlgebraicStateOn.norm_apply_le_of_isClosed {M : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsClosed (M : Set (H →L[ℂ] H))) (ω : AlgebraicStateOn M) (a : M) :
    ‖ω.toLinearMap a‖ ≤ ‖(a : H →L[ℂ] H)‖ := by
  have : IsClosed (M : Set (H →L[ℂ] H)) := hM
  have hcontr (x : M) (hx : ‖x‖ ≤ 1) : ‖ω.toLinearMap x‖ ≤ 1 := by
    have hsq : ‖star x * x‖ ≤ 1 := by
      rw [CStarRing.norm_star_mul_self]
      nlinarith [norm_nonneg x, hx]
    have hle : star x * x ≤ (1 : M) :=
      (CStarAlgebra.norm_le_one_iff_of_nonneg (star x * x) (star_mul_self_nonneg x)).mp hsq
    have hnn : (0 : M) ≤ 1 - star x * x := sub_nonneg.mpr hle
    let b : M := CFC.sqrt (1 - star x * x)
    have hbsa : IsSelfAdjoint b := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    have hbmul : star b * b = 1 - star x * x := by
      rw [hbsa.star_eq]
      exact CFC.sqrt_mul_sqrt_self _ hnn
    have hpos := (ω.positive b).1
    rw [hbmul, map_sub, ω.map_one, Complex.sub_re, Complex.one_re] at hpos
    have hxx : (ω.toLinearMap (star x * x)).re ≤ 1 := by linarith
    have hcs := ω.cauchy_schwarz 1 x
    simp only [star_one, one_mul, ω.map_one, Complex.one_re] at hcs
    nlinarith [norm_nonneg (ω.toLinearMap x), hcs, hxx]
  by_cases ha0 : ‖(a : H →L[ℂ] H)‖ = 0
  · have ha : a = 0 := Subtype.ext (norm_eq_zero.mp ha0)
    rw [ha, map_zero, norm_zero]
    exact norm_nonneg _
  · have hapos : 0 < ‖(a : H →L[ℂ] H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
    let x : M := ((‖(a : H →L[ℂ] H)‖⁻¹ : ℝ) : ℂ) • a
    have hx : ‖x‖ ≤ 1 := by
      change ‖((‖(a : H →L[ℂ] H)‖⁻¹ : ℝ) : ℂ) • (a : H →L[ℂ] H)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hapos.le),
        inv_mul_cancel₀ hapos.ne']
    have h1 := hcontr x hx
    dsimp only [x] at h1
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hapos.le)] at h1
    exact ((inv_mul_le_iff₀ hapos).mp h1).trans_eq (mul_one _)

theorem AlgebraicState.norm_apply_le (ω : AlgebraicState H) (A : H →L[ℂ] H) :
    ‖ω.toLinearMap A‖ ≤ ‖A‖ :=
  (ω.restrict (M := ⊤)).norm_apply_le_of_isClosed isClosed_univ ⟨A, by simp⟩

theorem algebraicState_chsh_norm_le_two_sqrt_two (ω : AlgebraicState H)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : ‖A₁‖ ≤ 1) (hA₂ : ‖A₂‖ ≤ 1) (hB₁ : ‖B₁‖ ≤ 1) (hB₂ : ‖B₂‖ ≤ 1) :
    ‖ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)‖ ≤ 2 * Real.sqrt 2 :=
  (ω.norm_apply_le _).trans (chshOp_norm_le_two_sqrt_two hA₁ hA₂ hB₁ hB₂)

def IsProductState (M N : StarSubalgebra ℂ (H →L[ℂ] H)) (ω : AlgebraicState H) : Prop :=
  ∃ (ωM : AlgebraicStateOn M) (ωN : AlgebraicStateOn N),
    ∀ (a : M) (b : N),
      ω.toLinearMap ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) =
        ωM.toLinearMap a * ωN.toLinearMap b

def IsConvexSeparableState (M N : StarSubalgebra ℂ (H →L[ℂ] H)) (ω : AlgebraicState H) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (φ : Fin n → AlgebraicState H),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, IsProductState M N (φ i)) ∧
    ∀ (a : M) (b : N),
      ω.toLinearMap ((a : H →L[ℂ] H) * (b : H →L[ℂ] H)) =
        ∑ i, (w i : ℂ) * (φ i).toLinearMap ((a : H →L[ℂ] H) * (b : H →L[ℂ] H))

def IsSeparableState (M N : StarSubalgebra ℂ (H →L[ℂ] H)) (ω : AlgebraicState H) : Prop :=
  ∀ (S : Finset (M × N)) (ε : ℝ), 0 < ε →
    ∃ σ : AlgebraicState H, IsConvexSeparableState M N σ ∧
      ∀ p ∈ S,
        ‖ω.toLinearMap ((p.1 : H →L[ℂ] H) * (p.2 : H →L[ℂ] H)) -
          σ.toLinearMap ((p.1 : H →L[ℂ] H) * (p.2 : H →L[ℂ] H))‖ < ε

theorem IsProductState.isConvexSeparableState {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    {ω : AlgebraicState H} (h : IsProductState M N ω) :
    IsConvexSeparableState M N ω :=
  ⟨1, fun _ => 1, fun _ => ω, fun _ => zero_le_one, by simp, fun _ => h, fun a b => by simp⟩

theorem IsConvexSeparableState.isSeparableState {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    {ω : AlgebraicState H} (h : IsConvexSeparableState M N ω) :
    IsSeparableState M N ω :=
  fun _ _ hε => ⟨ω, h, fun _ _ => by simpa only [sub_self, norm_zero] using hε⟩

private theorem real_chsh_bound {a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : |a₁| ≤ 1) (ha₂ : |a₂| ≤ 1) (hb₁ : |b₁| ≤ 1) (hb₂ : |b₂| ≤ 1) :
    |a₁ * b₁ + a₁ * b₂ + a₂ * b₁ - a₂ * b₂| ≤ 2 := by
  have hfact : a₁ * b₁ + a₁ * b₂ + a₂ * b₁ - a₂ * b₂ =
      a₁ * (b₁ + b₂) + a₂ * (b₁ - b₂) := by ring
  rw [hfact]
  have h1 : |a₁ * (b₁ + b₂)| ≤ |b₁ + b₂| := by
    rw [abs_mul]; nlinarith [abs_nonneg (b₁ + b₂)]
  have h2 : |a₂ * (b₁ - b₂)| ≤ |b₁ - b₂| := by
    rw [abs_mul]; nlinarith [abs_nonneg (b₁ - b₂)]
  have h3 : |b₁ + b₂| + |b₁ - b₂| ≤ 2 := by
    have hb1' := abs_le.mp hb₁
    have hb2' := abs_le.mp hb₂
    rcases le_total 0 (b₁ + b₂) with hp | hp <;> rcases le_total 0 (b₁ - b₂) with hm | hm
    · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith
    · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith
    · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith
    · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans h3)

theorem product_state_chsh_le_two {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsClosed (M : Set (H →L[ℂ] H))) (hN : IsClosed (N : Set (H →L[ℂ] H)))
    {ω : AlgebraicState H} (hprod : IsProductState M N ω)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hmA₁ : A₁ ∈ M) (hmA₂ : A₂ ∈ M) (hmB₁ : B₁ ∈ N) (hmB₂ : B₂ ∈ N)
    (hA₁ : IsSelfAdjointContraction A₁) (hA₂ : IsSelfAdjointContraction A₂)
    (hB₁ : IsSelfAdjointContraction B₁) (hB₂ : IsSelfAdjointContraction B₂) :
    |(ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| ≤ 2 := by
  obtain ⟨ωM, ωN, hfac⟩ := hprod
  let a₁ : M := ⟨A₁, hmA₁⟩
  let a₂ : M := ⟨A₂, hmA₂⟩
  let b₁ : N := ⟨B₁, hmB₁⟩
  let b₂ : N := ⟨B₂, hmB₂⟩
  have hre (a : M) (b : N) (ha : IsSelfAdjoint (a : H →L[ℂ] H))
      (hb : IsSelfAdjoint (b : H →L[ℂ] H)) :
      (ω.toLinearMap ((a : H →L[ℂ] H) * (b : H →L[ℂ] H))).re =
        (ωM.toLinearMap a).re * (ωN.toLinearMap b).re := by
    rw [hfac a b, Complex.mul_re]
    have ha' : IsSelfAdjoint a := Subtype.ext ha.star_eq
    have hb' : IsSelfAdjoint b := Subtype.ext hb.star_eq
    rw [ωM.im_eq_zero_of_isSelfAdjoint ha', ωN.im_eq_zero_of_isSelfAdjoint hb',
      mul_zero, sub_zero]
  rw [chshOp_eq_expanded, map_sub, map_add, map_add, Complex.sub_re, Complex.add_re,
    Complex.add_re]
  change |(ω.toLinearMap ((a₁ : H →L[ℂ] H) * (b₁ : H →L[ℂ] H))).re +
      (ω.toLinearMap ((a₁ : H →L[ℂ] H) * (b₂ : H →L[ℂ] H))).re +
      (ω.toLinearMap ((a₂ : H →L[ℂ] H) * (b₁ : H →L[ℂ] H))).re -
      (ω.toLinearMap ((a₂ : H →L[ℂ] H) * (b₂ : H →L[ℂ] H))).re| ≤ 2
  rw [hre a₁ b₁ hA₁.1 hB₁.1, hre a₁ b₂ hA₁.1 hB₂.1,
    hre a₂ b₁ hA₂.1 hB₁.1, hre a₂ b₂ hA₂.1 hB₂.1]
  have hbndM (a : M) (ha : ‖(a : H →L[ℂ] H)‖ ≤ 1) : |(ωM.toLinearMap a).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((ωM.norm_apply_le_of_isClosed hM a).trans ha)
  have hbndN (b : N) (hb : ‖(b : H →L[ℂ] H)‖ ≤ 1) : |(ωN.toLinearMap b).re| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans ((ωN.norm_apply_le_of_isClosed hN b).trans hb)
  exact real_chsh_bound (hbndM a₁ hA₁.2) (hbndM a₂ hA₂.2) (hbndN b₁ hB₁.2) (hbndN b₂ hB₂.2)

theorem convex_separable_state_chsh_le_two {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsClosed (M : Set (H →L[ℂ] H))) (hN : IsClosed (N : Set (H →L[ℂ] H)))
    {ω : AlgebraicState H} (hsep : IsConvexSeparableState M N ω)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hmA₁ : A₁ ∈ M) (hmA₂ : A₂ ∈ M) (hmB₁ : B₁ ∈ N) (hmB₂ : B₂ ∈ N)
    (hA₁ : IsSelfAdjointContraction A₁) (hA₂ : IsSelfAdjointContraction A₂)
    (hB₁ : IsSelfAdjointContraction B₁) (hB₂ : IsSelfAdjointContraction B₂) :
    |(ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| ≤ 2 := by
  obtain ⟨n, w, φ, hw, hwsum, hφ, hdecomp⟩ := hsep
  have hterm (a : M) (b : N) :
      (ω.toLinearMap ((a : H →L[ℂ] H) * (b : H →L[ℂ] H))).re =
        ∑ i, w i * ((φ i).toLinearMap ((a : H →L[ℂ] H) * (b : H →L[ℂ] H))).re := by
    rw [hdecomp a b, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.mul_re]
  rw [chshOp_eq_expanded, map_sub, map_add, map_add, Complex.sub_re, Complex.add_re,
    Complex.add_re]
  change |(ω.toLinearMap (((⟨A₁, hmA₁⟩ : M) : H →L[ℂ] H) * ((⟨B₁, hmB₁⟩ : N) : H →L[ℂ] H))).re +
      (ω.toLinearMap (((⟨A₁, hmA₁⟩ : M) : H →L[ℂ] H) * ((⟨B₂, hmB₂⟩ : N) : H →L[ℂ] H))).re +
      (ω.toLinearMap (((⟨A₂, hmA₂⟩ : M) : H →L[ℂ] H) * ((⟨B₁, hmB₁⟩ : N) : H →L[ℂ] H))).re -
      (ω.toLinearMap (((⟨A₂, hmA₂⟩ : M) : H →L[ℂ] H) * ((⟨B₂, hmB₂⟩ : N) : H →L[ℂ] H))).re| ≤ 2
  rw [hterm ⟨A₁, hmA₁⟩ ⟨B₁, hmB₁⟩, hterm ⟨A₁, hmA₁⟩ ⟨B₂, hmB₂⟩,
    hterm ⟨A₂, hmA₂⟩ ⟨B₁, hmB₁⟩, hterm ⟨A₂, hmA₂⟩ ⟨B₂, hmB₂⟩,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  have hcombine :
      (∑ i : Fin n,
          (w i * ((φ i).toLinearMap (A₁ * B₁)).re + w i * ((φ i).toLinearMap (A₁ * B₂)).re +
            w i * ((φ i).toLinearMap (A₂ * B₁)).re -
            w i * ((φ i).toLinearMap (A₂ * B₂)).re)) =
        ∑ i : Fin n, w i * ((φ i).toLinearMap (chshOp A₁ A₂ B₁ B₂)).re := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [chshOp_eq_expanded, map_sub, map_add, map_add, Complex.sub_re, Complex.add_re,
      Complex.add_re]
    ring
  rw [hcombine]
  calc |∑ i : Fin n, w i * ((φ i).toLinearMap (chshOp A₁ A₂ B₁ B₂)).re|
      ≤ ∑ i : Fin n, |w i * ((φ i).toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, w i * 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw i)]
        exact mul_le_mul_of_nonneg_left
          (product_state_chsh_le_two hM hN (hφ i) hmA₁ hmA₂ hmB₁ hmB₂ hA₁ hA₂ hB₁ hB₂) (hw i)
    _ = (∑ i : Fin n, w i) * 2 := (Finset.sum_mul _ _ _).symm
    _ = 2 := by rw [hwsum, one_mul]

theorem separable_state_chsh_le_two {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsClosed (M : Set (H →L[ℂ] H))) (hN : IsClosed (N : Set (H →L[ℂ] H)))
    {ω : AlgebraicState H} (hsep : IsSeparableState M N ω)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hmA₁ : A₁ ∈ M) (hmA₂ : A₂ ∈ M) (hmB₁ : B₁ ∈ N) (hmB₂ : B₂ ∈ N)
    (hA₁ : IsSelfAdjointContraction A₁) (hA₂ : IsSelfAdjointContraction A₂)
    (hB₁ : IsSelfAdjointContraction B₁) (hB₂ : IsSelfAdjointContraction B₂) :
    |(ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| ≤ 2 := by
  classical
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let p11 : M × N := (⟨A₁, hmA₁⟩, ⟨B₁, hmB₁⟩)
  let p12 : M × N := (⟨A₁, hmA₁⟩, ⟨B₂, hmB₂⟩)
  let p21 : M × N := (⟨A₂, hmA₂⟩, ⟨B₁, hmB₁⟩)
  let p22 : M × N := (⟨A₂, hmA₂⟩, ⟨B₂, hmB₂⟩)
  let S : Finset (M × N) := {p11, p12, p21, p22}
  obtain ⟨σ, hσ, hclose⟩ := hsep S (ε / 4) (by positivity)
  have hσ2 := convex_separable_state_chsh_le_two hM hN hσ hmA₁ hmA₂ hmB₁ hmB₂ hA₁ hA₂ hB₁ hB₂
  have hd (p : M × N) (hp : p ∈ S) :
      |(ω.toLinearMap ((p.1 : H →L[ℂ] H) * (p.2 : H →L[ℂ] H))).re -
        (σ.toLinearMap ((p.1 : H →L[ℂ] H) * (p.2 : H →L[ℂ] H))).re| < ε / 4 := by
    have h := hclose p hp
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt h
  have h11 := hd p11 (by simp [S])
  have h12 := hd p12 (by simp [S])
  have h21 := hd p21 (by simp [S])
  have h22 := hd p22 (by simp [S])
  have hdiff : |(ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re -
      (σ.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| < ε := by
    rw [chshOp_eq_expanded, map_sub, map_add, map_add, map_sub, map_add, map_add,
      Complex.sub_re, Complex.add_re, Complex.add_re,
      Complex.sub_re, Complex.add_re, Complex.add_re]
    have hrearr :
        ((ω.toLinearMap (A₁ * B₁)).re + (ω.toLinearMap (A₁ * B₂)).re +
          (ω.toLinearMap (A₂ * B₁)).re - (ω.toLinearMap (A₂ * B₂)).re) -
        ((σ.toLinearMap (A₁ * B₁)).re + (σ.toLinearMap (A₁ * B₂)).re +
          (σ.toLinearMap (A₂ * B₁)).re - (σ.toLinearMap (A₂ * B₂)).re) =
        ((ω.toLinearMap (A₁ * B₁)).re - (σ.toLinearMap (A₁ * B₁)).re) +
        ((ω.toLinearMap (A₁ * B₂)).re - (σ.toLinearMap (A₁ * B₂)).re) +
        ((ω.toLinearMap (A₂ * B₁)).re - (σ.toLinearMap (A₂ * B₁)).re) -
        ((ω.toLinearMap (A₂ * B₂)).re - (σ.toLinearMap (A₂ * B₂)).re) := by ring
    rw [hrearr]
    have ht1 := abs_sub
      (((ω.toLinearMap (A₁ * B₁)).re - (σ.toLinearMap (A₁ * B₁)).re) +
        ((ω.toLinearMap (A₁ * B₂)).re - (σ.toLinearMap (A₁ * B₂)).re) +
        ((ω.toLinearMap (A₂ * B₁)).re - (σ.toLinearMap (A₂ * B₁)).re))
      ((ω.toLinearMap (A₂ * B₂)).re - (σ.toLinearMap (A₂ * B₂)).re)
    have ht2 := abs_add_le
      (((ω.toLinearMap (A₁ * B₁)).re - (σ.toLinearMap (A₁ * B₁)).re) +
        ((ω.toLinearMap (A₁ * B₂)).re - (σ.toLinearMap (A₁ * B₂)).re))
      ((ω.toLinearMap (A₂ * B₁)).re - (σ.toLinearMap (A₂ * B₁)).re)
    have ht3 := abs_add_le
      ((ω.toLinearMap (A₁ * B₁)).re - (σ.toLinearMap (A₁ * B₁)).re)
      ((ω.toLinearMap (A₁ * B₂)).re - (σ.toLinearMap (A₁ * B₂)).re)
    linarith
  have htri : |(ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| ≤
      |(σ.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| +
        |(ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re -
          (σ.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re| := by
    have heq : (ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re =
        (σ.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re +
          ((ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re -
            (σ.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re) := by ring
    conv_lhs => rw [heq]
    exact abs_add_le _ _
  linarith

theorem not_isSeparableState_of_chsh_gt_two {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hM : IsClosed (M : Set (H →L[ℂ] H))) (hN : IsClosed (N : Set (H →L[ℂ] H)))
    {ω : AlgebraicState H} {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hmA₁ : A₁ ∈ M) (hmA₂ : A₂ ∈ M) (hmB₁ : B₁ ∈ N) (hmB₂ : B₂ ∈ N)
    (hA₁ : IsSelfAdjointContraction A₁) (hA₂ : IsSelfAdjointContraction A₂)
    (hB₁ : IsSelfAdjointContraction B₁) (hB₂ : IsSelfAdjointContraction B₂)
    (hgt : 2 < (ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re) :
    ¬ IsSeparableState M N ω := by
  intro hsep
  have hle := separable_state_chsh_le_two hM hN hsep hmA₁ hmA₂ hmB₁ hmB₂ hA₁ hA₂ hB₁ hB₂
  linarith [le_abs_self (ω.toLinearMap (chshOp A₁ A₂ B₁ B₂)).re]

private theorem single_pvm_pair_inner_le (E : BorelPVM H)
    (g : ℝ → ℝ) (hmg : Measurable g) (hbg : ∀ t, |g t| ≤ 2)
    {B : H →L[ℂ] H} (hnB : ‖B‖ ≤ 1)
    (hcomm : ∀ (h : ℝ → ℂ) (hm : Measurable h) (C : ℝ) (hb : ∀ t, ‖h t‖ ≤ C),
      Commute (BorelPVM.offDiagOpB E h hm hb) B) (ψ : H) :
    ‖inner ℂ ψ ((BorelPVM.offDiagOpB E (fun t => (g t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hmg) (C := 2)
      (fun t => by simpa [Complex.norm_real] using hbg t) * B) ψ)‖ ≤
      ∫ t, |g t| ∂(BorelPVM.scalarPVMMeasureB E ψ) := by
  let p : ℝ → ℂ := fun t => (Real.sqrt |g t| : ℂ)
  let s : ℝ → ℂ := fun t => if 0 ≤ g t then (Real.sqrt |g t| : ℂ) else -(Real.sqrt |g t| : ℂ)
  have hmp : Measurable p :=
    Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (continuous_abs.measurable.comp hmg))
  have hms : Measurable s :=
    Measurable.ite (measurableSet_le (measurable_const (a := (0 : ℝ))) hmg) hmp hmp.neg
  have hbp (t : ℝ) : ‖p t‖ ≤ Real.sqrt 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt (hbg t)
  have hbs (t : ℝ) : ‖s t‖ ≤ Real.sqrt 2 := by
    dsimp only [s]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hbg t)
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt (hbg t)
  let P := BorelPVM.offDiagOpB E p hmp hbp
  let S := BorelPVM.offDiagOpB E s hms hbs
  have hPS : P * S = BorelPVM.offDiagOpB E (fun t => (g t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hmg) (C := 2)
      (fun t => by simpa [Complex.norm_real] using hbg t) := by
    change P.comp S = _
    rw [BorelPVM.offDiagOpB_mul E p s hmp hbp hms hbs (hms.mul hmp)
      (Cp := Real.sqrt 2 * Real.sqrt 2) (fun t => by
        rw [norm_mul]; exact mul_le_mul (hbs t) (hbp t) (norm_nonneg _) (Real.sqrt_nonneg _))]
    refine BorelPVM.offDiagOpB_congr E (funext fun t => ?_) _ _ _ _
    dsimp only [p, s]
    split_ifs with ht
    · rw [← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _), abs_of_nonneg ht]
    · rw [neg_mul, ← Complex.ofReal_mul, Real.mul_self_sqrt (abs_nonneg _),
        abs_of_neg (lt_of_not_ge ht), Complex.ofReal_neg, neg_neg]
  have hPsa : ContinuousLinearMap.adjoint P = P := by
    rw [BorelPVM.offDiagOpB_adjoint]
    exact BorelPVM.offDiagOpB_congr E (funext fun t => Complex.conj_ofReal _) _ _ _ _
  have hstep : inner ℂ ψ (((P * S) * B) ψ) = inner ℂ (P ψ) (B (S ψ)) := by
    change inner ℂ ψ (P (S (B ψ))) = inner ℂ (P ψ) (B (S ψ))
    rw [← ContinuousLinearMap.adjoint_inner_left P, hPsa]
    congr 1
    exact congrArg (fun T : H →L[ℂ] H => T ψ) (hcomm s hms (Real.sqrt 2) hbs).eq
  rw [← hPS, hstep]
  have hcs : ‖inner ℂ (P ψ) (B (S ψ))‖ ≤ ‖P ψ‖ * ‖S ψ‖ := by
    calc ‖inner ℂ (P ψ) (B (S ψ))‖ ≤ ‖P ψ‖ * ‖B (S ψ)‖ := norm_inner_le_norm _ _
      _ ≤ ‖P ψ‖ * (‖B‖ * ‖S ψ‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ ≤ ‖P ψ‖ * (1 * ‖S ψ‖) := by gcongr
      _ = ‖P ψ‖ * ‖S ψ‖ := by rw [one_mul]
  have hPn : ‖P ψ‖ ^ 2 = ∫ t, |g t| ∂(BorelPVM.scalarPVMMeasureB E ψ) := by
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [p]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]
  have hSn : ‖S ψ‖ ^ 2 = ∫ t, |g t| ∂(BorelPVM.scalarPVMMeasureB E ψ) := by
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    dsimp only [s]
    split_ifs
    · rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (abs_nonneg _)]
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (abs_nonneg _)]
  have hnormeq : ‖P ψ‖ = ‖S ψ‖ := by nlinarith [norm_nonneg (P ψ), norm_nonneg (S ψ), hPn, hSn]
  rw [← hnormeq, ← sq, hPn] at hcs
  exact hcs

theorem vectorState_chsh_le_two_of_single_pvm (E : BorelPVM H)
    {f₁ f₂ : ℝ → ℝ} (hm₁ : Measurable f₁) (hm₂ : Measurable f₂)
    (hb₁ : ∀ t, |f₁ t| ≤ 1) (hb₂ : ∀ t, |f₂ t| ≤ 1)
    {B₁ B₂ : H →L[ℂ] H} (hnB₁ : ‖B₁‖ ≤ 1) (hnB₂ : ‖B₂‖ ≤ 1)
    (hcomm₁ : ∀ (g : ℝ → ℂ) (hm : Measurable g) (C : ℝ) (hb : ∀ t, ‖g t‖ ≤ C),
      Commute (BorelPVM.offDiagOpB E g hm hb) B₁)
    (hcomm₂ : ∀ (g : ℝ → ℂ) (hm : Measurable g) (C : ℝ) (hb : ∀ t, ‖g t‖ ≤ C),
      Commute (BorelPVM.offDiagOpB E g hm hb) B₂)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    let A₁ := BorelPVM.offDiagOpB E (fun t => (f₁ t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm₁) (C := 1)
      (fun t => by simpa [Complex.norm_real] using hb₁ t)
    let A₂ := BorelPVM.offDiagOpB E (fun t => (f₂ t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm₂) (C := 1)
      (fun t => by simpa [Complex.norm_real] using hb₂ t)
    ‖inner ℂ ψ (chshOp A₁ A₂ B₁ B₂ ψ)‖ ≤ 2 := by
  intro A₁ A₂
  have hC : chshOp A₁ A₂ B₁ B₂ = (A₁ + A₂) * B₁ + (A₁ - A₂) * B₂ := by
    rw [chshOp_eq_expanded]; noncomm_ring
  have hadd : A₁ + A₂ = BorelPVM.offDiagOpB E (fun t => ((f₁ t + f₂ t : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm₁.add hm₂)) (C := 2)
      (fun t => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_add_le _ _).trans (by linarith [hb₁ t, hb₂ t])) := by
    symm
    rw [BorelPVM.offDiagOpB_congr E (funext fun t => Complex.ofReal_add _ _) _ _
      ((Complex.continuous_ofReal.measurable.comp hm₁).add
        (Complex.continuous_ofReal.measurable.comp hm₂))
      (C₂ := 2) (fun t => (norm_add_le _ _).trans (by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [hb₁ t, hb₂ t])),
      BorelPVM.offDiagOpB_add]
  have hsub : A₁ - A₂ = BorelPVM.offDiagOpB E (fun t => ((f₁ t - f₂ t : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (hm₁.sub hm₂)) (C := 2)
      (fun t => by
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by linarith [hb₁ t, hb₂ t])) := by
    symm
    rw [BorelPVM.offDiagOpB_congr E (funext fun t => Complex.ofReal_sub _ _) _ _
      ((Complex.continuous_ofReal.measurable.comp hm₁).sub
        (Complex.continuous_ofReal.measurable.comp hm₂))
      (C₂ := 2) (fun t => (norm_sub_le _ _).trans (by
        rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        linarith [hb₁ t, hb₂ t])),
      BorelPVM.offDiagOpB_sub]
  rw [hC, _root_.add_apply, inner_add_right, hadd, hsub]
  have hI1 := single_pvm_pair_inner_le E (fun t => f₁ t + f₂ t) (hm₁.add hm₂)
    (fun t => (abs_add_le _ _).trans (by linarith [hb₁ t, hb₂ t])) hnB₁ hcomm₁ ψ
  have hI2 := single_pvm_pair_inner_le E (fun t => f₁ t - f₂ t) (hm₁.sub hm₂)
    (fun t => (abs_sub _ _).trans (by linarith [hb₁ t, hb₂ t])) hnB₂ hcomm₂ ψ
  have hint1 : Integrable (fun t => |f₁ t + f₂ t|) (BorelPVM.scalarPVMMeasureB E ψ) :=
    (integrable_const (2 : ℝ)).mono'
      (continuous_abs.measurable.comp (hm₁.add hm₂)).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_add_le _ _).trans (by linarith [hb₁ t, hb₂ t]))
  have hint2 : Integrable (fun t => |f₁ t - f₂ t|) (BorelPVM.scalarPVMMeasureB E ψ) :=
    (integrable_const (2 : ℝ)).mono'
      (continuous_abs.measurable.comp (hm₁.sub hm₂)).aestronglyMeasurable
      (ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact (abs_sub _ _).trans (by linarith [hb₁ t, hb₂ t]))
  calc ‖inner ℂ ψ (((BorelPVM.offDiagOpB E (fun t => ((f₁ t + f₂ t : ℝ) : ℂ)) _ _) * B₁) ψ) +
          inner ℂ ψ (((BorelPVM.offDiagOpB E (fun t => ((f₁ t - f₂ t : ℝ) : ℂ)) _ _) * B₂) ψ)‖
      ≤ ‖inner ℂ ψ (((BorelPVM.offDiagOpB E (fun t => ((f₁ t + f₂ t : ℝ) : ℂ)) _ _) * B₁) ψ)‖ +
        ‖inner ℂ ψ (((BorelPVM.offDiagOpB E (fun t => ((f₁ t - f₂ t : ℝ) : ℂ)) _ _) * B₂) ψ)‖ :=
        norm_add_le _ _
    _ ≤ (∫ t, |f₁ t + f₂ t| ∂(BorelPVM.scalarPVMMeasureB E ψ)) +
        (∫ t, |f₁ t - f₂ t| ∂(BorelPVM.scalarPVMMeasureB E ψ)) := add_le_add hI1 hI2
    _ = ∫ t, (|f₁ t + f₂ t| + |f₁ t - f₂ t|) ∂(BorelPVM.scalarPVMMeasureB E ψ) :=
        (integral_add hint1 hint2).symm
    _ ≤ ∫ _t, (2 : ℝ) ∂(BorelPVM.scalarPVMMeasureB E ψ) := by
        refine integral_mono (hint1.add hint2) (integrable_const 2) fun t => ?_
        have h1' := abs_le.mp (hb₁ t)
        have h2' := abs_le.mp (hb₂ t)
        rcases le_total 0 (f₁ t + f₂ t) with hp | hp <;>
          rcases le_total 0 (f₁ t - f₂ t) with hm | hm
        · rw [abs_of_nonneg hp, abs_of_nonneg hm]; linarith
        · rw [abs_of_nonneg hp, abs_of_nonpos hm]; linarith
        · rw [abs_of_nonpos hp, abs_of_nonneg hm]; linarith
        · rw [abs_of_nonpos hp, abs_of_nonpos hm]; linarith
    _ = 2 := by
        rw [integral_const, smul_eq_mul, Measure.real, BorelPVM.scalarPVMMeasureB_univ,
          hψ, mul_one, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]

end AlgebraicBellCHSH

section AbstractPseudospinCHSH

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def pseudospinProjPlus (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℂ)) • (1 + Z)

def pseudospinProjMinus (Z : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℂ)) • (1 - Z)

def pseudospinX (Z U : H →L[ℂ] H) : H →L[ℂ] H :=
  U * pseudospinProjPlus Z + star U * pseudospinProjMinus Z

private theorem norm_unitary_apply {V : H →L[ℂ] H} (hV : star V * V = 1) (x : H) :
    ‖V x‖ = ‖x‖ := by
  have hsq : ‖V x‖ ^ 2 = ‖x‖ ^ 2 := by
    have h1 : inner ℂ (V x) (V x) = ((‖V x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
      exact (Complex.ofReal_pow ‖V x‖ 2).symm
    have h2 : inner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
      exact (Complex.ofReal_pow ‖x‖ 2).symm
    have hin : ((‖V x‖ ^ 2 : ℝ) : ℂ) = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
      rw [← h1, ← h2, ← ContinuousLinearMap.adjoint_inner_right V,
        ← ContinuousLinearMap.star_eq_adjoint]
      change inner ℂ x ((star V * V) x) = _
      rw [hV]; rfl
    exact Complex.ofReal_injective hin
  nlinarith [norm_nonneg (V x), norm_nonneg x, hsq]

private theorem pseudospinProjPlus_norm_le {Z : H →L[ℂ] H}
    (hZ : IsSelfAdjointInvolution Z) (x : H) :
    ‖pseudospinProjPlus Z x‖ ≤ ‖x‖ := by
  have hsa : IsSelfAdjoint (pseudospinProjPlus Z) := by
    change star (((1 / 2 : ℂ)) • (1 + Z)) = ((1 / 2 : ℂ)) • (1 + Z)
    rw [star_smul, star_add, star_one, hZ.1.star_eq]; congr 1; simp
  have hid : pseudospinProjPlus Z * pseudospinProjPlus Z = pseudospinProjPlus Z := by
    dsimp only [pseudospinProjPlus]
    rw [smul_mul_smul_comm]
    have hmul : (1 + Z) * (1 + Z) = (2 : ℂ) • (1 + Z) := by
      have h1 : (1 + Z) * (1 + Z) = 1 + Z + Z + Z * Z := by noncomm_ring
      rw [h1, hZ.2]; module
    rw [hmul, smul_smul]; congr 1; norm_num
  have hsq : ‖pseudospinProjPlus Z x‖ ^ 2 ≤ ‖x‖ * ‖pseudospinProjPlus Z x‖ := by
    have hin : ((‖pseudospinProjPlus Z x‖ ^ 2 : ℝ) : ℂ) =
        inner ℂ x (pseudospinProjPlus Z x) := by
      have h1 : inner ℂ (pseudospinProjPlus Z x) (pseudospinProjPlus Z x) =
          ((‖pseudospinProjPlus Z x‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), RCLike.ofReal_eq_complex_ofReal]
        exact (Complex.ofReal_pow ‖pseudospinProjPlus Z x‖ 2).symm
      rw [← h1, ← ContinuousLinearMap.adjoint_inner_right (pseudospinProjPlus Z) x,
        ← ContinuousLinearMap.star_eq_adjoint, hsa.star_eq]
      change inner ℂ x ((pseudospinProjPlus Z * pseudospinProjPlus Z) x) = _
      rw [hid]
    have hle : ‖inner ℂ x (pseudospinProjPlus Z x)‖ ≤ ‖x‖ * ‖pseudospinProjPlus Z x‖ :=
      norm_inner_le_norm _ _
    rw [← hin, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hle
    exact hle
  by_cases h0 : ‖pseudospinProjPlus Z x‖ = 0
  · rw [h0]; exact norm_nonneg x
  · have hpos : 0 < ‖pseudospinProjPlus Z x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

private theorem pseudospinProjMinus_norm_le {Z : H →L[ℂ] H}
    (hZ : IsSelfAdjointInvolution Z) (x : H) :
    ‖pseudospinProjMinus Z x‖ ≤ ‖x‖ := by
  have hneg : IsSelfAdjointInvolution (-Z) :=
    ⟨by change star (-Z) = -Z; rw [star_neg, hZ.1.star_eq],
     by rw [neg_mul_neg, hZ.2]⟩
  have heq : pseudospinProjMinus Z = pseudospinProjPlus (-Z) := by
    simp only [pseudospinProjMinus, pseudospinProjPlus, sub_eq_add_neg]
  rw [heq]
  exact pseudospinProjPlus_norm_le hneg x

theorem pseudospinX_involution_and_anticomm {Z U : H →L[ℂ] H}
    (hZ : IsSelfAdjointInvolution Z)
    (hU1 : star U * U = 1) (hU2 : U * star U = 1)
    (hanti : Z * U = -(U * Z)) :
    IsSelfAdjointInvolution (pseudospinX Z U) ∧
      Z * pseudospinX Z U = -(pseudospinX Z U * Z) := by
  have hanti_star : Z * star U = -(star U * Z) := by
    have h := congrArg star hanti
    rw [star_neg, star_mul, star_mul, hZ.1.star_eq] at h
    exact neg_eq_iff_eq_neg.mp h.symm
  have hPp_star : star (pseudospinProjPlus Z) = pseudospinProjPlus Z := by
    dsimp only [pseudospinProjPlus]
    rw [star_smul, star_add, star_one, hZ.1.star_eq]; congr 1; simp
  have hPm_star : star (pseudospinProjMinus Z) = pseudospinProjMinus Z := by
    dsimp only [pseudospinProjMinus]
    rw [star_smul, star_sub, star_one, hZ.1.star_eq]; congr 1; simp
  have hPp_U : pseudospinProjPlus Z * U = U * pseudospinProjMinus Z := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, hanti, mul_sub, mul_one, sub_eq_add_neg]
  have hPm_U : pseudospinProjMinus Z * U = U * pseudospinProjPlus Z := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, hanti, mul_add, mul_one, sub_neg_eq_add]
  have hPp_Us : pseudospinProjPlus Z * star U = star U * pseudospinProjMinus Z := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [smul_mul_assoc, mul_smul_comm, add_mul, one_mul, hanti_star, mul_sub, mul_one,
      sub_eq_add_neg]
  have hPm_Us : pseudospinProjMinus Z * star U = star U * pseudospinProjPlus Z := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [smul_mul_assoc, mul_smul_comm, sub_mul, one_mul, hanti_star, mul_add, mul_one,
      sub_neg_eq_add]
  have hPp_Pm : pseudospinProjPlus Z * pseudospinProjMinus Z = 0 := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [smul_mul_smul_comm]
    have h0 : (1 + Z) * (1 - Z) = 0 := by
      have he : (1 + Z) * (1 - Z) = 1 - Z * Z := by noncomm_ring
      rw [he, hZ.2, sub_self]
    rw [h0, smul_zero]
  have hPm_Pp : pseudospinProjMinus Z * pseudospinProjPlus Z = 0 := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [smul_mul_smul_comm]
    have h0 : (1 - Z) * (1 + Z) = 0 := by
      have he : (1 - Z) * (1 + Z) = 1 - Z * Z := by noncomm_ring
      rw [he, hZ.2, sub_self]
    rw [h0, smul_zero]
  have hPp_sq : pseudospinProjPlus Z * pseudospinProjPlus Z = pseudospinProjPlus Z := by
    dsimp only [pseudospinProjPlus]
    rw [smul_mul_smul_comm]
    have h0 : (1 + Z) * (1 + Z) = (2 : ℂ) • (1 + Z) := by
      have he : (1 + Z) * (1 + Z) = 1 + Z + Z + Z * Z := by noncomm_ring
      rw [he, hZ.2]; module
    rw [h0, smul_smul]; congr 1; norm_num
  have hPm_sq : pseudospinProjMinus Z * pseudospinProjMinus Z = pseudospinProjMinus Z := by
    dsimp only [pseudospinProjMinus]
    rw [smul_mul_smul_comm]
    have h0 : (1 - Z) * (1 - Z) = (2 : ℂ) • (1 - Z) := by
      have he : (1 - Z) * (1 - Z) = 1 - Z - Z + Z * Z := by noncomm_ring
      rw [he, hZ.2]; module
    rw [h0, smul_smul]; congr 1; norm_num
  have hsumP : pseudospinProjPlus Z + pseudospinProjMinus Z = 1 := by
    dsimp only [pseudospinProjPlus, pseudospinProjMinus]
    rw [← smul_add]
    have h2 : (1 + Z) + (1 - Z) = (2 : ℂ) • (1 : H →L[ℂ] H) := by module
    rw [h2, smul_smul]; norm_num
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change star (U * pseudospinProjPlus Z + star U * pseudospinProjMinus Z) =
      U * pseudospinProjPlus Z + star U * pseudospinProjMinus Z
    rw [star_add, star_mul, star_mul, star_star, hPp_star, hPm_star, hPp_Us, hPm_U, add_comm]
  · dsimp only [pseudospinX]
    rw [add_mul, mul_add, mul_add]
    have t1 : U * pseudospinProjPlus Z * (U * pseudospinProjPlus Z) = 0 := by
      rw [mul_assoc, ← mul_assoc (pseudospinProjPlus Z), hPp_U, mul_assoc, hPm_Pp, mul_zero,
        mul_zero]
    have t2 : U * pseudospinProjPlus Z * (star U * pseudospinProjMinus Z) =
        pseudospinProjMinus Z := by
      rw [mul_assoc, ← mul_assoc (pseudospinProjPlus Z), hPp_Us, mul_assoc, hPm_sq, ← mul_assoc,
        hU2, one_mul]
    have t3 : star U * pseudospinProjMinus Z * (U * pseudospinProjPlus Z) =
        pseudospinProjPlus Z := by
      rw [mul_assoc, ← mul_assoc (pseudospinProjMinus Z), hPm_U, mul_assoc, hPp_sq, ← mul_assoc,
        hU1, one_mul]
    have t4 : star U * pseudospinProjMinus Z * (star U * pseudospinProjMinus Z) = 0 := by
      rw [mul_assoc, ← mul_assoc (pseudospinProjMinus Z), hPm_Us, mul_assoc, hPp_Pm, mul_zero,
        mul_zero]
    rw [t1, t2, t3, t4, zero_add, add_zero, add_comm, hsumP]
  · dsimp only [pseudospinX]
    have hZPp : Z * pseudospinProjPlus Z = pseudospinProjPlus Z := by
      dsimp only [pseudospinProjPlus]
      rw [mul_smul_comm, mul_add, mul_one, hZ.2, add_comm]
    have hZPm : Z * pseudospinProjMinus Z = -pseudospinProjMinus Z := by
      dsimp only [pseudospinProjMinus]
      rw [mul_smul_comm, mul_sub, mul_one, hZ.2, ← smul_neg, neg_sub]
    have hPpZ : pseudospinProjPlus Z * Z = pseudospinProjPlus Z := by
      dsimp only [pseudospinProjPlus]
      rw [smul_mul_assoc, add_mul, one_mul, hZ.2, add_comm]
    have hPmZ : pseudospinProjMinus Z * Z = -pseudospinProjMinus Z := by
      dsimp only [pseudospinProjMinus]
      rw [smul_mul_assoc, sub_mul, one_mul, hZ.2, ← smul_neg, neg_sub]
    rw [mul_add, add_mul, ← mul_assoc, ← mul_assoc, hanti, hanti_star,
      neg_mul, neg_mul, mul_assoc, mul_assoc, hZPp, hZPm, mul_assoc, mul_assoc, hPpZ, hPmZ]
    simp [add_comm]

private theorem pseudospin_XX_lower_bound {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hcomm : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    {Ω : H} (hΩ : ‖Ω‖ = 1)
    {ZR UR ZL UL : H →L[ℂ] H}
    (hmZR : ZR ∈ M) (hmUR : UR ∈ M) (hmZL : ZL ∈ N) (hmUL : UL ∈ N)
    (hZR : IsSelfAdjointInvolution ZR) (hZL : IsSelfAdjointInvolution ZL)
    (hUR1 : star UR * UR = 1) (hUR2 : UR * star UR = 1)
    (hUL1 : star UL * UL = 1) (hUL2 : UL * star UL = 1) :
    1 - (1 / 4 : ℝ) * ‖(ZR - ZL) Ω‖ ^ 2 - ‖(ZR - ZL) Ω‖ - 2 * ‖(UR * UL - 1) Ω‖ ≤
      (inner ℂ Ω ((pseudospinX ZR UR * pseudospinX ZL UL) Ω)).re := by
  let PpR := pseudospinProjPlus ZR
  let PmR := pseudospinProjMinus ZR
  let PpL := pseudospinProjPlus ZL
  let PmL := pseudospinProjMinus ZL
  have hmPpR : PpR ∈ M := M.smul_mem (add_mem M.one_mem hmZR) _
  have hmPmR : PmR ∈ M := M.smul_mem (sub_mem M.one_mem hmZR) _
  have hmPpL : PpL ∈ N := N.smul_mem (add_mem N.one_mem hmZL) _
  have hmPmL : PmL ∈ N := N.smul_mem (sub_mem N.one_mem hmZL) _
  have hZZ : (inner ℂ Ω ((ZR * ZL) Ω)).re = 1 - (1 / 2 : ℝ) * ‖(ZR - ZL) Ω‖ ^ 2 := by
    have h1 := norm_sub_sq_complex (ZR Ω) (ZL Ω)
    have hnR : ‖ZR Ω‖ = 1 := by
      rw [norm_unitary_apply (by rw [hZR.1.star_eq, hZR.2]), hΩ]
    have hnL : ‖ZL Ω‖ = 1 := by
      rw [norm_unitary_apply (by rw [hZL.1.star_eq, hZL.2]), hΩ]
    have hin : inner ℂ (ZR Ω) (ZL Ω) = inner ℂ Ω ((ZR * ZL) Ω) := by
      rw [← ContinuousLinearMap.adjoint_inner_right ZR, ← ContinuousLinearMap.star_eq_adjoint,
        hZR.1.star_eq]
      rfl
    change _ = 1 - (1 / 2 : ℝ) * ‖ZR Ω - ZL Ω‖ ^ 2
    rw [h1, hnR, hnL, hin]; ring
  have hXX : pseudospinX ZR UR * pseudospinX ZL UL =
      (UR * UL) * (PpR * PpL) + (star UR * star UL) * (PmR * PmL) +
        (UR * star UL) * (PpR * PmL) + (star UR * UL) * (PmR * PpL) := by
    dsimp only [pseudospinX]
    have c1 := (hcomm PpR hmPpR UL hmUL).eq
    have c2 := (hcomm PmR hmPmR (star UL) (star_mem hmUL)).eq
    have c3 := (hcomm PpR hmPpR (star UL) (star_mem hmUL)).eq
    have c4 := (hcomm PmR hmPmR UL hmUL).eq
    calc (UR * PpR + star UR * PmR) * (UL * PpL + star UL * PmL)
        = UR * (PpR * UL) * PpL + UR * (PpR * star UL) * PmL +
          star UR * (PmR * UL) * PpL + star UR * (PmR * star UL) * PmL := by noncomm_ring
      _ = UR * (UL * PpR) * PpL + UR * (star UL * PpR) * PmL +
          star UR * (UL * PmR) * PpL + star UR * (star UL * PmR) * PmL := by rw [c1, c2, c3, c4]
      _ = _ := by noncomm_ring
  have hstar_UU : star (UR * UL) = star UR * star UL := by
    rw [star_mul]
    exact (hcomm (star UR) (star_mem hmUR) (star UL) (star_mem hmUL)).symm.eq
  have hUstar_U_norm : ‖(star UR * star UL - 1) Ω‖ = ‖(UR * UL - 1) Ω‖ := by
    have hunit : star (UR * UL) * (UR * UL) = 1 := by
      calc star (UR * UL) * (UR * UL)
          = star UL * (star UR * UR) * UL := by rw [star_mul]; noncomm_ring
        _ = 1 := by rw [hUR1, mul_one, hUL1]
    have hmul : (UR * UL) * (star UR * star UL - 1) = 1 - UR * UL := by
      rw [mul_sub, mul_one]
      have c := (hcomm (star UR) (star_mem hmUR) UL hmUL).symm.eq
      calc UR * UL * (star UR * star UL) - UR * UL
          = UR * (UL * star UR) * star UL - UR * UL := by noncomm_ring
        _ = UR * (star UR * UL) * star UL - UR * UL := by rw [c]
        _ = (UR * star UR) * (UL * star UL) - UR * UL := by noncomm_ring
        _ = 1 - UR * UL := by rw [hUR2, hUL2, mul_one]
    have hn := norm_unitary_apply hunit ((star UR * star UL - 1) Ω)
    change ‖((UR * UL) * (star UR * star UL - 1)) Ω‖ = ‖(star UR * star UL - 1) Ω‖ at hn
    rw [hmul] at hn
    rw [← hn]
    exact norm_sub_rev _ _
  have hunit_err (W P : H →L[ℂ] H) (hP : ‖P Ω‖ ≤ 1) :
      (inner ℂ Ω (P Ω)).re - ‖(star W - 1) Ω‖ ≤ (inner ℂ Ω ((W * P) Ω)).re := by
    have hdecomp : inner ℂ Ω ((W * P) Ω) =
        inner ℂ Ω (P Ω) + inner ℂ ((star W - 1) Ω) (P Ω) := by
      change inner ℂ Ω (W (P Ω)) = inner ℂ Ω (P Ω) + inner ℂ ((star W) Ω - Ω) (P Ω)
      rw [inner_sub_left, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left]
      ring
    rw [hdecomp, Complex.add_re]
    have hcs : |(inner ℂ ((star W - 1) Ω) (P Ω)).re| ≤ ‖(star W - 1) Ω‖ :=
      (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
        (by nlinarith [norm_nonneg ((star W - 1) Ω), hP]))
    linarith [(abs_le.mp hcs).1]
  have ht1 : (inner ℂ Ω ((PpR * PpL) Ω)).re - ‖(UR * UL - 1) Ω‖ ≤
      (inner ℂ Ω (((UR * UL) * (PpR * PpL)) Ω)).re := by
    have h := hunit_err (UR * UL) (PpR * PpL)
      ((pseudospinProjPlus_norm_le hZR _).trans ((pseudospinProjPlus_norm_le hZL Ω).trans hΩ.le))
    rwa [hstar_UU, hUstar_U_norm] at h
  have ht2 : (inner ℂ Ω ((PmR * PmL) Ω)).re - ‖(UR * UL - 1) Ω‖ ≤
      (inner ℂ Ω (((star UR * star UL) * (PmR * PmL)) Ω)).re := by
    have h := hunit_err (star UR * star UL) (PmR * PmL)
      ((pseudospinProjMinus_norm_le hZR _).trans ((pseudospinProjMinus_norm_le hZL Ω).trans hΩ.le))
    have hst : star (star UR * star UL) = UR * UL := by rw [← hstar_UU, star_star]
    rwa [hst] at h
  have hpm_bound (V : H →L[ℂ] H) (hV : star V * V = 1) (P : H →L[ℂ] H) :
      -(‖P Ω‖) ≤ (inner ℂ Ω ((V * P) Ω)).re := by
    have hcs : |(inner ℂ Ω ((V * P) Ω)).re| ≤ ‖P Ω‖ := by
      refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
      rw [hΩ, one_mul]
      exact (norm_unitary_apply hV (P Ω)).le
    linarith [(abs_le.mp hcs).1]
  have hUR_ULs : star (UR * star UL) * (UR * star UL) = 1 := by
    calc star (UR * star UL) * (UR * star UL)
        = UL * (star UR * UR) * star UL := by rw [star_mul, star_star]; noncomm_ring
      _ = 1 := by rw [hUR1, mul_one, hUL2]
  have hURs_UL : star (star UR * UL) * (star UR * UL) = 1 := by
    calc star (star UR * UL) * (star UR * UL)
        = star UL * (UR * star UR) * UL := by rw [star_mul, star_star]; noncomm_ring
      _ = 1 := by rw [hUR2, mul_one, hUL1]
  have hn3 : ‖(PpR * PmL) Ω‖ ≤ (1 / 2 : ℝ) * ‖(ZR - ZL) Ω‖ := by
    have hPpR_PmL : PpR * PmL = ((1 / 2 : ℂ)) • (PpR * (ZR - ZL)) := by
      dsimp only [PpR, PmL, pseudospinProjPlus, pseudospinProjMinus]
      have h1 : (1 + ZR) * ZR = 1 + ZR := by rw [add_mul, one_mul, hZR.2, add_comm]
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_sub, mul_sub, mul_one, h1]
    rw [hPpR_PmL]
    change ‖((1 / 2 : ℂ)) • PpR ((ZR - ZL) Ω)‖ ≤ _
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    exact mul_le_mul_of_nonneg_left (pseudospinProjPlus_norm_le hZR _) (by norm_num)
  have hn4 : ‖(PmR * PpL) Ω‖ ≤ (1 / 2 : ℝ) * ‖(ZR - ZL) Ω‖ := by
    have hPmR_PpL : PmR * PpL = ((1 / 2 : ℂ)) • (PpL * (ZL - ZR)) := by
      rw [(hcomm PmR hmPmR PpL hmPpL).eq]
      dsimp only [PpL, PmR, pseudospinProjPlus, pseudospinProjMinus]
      have h1 : (1 + ZL) * ZL = 1 + ZL := by rw [add_mul, one_mul, hZL.2, add_comm]
      rw [mul_smul_comm, smul_mul_assoc, smul_mul_assoc, mul_sub, mul_sub, mul_one, h1]
    rw [hPmR_PpL]
    change ‖((1 / 2 : ℂ)) • PpL ((ZL - ZR) Ω)‖ ≤ _
    rw [norm_smul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have hrev : ‖(ZL - ZR) Ω‖ = ‖(ZR - ZL) Ω‖ := norm_sub_rev _ _
    rw [← hrev]
    exact mul_le_mul_of_nonneg_left (pseudospinProjPlus_norm_le hZL _) (by norm_num)
  have hdiag_re : (inner ℂ Ω ((PpR * PpL) Ω)).re + (inner ℂ Ω ((PmR * PmL) Ω)).re =
      1 - (1 / 4 : ℝ) * ‖(ZR - ZL) Ω‖ ^ 2 := by
    have hPdiag : PpR * PpL + PmR * PmL = ((1 / 2 : ℂ)) • (1 + ZR * ZL) := by
      dsimp only [PpR, PmR, PpL, PmL, pseudospinProjPlus, pseudospinProjMinus]
      rw [smul_mul_smul_comm, smul_mul_smul_comm, ← smul_add]
      have h2 : (1 + ZR) * (1 + ZL) + (1 - ZR) * (1 - ZL) = (2 : ℂ) • (1 + ZR * ZL) := by
        have he : (1 + ZR) * (1 + ZL) + (1 - ZR) * (1 - ZL) =
            1 + 1 + ZR * ZL + ZR * ZL := by noncomm_ring
        rw [he]; module
      rw [h2, smul_smul]; congr 1; norm_num
    have hsum : inner ℂ Ω ((PpR * PpL) Ω) + inner ℂ Ω ((PmR * PmL) Ω) =
        inner ℂ Ω ((PpR * PpL + PmR * PmL) Ω) := (inner_add_right _ _ _).symm
    rw [← Complex.add_re, hsum, hPdiag]
    change (inner ℂ Ω (((1 / 2 : ℂ)) • (Ω + (ZR * ZL) Ω))).re = _
    have hΩ1 : inner ℂ Ω Ω = 1 := by rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), hΩ]; simp
    rw [inner_smul_right, inner_add_right, hΩ1, Complex.mul_re, Complex.add_re, Complex.one_re,
      show ((1 / 2 : ℂ)).re = 1 / 2 by norm_num,
      show ((1 / 2 : ℂ)).im = 0 by norm_num, hZZ]
    ring
  rw [hXX]
  change _ ≤ (inner ℂ Ω (((UR * UL) * (PpR * PpL)) Ω +
    ((star UR * star UL) * (PmR * PmL)) Ω +
    ((UR * star UL) * (PpR * PmL)) Ω +
    ((star UR * UL) * (PmR * PpL)) Ω)).re
  rw [inner_add_right, inner_add_right, inner_add_right,
    Complex.add_re, Complex.add_re, Complex.add_re]
  have ht3 := le_trans (neg_le_neg hn3) (hpm_bound (UR * star UL) hUR_ULs (PpR * PmL))
  have ht4 := le_trans (neg_le_neg hn4) (hpm_bound (star UR * UL) hURs_UL (PmR * PpL))
  linarith [ht1, ht2, ht3, ht4, hdiag_re]

theorem pseudospin_chsh_lower_bound {M N : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hcomm : ∀ a ∈ M, ∀ b ∈ N, Commute a b)
    {Ω : H} (hΩ : ‖Ω‖ = 1)
    {ZR UR ZL UL : H →L[ℂ] H}
    (hmZR : ZR ∈ M) (hmUR : UR ∈ M) (hmZL : ZL ∈ N) (hmUL : UL ∈ N)
    (hZR : IsSelfAdjointInvolution ZR) (hZL : IsSelfAdjointInvolution ZL)
    (hUR1 : star UR * UR = 1) (hUR2 : UR * star UR = 1)
    (hUL1 : star UL * UL = 1) (hUL2 : UL * star UL = 1)
    (hantiR : ZR * UR = -(UR * ZR)) (hantiL : ZL * UL = -(UL * ZL)) :
    let XR := pseudospinX ZR UR
    let XL := pseudospinX ZL UL
    let B₁ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL + XL)
    let B₂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL - XL)
    ZR ∈ M ∧ XR ∈ M ∧ B₁ ∈ N ∧ B₂ ∈ N ∧
    IsSelfAdjointInvolution ZR ∧ IsSelfAdjointInvolution XR ∧
    IsSelfAdjointInvolution B₁ ∧ IsSelfAdjointInvolution B₂ ∧
    2 * Real.sqrt 2 - Real.sqrt 2 *
        ((3 / 4 : ℝ) * ‖(ZR - ZL) Ω‖ ^ 2 + ‖(ZR - ZL) Ω‖ + 2 * ‖(UR * UL - 1) Ω‖) ≤
      (inner ℂ Ω (chshOp ZR XR B₁ B₂ Ω)).re := by
  intro XR XL B₁ B₂
  obtain ⟨hXR, _⟩ := pseudospinX_involution_and_anticomm hZR hUR1 hUR2 hantiR
  obtain ⟨hXL, hantiXL⟩ := pseudospinX_involution_and_anticomm hZL hUL1 hUL2 hantiL
  have hmXR : XR ∈ M :=
    add_mem (mul_mem hmUR (M.smul_mem (add_mem M.one_mem hmZR) _))
      (mul_mem (star_mem hmUR) (M.smul_mem (sub_mem M.one_mem hmZR) _))
  have hmXL : XL ∈ N :=
    add_mem (mul_mem hmUL (N.smul_mem (add_mem N.one_mem hmZL) _))
      (mul_mem (star_mem hmUL) (N.smul_mem (sub_mem N.one_mem hmZL) _))
  have hmB₁ : B₁ ∈ N := N.smul_mem (add_mem hmZL hmXL) _
  have hmB₂ : B₂ ∈ N := N.smul_mem (sub_mem hmZL hmXL) _
  have hc2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by
    norm_cast
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hB₁_inv : IsSelfAdjointInvolution B₁ := by
    refine ⟨?_, ?_⟩
    · change star (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL + XL)) = _
      rw [star_smul, star_add, hZL.1.star_eq, hXL.1.star_eq, Complex.star_def, Complex.conj_ofReal]
    · dsimp only [B₁]
      rw [smul_mul_smul_comm]
      have hsq : (ZL + XL) * (ZL + XL) = (2 : ℂ) • (1 : H →L[ℂ] H) := by
        have he : (ZL + XL) * (ZL + XL) = ZL * ZL + ZL * XL + XL * ZL + XL * XL := by noncomm_ring
        rw [he, hZL.2, hXL.2, hantiXL]; module
      rw [hsq, smul_smul, hc2, one_smul]
  have hB₂_inv : IsSelfAdjointInvolution B₂ := by
    refine ⟨?_, ?_⟩
    · change star (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL - XL)) = _
      rw [star_smul, star_sub, hZL.1.star_eq, hXL.1.star_eq, Complex.star_def, Complex.conj_ofReal]
    · dsimp only [B₂]
      rw [smul_mul_smul_comm]
      have hsq : (ZL - XL) * (ZL - XL) = (2 : ℂ) • (1 : H →L[ℂ] H) := by
        have he : (ZL - XL) * (ZL - XL) = ZL * ZL - ZL * XL - XL * ZL + XL * XL := by noncomm_ring
        rw [he, hZL.2, hXL.2, hantiXL]; module
      rw [hsq, smul_smul, hc2, one_smul]
  refine ⟨hmZR, hmXR, hmB₁, hmB₂, hZR, hXR, hB₁_inv, hB₂_inv, ?_⟩
  have h2div : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (2 : ℂ) = ((Real.sqrt 2 : ℝ) : ℂ) := by
    norm_cast; ring
  have hBsum : B₁ + B₂ = ((Real.sqrt 2 : ℝ) : ℂ) • ZL := by
    dsimp only [B₁, B₂]
    rw [← smul_add, show (ZL + XL) + (ZL - XL) = (2 : ℂ) • ZL by module, smul_smul, h2div]
  have hBdiff : B₁ - B₂ = ((Real.sqrt 2 : ℝ) : ℂ) • XL := by
    dsimp only [B₁, B₂]
    rw [← smul_sub, show (ZL + XL) - (ZL - XL) = (2 : ℂ) • XL by module, smul_smul, h2div]
  have hC : chshOp ZR XR B₁ B₂ = ((Real.sqrt 2 : ℝ) : ℂ) • (ZR * ZL + XR * XL) := by
    rw [chshOp, hBsum, hBdiff, mul_smul_comm, mul_smul_comm, smul_add]
  have hCre : (inner ℂ Ω (chshOp ZR XR B₁ B₂ Ω)).re =
      Real.sqrt 2 * ((inner ℂ Ω ((ZR * ZL) Ω)).re + (inner ℂ Ω ((XR * XL) Ω)).re) := by
    rw [hC]
    change (inner ℂ Ω (((Real.sqrt 2 : ℝ) : ℂ) • ((ZR * ZL) Ω + (XR * XL) Ω))).re = _
    rw [inner_smul_right, inner_add_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.add_re]
  have hZZ : (inner ℂ Ω ((ZR * ZL) Ω)).re = 1 - (1 / 2 : ℝ) * ‖(ZR - ZL) Ω‖ ^ 2 := by
    have h1 := norm_sub_sq_complex (ZR Ω) (ZL Ω)
    have hnR : ‖ZR Ω‖ = 1 := by
      rw [norm_unitary_apply (by rw [hZR.1.star_eq, hZR.2]), hΩ]
    have hnL : ‖ZL Ω‖ = 1 := by
      rw [norm_unitary_apply (by rw [hZL.1.star_eq, hZL.2]), hΩ]
    have hin : inner ℂ (ZR Ω) (ZL Ω) = inner ℂ Ω ((ZR * ZL) Ω) := by
      rw [← ContinuousLinearMap.adjoint_inner_right ZR, ← ContinuousLinearMap.star_eq_adjoint,
        hZR.1.star_eq]
      rfl
    change _ = 1 - (1 / 2 : ℝ) * ‖ZR Ω - ZL Ω‖ ^ 2
    rw [h1, hnR, hnL, hin]; ring
  have hXX := pseudospin_XX_lower_bound hcomm hΩ hmZR hmUR hmZL hmUL hZR hZL hUR1 hUR2 hUL1 hUL2
  rw [hCre]
  have hsum_ge : 2 - ((3 / 4 : ℝ) * ‖(ZR - ZL) Ω‖ ^ 2 + ‖(ZR - ZL) Ω‖ +
      2 * ‖(UR * UL - 1) Ω‖) ≤
      (inner ℂ Ω ((ZR * ZL) Ω)).re + (inner ℂ Ω ((XR * XL) Ω)).re := by
    linarith [hZZ, hXX]
  linarith [mul_le_mul_of_nonneg_left hsum_ge (Real.sqrt_nonneg 2)]

end AbstractPseudospinCHSH

section VacuumNonFactorizability

theorem standardModularData_eq_scalar_of_productState {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    (hprod : IsProductState S.M.toStarSubalgebra S.M.commutant.toStarSubalgebra
      (vectorState S.xi S.norm_xi))
    {a : H →L[ℂ] H} (ha : a ∈ S.M) :
    a = inner ℂ S.xi (a S.xi) • (1 : H →L[ℂ] H) := by
  obtain ⟨ωM, ωN, hfac⟩ := hprod
  have hωM (x : S.M.toStarSubalgebra) :
      ωM.toLinearMap x = inner ℂ S.xi ((x : H →L[ℂ] H) S.xi) := by
    have h := hfac x 1
    rw [ωN.map_one, mul_one] at h
    exact h.symm.trans (by simp [vectorState])
  let a0 : H →L[ℂ] H := a - inner ℂ S.xi (a S.xi) • (1 : H →L[ℂ] H)
  have ha0_mem : a0 ∈ S.M :=
    sub_mem ha (S.M.toStarSubalgebra.smul_mem S.M.toStarSubalgebra.one_mem _)
  have ha0_val : inner ℂ S.xi (a0 S.xi) = 0 := by
    change inner ℂ S.xi (a S.xi - inner ℂ S.xi (a S.xi) • S.xi) = 0
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, S.norm_xi]
    norm_num
  have horth (b : S.M.commutant.toStarSubalgebra) :
      inner ℂ ((star a0) S.xi) ((b : H →L[ℂ] H) S.xi) = 0 := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
    change (vectorState S.xi S.norm_xi).toLinearMap (a0 * (b : H →L[ℂ] H)) = 0
    rw [hfac ⟨a0, ha0_mem⟩ b, hωM ⟨a0, ha0_mem⟩, ha0_val, zero_mul]
  have hzero_vec : (star a0) S.xi = 0 := by
    have hcl : IsClosed {x : H | inner ℂ ((star a0) S.xi) x = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hzero_all : ∀ x : H, inner ℂ ((star a0) S.xi) x = 0 := by
      intro x
      refine S.commutantData.cyclic.induction ?_ hcl x
      rintro _ ⟨b, hb, rfl⟩
      exact horth ⟨b, hb⟩
    exact inner_self_eq_zero.mp (hzero_all ((star a0) S.xi))
  have hstar0 : star a0 = 0 := S.separating (star a0) (star_mem ha0_mem) hzero_vec
  have ha0 : a0 = 0 := by
    have h := congrArg star hstar0
    simpa only [star_star, star_zero] using h
  exact sub_eq_zero.mp ha0

theorem standardModularData_not_productState_of_nonabelian {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (S : StandardModularData H)
    (hnonab : ∃ a b : H →L[ℂ] H, a ∈ S.M ∧ b ∈ S.M ∧ a * b ≠ b * a) :
    ¬ IsProductState S.M.toStarSubalgebra S.M.commutant.toStarSubalgebra
      (vectorState S.xi S.norm_xi) := by
  intro hprod
  obtain ⟨a, b, ha, hb, hne⟩ := hnonab
  have ha_sc := standardModularData_eq_scalar_of_productState S hprod ha
  have hb_sc := standardModularData_eq_scalar_of_productState S hprod hb
  apply hne
  rw [ha_sc, hb_sc, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm]

theorem wedgeVN_nonabelian (m : ℝ) (hm : 0 < m) :
    ∃ a b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      a ∈ wedgeVN m hm ∧ b ∈ wedgeVN m hm ∧ a * b ≠ b * a := by
  obtain ⟨f, g, hsf, hsg, -, -, -, him, -⟩ :=
    PhysProof.FreeScalarTimelikeNoncommutation.exists_disjoint_timelike_noncommuting m hm
  obtain ⟨Rf, hRf⟩ := hsf.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  obtain ⟨Rg, hRg⟩ := hsg.isCompact.isBounded.subset_closedBall (0 : PauliJordan.Position)
  let R : ℝ := max (max Rf Rg) 0 + 1
  have hRpos : 0 < R := by dsimp [R]; positivity
  let shift : MinkowskiSpace := ![0, 3 * R, 0, 0]
  let gsh : PoincareCover := (shift, 1)
  let f' : SchwartzSpace4 := poincareActTestFn gsh f
  let g' : SchwartzSpace4 := poincareActTestFn gsh g
  have hsupp_in (h : SchwartzSpace4)
      (hRh : tsupport (h : PauliJordan.Position → ℝ) ⊆ Metric.closedBall 0 R) :
      Function.support (poincareActTestFn gsh h : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge := by
    intro x hx
    have hball := hRh (subset_tsupport _ hx)
    rw [Metric.mem_closedBall, dist_zero_right] at hball
    have hcoord (j : Fin 4) : |((poincarePositionEquiv gsh).symm x) j| ≤ R := by
      have h1 := (PiLp.norm_apply_le (p := (2 : ENNReal))
        ((poincarePositionEquiv gsh).symm x) j).trans hball
      simpa only [Real.norm_eq_abs] using h1
    have hval : WithLp.ofLp ((poincarePositionEquiv gsh).symm x) = WithLp.ofLp x - shift := by
      change ((sl2c_to_lorentz (1 : SL2C))⁻¹).val.mulVec (WithLp.ofLp x - shift) = _
      rw [map_one, inv_one, RestrictedLorentzGroup.one_val, Matrix.one_mulVec]
    have h0 : |WithLp.ofLp x 0| ≤ R := by
      have := hcoord 0
      change |WithLp.ofLp ((poincarePositionEquiv gsh).symm x) 0| ≤ R at this
      rw [hval] at this; simpa [shift] using this
    have h1 : |WithLp.ofLp x 1 - 3 * R| ≤ R := by
      have := hcoord 1
      change |WithLp.ofLp ((poincarePositionEquiv gsh).symm x) 1| ≤ R at this
      rw [hval] at this; simpa [shift] using this
    change |WithLp.ofLp x 0| < WithLp.ofLp x 1
    linarith [(abs_le.mp h1).1]
  have hRf' : tsupport (f : PauliJordan.Position → ℝ) ⊆ Metric.closedBall 0 R :=
    hRf.trans (Metric.closedBall_subset_closedBall (by
      dsimp [R]; linarith [le_max_left Rf Rg, le_max_left (max Rf Rg) 0]))
  have hRg' : tsupport (g : PauliJordan.Position → ℝ) ⊆ Metric.closedBall 0 R :=
    hRg.trans (Metric.closedBall_subset_closedBall (by
      dsimp [R]; linarith [le_max_right Rf Rg, le_max_left (max Rf Rg) 0]))
  let u := massShellRestriction m hm f'
  let v := massShellRestriction m hm g'
  have huv_im : 0 < (inner ℂ u v).im := by
    have hu : u = poincareOneParticle m hm gsh (massShellRestriction m hm f) :=
      (poincareOneParticle_restriction m hm gsh f).symm
    have hv : v = poincareOneParticle m hm gsh (massShellRestriction m hm g) :=
      (poincareOneParticle_restriction m hm gsh g).symm
    rw [hu, hv, (poincareOneParticle m hm gsh).inner_map_map]
    exact him
  let t : ℝ := Real.sqrt (Real.pi / (4 * (inner ℂ u v).im))
  have ht2 : t ^ 2 = Real.pi / (4 * (inner ℂ u v).im) := Real.sq_sqrt (by positivity)
  let a : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := ((segalUnitaryGroup u).U t).toClm
  let b : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := ((segalUnitaryGroup v).U t).toClm
  refine ⟨a, b,
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
      (WithLp.ofLp ⁻¹' rightRindlerWedge) f' (hsupp_in f hRf') t),
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
      (WithLp.ofLp ⁻¹' rightRindlerWedge) g' (hsupp_in g hRg') t),
    fun hcomm => ?_⟩
  have heq : inner ℂ (vacuum (OneParticleSpace m hm))
      ((((segalUnitaryGroup u).U t).toClm * ((segalUnitaryGroup v).U t).toClm)
        (vacuum (OneParticleSpace m hm))) =
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((((segalUnitaryGroup v).U t).toClm * ((segalUnitaryGroup u).U t).toClm)
          (vacuum (OneParticleSpace m hm))) :=
    congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
      inner ℂ (vacuum (OneParticleSpace m hm)) (T (vacuum (OneParticleSpace m hm)))) hcomm
  have hvev (x y : OneParticleSpace m hm) :
      inner ℂ (vacuum (OneParticleSpace m hm))
        ((((segalUnitaryGroup x).U t).toClm * ((segalUnitaryGroup y).U t).toClm)
          (vacuum (OneParticleSpace m hm))) =
      Complex.exp ((-(t ^ 2 / 2 * ‖y‖ ^ 2) : ℝ) + (-(t ^ 2 / 2 * ‖x‖ ^ 2) : ℝ) -
        ((t ^ 2 : ℝ) : ℂ) * inner ℂ x y) := by
    change inner ℂ (vacuum _) (((segalUnitaryGroup x).U t).toClm
      (((segalUnitaryGroup y).U t).toClm (vacuum _))) = _
    rw [← expVec_zero, segalUnitaryGroup_expVec, map_smul, segalUnitaryGroup_expVec,
      inner_smul_right, inner_smul_right, inner_expVec]
    simp only [inner_zero_right, mul_zero, add_zero, zero_add, inner_zero_left, Complex.exp_zero,
      mul_one, ← Complex.exp_add, inner_smul_right]
    congr 1; push_cast; linear_combination (t : ℂ) ^ 2 * inner ℂ x y * Complex.I_sq
  rw [hvev u v, hvev v u] at heq
  have hratio : Complex.exp (((t ^ 2 : ℝ) : ℂ) * (inner ℂ v u - inner ℂ u v)) = 1 := by
    have hdiv := congrArg (· * Complex.exp (-((-(t ^ 2 / 2 * ‖u‖ ^ 2) : ℝ) +
      (-(t ^ 2 / 2 * ‖v‖ ^ 2) : ℝ) - ((t ^ 2 : ℝ) : ℂ) * inner ℂ v u))) heq
    rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hdiv
    refine Eq.trans ?_ hdiv
    congr 1; push_cast; ring
  have hdiff : inner ℂ v u - inner ℂ u v = -((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I := by
    rw [← inner_conj_symm]
    have h1 := Complex.sub_conj (inner ℂ u v)
    push_cast at h1 ⊢; linear_combination -h1
  rw [hdiff] at hratio
  have harg : ((t ^ 2 : ℝ) : ℂ) * (-((2 * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) =
      -((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    rw [ht2]
    have himne : ((inner ℂ u v).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr huv_im.ne'
    push_cast; field_simp [himne]; ring
  rw [harg, neg_mul, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
    Complex.exp_pi_div_two_mul_I] at hratio
  have h1 := congrArg Complex.im hratio
  simp at h1

theorem wedge_vacuum_not_productState (m : ℝ) (hm : 0 < m) :
    ¬ IsProductState (wedgeVN m hm).toStarSubalgebra
      (wedgeVN m hm).commutant.toStarSubalgebra
      (vectorState (vacuum (OneParticleSpace m hm)) (vacuum_norm _)) :=
  standardModularData_not_productState_of_nonabelian (wedgeStandardModularData m hm)
    (wedgeVN_nonabelian m hm)

end VacuumNonFactorizability

section SquareWaveFourier

def squareWave (q : ℝ) : ℝ := (-1 : ℝ) ^ (Int.floor q)

def squareWaveApprox (N : ℕ) (q : ℝ) : ℝ :=
  (4 / Real.pi) *
    ∑ k ∈ Finset.range N, Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) / (2 * (k : ℝ) + 1)

theorem squareWave_sq (q : ℝ) : squareWave q ^ 2 = 1 := by
  unfold squareWave
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]
  norm_num

theorem squareWave_abs (q : ℝ) : |squareWave q| = 1 := by
  have h := squareWave_sq q
  nlinarith [abs_nonneg (squareWave q), sq_abs (squareWave q)]

theorem squareWave_shift_one (q : ℝ) : squareWave (q - 1) = -squareWave q := by
  unfold squareWave
  have hfl : Int.floor (q - 1) = Int.floor q - 1 := by
    rw [sub_eq_add_neg, show (-1 : ℝ) = ((-1 : ℤ) : ℝ) by norm_num, Int.floor_add_intCast]
    ring
  rw [hfl, zpow_sub_one₀ (by norm_num : (-1 : ℝ) ≠ 0)]
  norm_num

theorem squareWave_periodic (q : ℝ) : squareWave (q + 2) = squareWave q := by
  have h1 := squareWave_shift_one (q + 2)
  have h2 := squareWave_shift_one (q + 1)
  rw [show q + 2 - 1 = q + 1 by ring] at h1
  rw [show q + 1 - 1 = q by ring] at h2
  linarith

private theorem measurable_int_floor : Measurable (Int.floor : ℝ → ℤ) := by
  intro s _
  have heq : (Int.floor : ℝ → ℤ) ⁻¹' s = ⋃ k ∈ s, Ico (k : ℝ) ((k : ℝ) + 1) := by
    ext q
    simp only [mem_preimage, mem_iUnion, mem_Ico]
    exact ⟨fun h => ⟨Int.floor q, h, Int.floor_le q, Int.lt_floor_add_one q⟩,
      fun ⟨k, hk, h1, h2⟩ => by rwa [Int.floor_eq_iff.mpr ⟨h1, h2⟩]⟩
  rw [heq]
  exact MeasurableSet.biUnion (Set.to_countable s) fun _ _ => measurableSet_Ico

theorem measurable_squareWave : Measurable squareWave :=
  (measurable_from_top.comp measurable_int_floor :
    Measurable fun q : ℝ => (-1 : ℝ) ^ (Int.floor q))

theorem squareWaveApprox_periodic (N : ℕ) (q : ℝ) :
    squareWaveApprox N (q + 2) = squareWaveApprox N q := by
  unfold squareWaveApprox
  refine congrArg ((4 / Real.pi) * ·) (Finset.sum_congr rfl fun k _ => ?_)
  refine congrArg (· / (2 * (k : ℝ) + 1)) ?_
  have harg : (2 * (k : ℝ) + 1) * Real.pi * (q + 2) =
      (2 * (k : ℝ) + 1) * Real.pi * q + ((2 * k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_two_pi]

private theorem integral_cos_even_pi (n : ℤ) (hn : n ≠ 0) :
    ∫ q in (0 : ℝ)..2, Real.cos ((n : ℝ) * Real.pi * q) = 0 := by
  have hc : (n : ℝ) * Real.pi ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mpr hn) Real.pi_pos.ne'
  have hd (q : ℝ) : HasDerivAt (fun x => Real.sin ((n : ℝ) * Real.pi * x) / ((n : ℝ) * Real.pi))
      (Real.cos ((n : ℝ) * Real.pi * q)) q := by
    have h1 : HasDerivAt (fun x => (n : ℝ) * Real.pi * x) ((n : ℝ) * Real.pi) q := by
      simpa only [mul_one] using (hasDerivAt_id' q).const_mul ((n : ℝ) * Real.pi)
    exact ((Real.hasDerivAt_sin _).comp q h1).div_const _ |>.congr_deriv (by field_simp [hc])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have h2 : (n : ℝ) * Real.pi * 2 = (n : ℝ) * (2 * Real.pi) := by ring
  rw [mul_zero, Real.sin_zero, zero_div, sub_zero, h2]
  have hs : Real.sin ((n : ℝ) * (2 * Real.pi)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 n
  rw [hs, zero_div]

private theorem integral_sin_odd_mul_sin_odd (k j : ℕ) :
    ∫ q in (0 : ℝ)..2,
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) *
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi * q) =
      if k = j then 1 else 0 := by
  have htrig (q : ℝ) :
      Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) *
        Real.sin ((2 * (j : ℝ) + 1) * Real.pi * q) =
      (1 / 2 : ℝ) * (Real.cos ((((2 * (k : ℤ) - 2 * (j : ℤ)) : ℤ) : ℝ) * Real.pi * q) -
        Real.cos ((((2 * (k : ℤ) + 2 * (j : ℤ) + 2 : ℤ)) : ℝ) * Real.pi * q)) := by
    have hc1 := Real.cos_sub ((2 * (k : ℝ) + 1) * Real.pi * q)
      ((2 * (j : ℝ) + 1) * Real.pi * q)
    have hc2 := Real.cos_add ((2 * (k : ℝ) + 1) * Real.pi * q)
      ((2 * (j : ℝ) + 1) * Real.pi * q)
    have ha : (2 * (k : ℝ) + 1) * Real.pi * q - (2 * (j : ℝ) + 1) * Real.pi * q =
        (((2 * (k : ℤ) - 2 * (j : ℤ) : ℤ) : ℝ)) * Real.pi * q := by push_cast; ring
    have hb : (2 * (k : ℝ) + 1) * Real.pi * q + (2 * (j : ℝ) + 1) * Real.pi * q =
        (((2 * (k : ℤ) + 2 * (j : ℤ) + 2 : ℤ) : ℝ)) * Real.pi * q := by push_cast; ring
    rw [ha] at hc1; rw [hb] at hc2
    linarith
  simp_rw [htrig]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_even_pi (2 * (k : ℤ) + 2 * (j : ℤ) + 2) (by omega), sub_zero]
  by_cases hkj : k = j
  · subst hkj
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    norm_num
  · simp only [hkj, ↓reduceIte]
    rw [integral_cos_even_pi (2 * (k : ℤ) - 2 * (j : ℤ)) (by omega), mul_zero]

private theorem squareWave_ae_one_Ioc :
    ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), squareWave q = 1 := by
  have hsub : (∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), q ∈ Ioo (0 : ℝ) 1) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hsub] with q hq
  unfold squareWave
  rw [Int.floor_eq_zero_iff.mpr ⟨hq.1.le, hq.2⟩, zpow_zero]

private theorem squareWave_ae_neg_one_Ioc :
    ∀ᵐ q ∂(volume.restrict (Ioc (1 : ℝ) 2)), squareWave q = -1 := by
  have hsub : (∀ᵐ q ∂(volume.restrict (Ioc (1 : ℝ) 2)), q ∈ Ioo (1 : ℝ) 2) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hsub] with q hq
  unfold squareWave
  have hfl : Int.floor q = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith [hq.1], by norm_num; linarith [hq.2]⟩
  rw [hfl, zpow_one]

private theorem integral_squareWave_mul_sin_odd (k : ℕ) :
    ∫ q in (0 : ℝ)..2, squareWave q * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) =
      4 / ((2 * (k : ℝ) + 1) * Real.pi) := by
  let ω : ℝ := (2 * (k : ℝ) + 1) * Real.pi
  have hω : ω ≠ 0 := by dsimp [ω]; positivity
  have hcont : Continuous (fun q : ℝ => Real.sin (ω * q)) := by fun_prop
  have hcos_odd : Real.cos ω = -1 := by
    dsimp only [ω]
    have harg : (2 * (k : ℝ) + 1) * Real.pi = Real.pi + (k : ℝ) * (2 * Real.pi) := by ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  have hcos_two : Real.cos (ω * 2) = 1 := by
    dsimp only [ω]
    have harg : (2 * (k : ℝ) + 1) * Real.pi * 2 = 0 + ((2 * k + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [harg, Real.cos_add_nat_mul_two_pi, Real.cos_zero]
  have hd (q : ℝ) : HasDerivAt (fun x => -(Real.cos (ω * x) / ω)) (Real.sin (ω * q)) q := by
    have h1 : HasDerivAt (fun x => ω * x) ω q := by
      simpa only [mul_one] using (hasDerivAt_id' q).const_mul ω
    exact (((Real.hasDerivAt_cos (ω * q)).comp q h1).div_const ω).neg.congr_deriv (by
      field_simp [hω])
  have hint01 : ∫ q in (0 : ℝ)..1, Real.sin (ω * q) = 2 / ω := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)
      (hcont.intervalIntegrable 0 1)]
    rw [mul_one, mul_zero, hcos_odd, Real.cos_zero]
    ring
  have hint12 : ∫ q in (1 : ℝ)..2, Real.sin (ω * q) = -(2 / ω) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun q _ => hd q)
      (hcont.intervalIntegrable 1 2)]
    rw [mul_one, hcos_two, hcos_odd]
    ring
  have hI1_int : IntervalIntegrable (fun q => squareWave q * Real.sin (ω * q)) volume 0 1 := by
    refine (hcont.intervalIntegrable 0 1).congr_ae ?_
    rw [Measure.restrict_congr_set (by rw [Set.uIoc_of_le zero_le_one])]
    filter_upwards [squareWave_ae_one_Ioc] with q hq
    rw [hq, one_mul]
  have hI2_int : IntervalIntegrable (fun q => squareWave q * Real.sin (ω * q)) volume 1 2 := by
    refine (hcont.neg.intervalIntegrable 1 2).congr_ae ?_
    rw [Measure.restrict_congr_set (by rw [Set.uIoc_of_le (by norm_num : (1 : ℝ) ≤ 2)])]
    filter_upwards [squareWave_ae_neg_one_Ioc] with q hq
    rw [hq, neg_one_mul]; rfl
  have hI1 : ∫ q in (0 : ℝ)..1, squareWave q * Real.sin (ω * q) = 2 / ω := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    calc ∫ q in Ioc (0 : ℝ) 1, squareWave q * Real.sin (ω * q)
        = ∫ q in Ioc (0 : ℝ) 1, Real.sin (ω * q) := by
          refine integral_congr_ae ?_
          filter_upwards [squareWave_ae_one_Ioc] with q hq
          rw [hq, one_mul]
      _ = ∫ q in (0 : ℝ)..1, Real.sin (ω * q) := (intervalIntegral.integral_of_le zero_le_one).symm
      _ = 2 / ω := hint01
  have hI2 : ∫ q in (1 : ℝ)..2, squareWave q * Real.sin (ω * q) = 2 / ω := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
    calc ∫ q in Ioc (1 : ℝ) 2, squareWave q * Real.sin (ω * q)
        = ∫ q in Ioc (1 : ℝ) 2, -Real.sin (ω * q) := by
          refine integral_congr_ae ?_
          filter_upwards [squareWave_ae_neg_one_Ioc] with q hq
          rw [hq, neg_one_mul]
      _ = -(∫ q in (1 : ℝ)..2, Real.sin (ω * q)) := by
          rw [integral_neg, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      _ = 2 / ω := by rw [hint12, neg_neg]
  rw [← intervalIntegral.integral_add_adjacent_intervals hI1_int hI2_int, hI1, hI2]
  ring

private theorem continuous_sum_range (N : ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ k, Continuous (f k)) :
    Continuous fun q => ∑ k ∈ Finset.range N, f k q := by
  induction N with
  | zero => simpa using continuous_const
  | succ N ih =>
    have hfun : (fun q => ∑ k ∈ Finset.range (N + 1), f k q) =
        (fun q => ∑ k ∈ Finset.range N, f k q) + f N :=
      funext fun q => Finset.sum_range_succ _ N
    rw [hfun]
    exact ih.add (hf N)

private theorem intervalIntegral_sum_range {a b : ℝ} (N : ℕ) (f : ℕ → ℝ → ℝ)
    (hf : ∀ k ∈ Finset.range N, IntervalIntegrable (f k) volume a b) :
    ∫ q in a..b, ∑ k ∈ Finset.range N, f k q = ∑ k ∈ Finset.range N, ∫ q in a..b, f k q := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h1 : ∀ k ∈ Finset.range N, IntervalIntegrable (f k) volume a b :=
      fun k hk => hf k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
    have h2 : IntervalIntegrable (f N) volume a b :=
      hf N (Finset.mem_range.mpr (Nat.lt_succ_self N))
    have hsum : IntervalIntegrable (fun q => ∑ k ∈ Finset.range N, f k q) volume a b := by
      clear ih h2 hf
      induction N with
      | zero => simp
      | succ M ihM =>
        have hM1 : ∀ k ∈ Finset.range M, IntervalIntegrable (f k) volume a b :=
          fun k hk => h1 k (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
        have hM2 := h1 M (Finset.mem_range.mpr (Nat.lt_succ_self M))
        simpa only [Finset.sum_range_succ] using (ihM hM1).add hM2
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add hsum h2, ih h1]

theorem integral_squareWave_sub_approx_sq (N : ℕ) :
    ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 =
      2 - (16 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, ((2 * (k : ℝ) + 1) ^ 2)⁻¹ := by
  have hcont_h : Continuous (squareWaveApprox N) := by
    unfold squareWaveApprox
    exact continuous_const.mul (continuous_sum_range N _ fun k => by fun_prop)
  have hsw_sq : (fun q => squareWave q ^ 2) = fun _ => (1 : ℝ) := funext squareWave_sq
  have hint_g2 : IntervalIntegrable (fun q => squareWave q ^ 2) volume 0 2 := by
    rw [hsw_sq]; exact intervalIntegrable_const
  have hint_gh :
      IntervalIntegrable (fun q => 2 * squareWave q * squareWaveApprox N q) volume 0 2 := by
    have hmeas : Measurable (fun q => 2 * squareWave q * squareWaveApprox N q) :=
      (measurable_const.mul measurable_squareWave).mul hcont_h.measurable
    obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ q ∈ uIcc (0 : ℝ) 2, |squareWaveApprox N q| ≤ C := by
      obtain ⟨C, hC⟩ :=
        isCompact_uIcc.exists_bound_of_continuousOn (hcont_h.continuousOn (s := uIcc 0 2))
      exact ⟨C, fun q hq => by simpa [Real.norm_eq_abs] using hC q hq⟩
    have hbdd : ∀ᵐ q ∂(volume.restrict (uIoc (0 : ℝ) 2)),
        ‖2 * squareWave q * squareWaveApprox N q‖ ≤ 2 * C := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with q hq
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, squareWave_abs, mul_one]
      exact mul_le_mul_of_nonneg_left (hC q (uIoc_subset_uIcc hq)) (by norm_num)
    exact (intervalIntegrable_const (c := 2 * C)).mono_fun' hmeas.aestronglyMeasurable hbdd
  have hint_h2 : IntervalIntegrable (fun q => squareWaveApprox N q ^ 2) volume 0 2 :=
    (hcont_h.pow 2).intervalIntegrable 0 2
  have hexp (q : ℝ) : (squareWave q - squareWaveApprox N q) ^ 2 =
      squareWave q ^ 2 - 2 * squareWave q * squareWaveApprox N q + squareWaveApprox N q ^ 2 := by
    ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_add (hint_g2.sub hint_gh) hint_h2,
    intervalIntegral.integral_sub hint_g2 hint_gh, hsw_sq,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
  have hI_gh : ∫ q in (0 : ℝ)..2, 2 * squareWave q * squareWaveApprox N q =
      2 * ((16 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, ((2 * (k : ℝ) + 1) ^ 2)⁻¹) := by
    have hfun : (fun q => 2 * squareWave q * squareWaveApprox N q) =
        fun q => (8 / Real.pi) * ∑ k ∈ Finset.range N,
          ((2 * (k : ℝ) + 1)⁻¹ * (squareWave q * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q))) := by
      funext q
      unfold squareWaveApprox
      calc 2 * squareWave q * ((4 / Real.pi) *
            ∑ k ∈ Finset.range N,
              Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) / (2 * (k : ℝ) + 1))
          = (8 / Real.pi) * (squareWave q *
            ∑ k ∈ Finset.range N,
              Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) / (2 * (k : ℝ) + 1)) := by ring
        _ = (8 / Real.pi) * ∑ k ∈ Finset.range N,
              ((2 * (k : ℝ) + 1)⁻¹ *
                (squareWave q * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q))) := by
            congr 1; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
    rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral_sum_range]
    · simp_rw [intervalIntegral.integral_const_mul, integral_squareWave_mul_sin_odd]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hne : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hne, hpi]; ring
    · intro k _
      have hmeas : Measurable (fun q =>
          (2 * (k : ℝ) + 1)⁻¹ * (squareWave q * Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q))) :=
        measurable_const.mul (measurable_squareWave.mul (by fun_prop))
      refine (intervalIntegrable_const (c := (2 * (k : ℝ) + 1)⁻¹)).mono_fun'
        hmeas.aestronglyMeasurable (ae_of_all _ fun q => ?_)
      dsimp only
      rw [Real.norm_eq_abs, abs_mul, abs_mul, squareWave_abs, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ (2 * (k : ℝ) + 1)⁻¹)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hI_h2 : ∫ q in (0 : ℝ)..2, squareWaveApprox N q ^ 2 =
      (16 / Real.pi ^ 2) * ∑ k ∈ Finset.range N, ((2 * (k : ℝ) + 1) ^ 2)⁻¹ := by
    have hfun : (fun q => squareWaveApprox N q ^ 2) =
        fun q => (16 / Real.pi ^ 2) *
          ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N,
            (((2 * (k : ℝ) + 1) * (2 * (j : ℝ) + 1))⁻¹ *
              (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) *
                Real.sin ((2 * (j : ℝ) + 1) * Real.pi * q))) := by
      funext q
      unfold squareWaveApprox
      rw [mul_pow, sq (∑ k ∈ Finset.range N,
        Real.sin ((2 * (k : ℝ) + 1) * Real.pi * q) / (2 * (k : ℝ) + 1)), Finset.sum_mul]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_inv]; ring
    rw [hfun, intervalIntegral.integral_const_mul,
      intervalIntegral_sum_range N _ (fun k _ =>
        Continuous.intervalIntegrable (continuous_sum_range N _ fun j => by fun_prop) 0 2)]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [intervalIntegral_sum_range N _ (fun j _ =>
      Continuous.intervalIntegrable (by fun_prop) 0 2)]
    simp_rw [intervalIntegral.integral_const_mul, integral_sin_odd_mul_sin_odd]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hk, ↓reduceIte, ← sq]
  rw [hI_gh, hI_h2]
  ring

theorem tendsto_integral_squareWave_sub_approx_sq :
    Tendsto (fun N : ℕ => ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2)
      atTop (𝓝 0) := by
  have hzeta : HasSum (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) (Real.pi ^ 2 / 6) := by
    simpa only [one_div] using hasSum_zeta_two
  have hsplit (N : ℕ) :
      ∑ n ∈ Finset.range (2 * N), ((n : ℝ) ^ 2)⁻¹ =
        (∑ k ∈ Finset.range N, (((2 * k : ℕ) : ℝ) ^ 2)⁻¹) +
        (∑ k ∈ Finset.range N, ((2 * (k : ℝ) + 1) ^ 2)⁻¹) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, ih]
      push_cast; ring
  have hall : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (2 * N), ((n : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (Real.pi ^ 2 / 6)) :=
    (hzeta.tendsto_sum_nat).comp (tendsto_atTop_atTop_of_monotone
      (fun _ _ h => Nat.mul_le_mul_left 2 h) (fun b => ⟨b, by omega⟩))
  have heven : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, (((2 * k : ℕ) : ℝ) ^ 2)⁻¹)
      atTop (𝓝 (Real.pi ^ 2 / 24)) := by
    have hfun : (fun N : ℕ => ∑ k ∈ Finset.range N, (((2 * k : ℕ) : ℝ) ^ 2)⁻¹) =
        fun N => (1 / 4 : ℝ) * ∑ k ∈ Finset.range N, ((k : ℝ) ^ 2)⁻¹ := by
      funext N
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      push_cast; ring
    rw [hfun]
    have h := (hzeta.tendsto_sum_nat).const_mul (1 / 4 : ℝ)
    simpa only [show (1 / 4 : ℝ) * (Real.pi ^ 2 / 6) = Real.pi ^ 2 / 24 by ring] using h
  have hodd : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, ((2 * (k : ℝ) + 1) ^ 2)⁻¹)
      atTop (𝓝 (Real.pi ^ 2 / 8)) := by
    have hsub := hall.sub heven
    have hfun : (fun N : ℕ => ∑ k ∈ Finset.range N, ((2 * (k : ℝ) + 1) ^ 2)⁻¹) =
        fun N => (∑ n ∈ Finset.range (2 * N), ((n : ℝ) ^ 2)⁻¹) -
          (∑ k ∈ Finset.range N, (((2 * k : ℕ) : ℝ) ^ 2)⁻¹) := by
      funext N; linarith [hsplit N]
    rw [hfun]
    simpa only [show Real.pi ^ 2 / 6 - Real.pi ^ 2 / 24 = Real.pi ^ 2 / 8 by ring] using hsub
  simp_rw [integral_squareWave_sub_approx_sq]
  have hlim := (tendsto_const_nhds (x := (2 : ℝ))).sub (hodd.const_mul (16 / Real.pi ^ 2))
  have h0 : 2 - (16 / Real.pi ^ 2) * (Real.pi ^ 2 / 8) = 0 := by
    have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_pos.ne'
    field_simp [hpi]; ring
  rwa [h0] at hlim

private theorem gaussianPDFReal_anti_nonneg {v : ℝ≥0} (hv : 0 < (v : ℝ))
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    gaussianPDFReal 0 v y ≤ gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal, sub_zero]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have hsq : x ^ 2 ≤ y ^ 2 := by nlinarith
  have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 2 * (v : ℝ))
  rw [neg_div, neg_div]
  linarith

private theorem gaussianPDFReal_even (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  simp [gaussianPDFReal]

private def gaussianPeriodEnvelope (v : ℝ≥0) (k : ℤ) : ℝ :=
  if 1 ≤ k then gaussianPDFReal 0 v (2 * (k : ℝ))
  else if k ≤ -2 then gaussianPDFReal 0 v (2 * (k : ℝ) + 2)
  else gaussianPDFReal 0 v 0

private theorem ico_two_step_disjoint :
    Pairwise fun k₁ k₂ : ℤ =>
      Disjoint (Ico (2 * (k₁ : ℝ)) (2 * (k₁ : ℝ) + 2))
        (Ico (2 * (k₂ : ℝ)) (2 * (k₂ : ℝ) + 2)) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro q h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hlt
    linarith [h1.2, h2.1]
  · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
    linarith [h2.2, h1.1]

private theorem tsum_gaussianPeriodEnvelope_le {v : ℝ≥0} (hv : 1 ≤ (v : ℝ)) :
    (∑' k : ℤ, ENNReal.ofReal (gaussianPeriodEnvelope v k)) ≤ 2 := by
  have hvpos : 0 < (v : ℝ) := lt_of_lt_of_le zero_lt_one hv
  have hvne : v ≠ 0 := by intro h; subst h; simp at hvpos
  let p : ℝ → ℝ := gaussianPDFReal 0 v
  let M : ℤ → ℝ := gaussianPeriodEnvelope v
  have hp_meas : Measurable p := measurable_gaussianPDFReal 0 v
  have hpos_sum : (∑' n : ℕ, ENNReal.ofReal (M ((n : ℤ) + 1))) ≤ (1 / 2 : ℝ≥0∞) := by
    have hterm (n : ℕ) : ENNReal.ofReal (2 : ℝ) * ENNReal.ofReal (M ((n : ℤ) + 1)) ≤
        ∫⁻ x in Ico (2 * (n : ℝ)) (2 * (n : ℝ) + 2), ENNReal.ofReal (p x) := by
      have hMval : M ((n : ℤ) + 1) = p (2 * (n : ℝ) + 2) := by
        dsimp only [M, gaussianPeriodEnvelope, p]
        simp only [show (1 : ℤ) ≤ (n : ℤ) + 1 by omega, ↓reduceIte]
        push_cast; ring_nf
      rw [hMval]
      calc ENNReal.ofReal 2 * ENNReal.ofReal (p (2 * (n : ℝ) + 2))
          = ∫⁻ _x in Ico (2 * (n : ℝ)) (2 * (n : ℝ) + 2),
              ENNReal.ofReal (p (2 * (n : ℝ) + 2)) := by
            rw [setLIntegral_const, Real.volume_Ico,
              show 2 * (n : ℝ) + 2 - 2 * (n : ℝ) = 2 by ring, mul_comm]
        _ ≤ ∫⁻ x in Ico (2 * (n : ℝ)) (2 * (n : ℝ) + 2), ENNReal.ofReal (p x) := by
            refine setLIntegral_mono_ae hp_meas.ennreal_ofReal.aemeasurable
              (ae_of_all _ fun x hx => ?_)
            exact ENNReal.ofReal_le_ofReal
              (gaussianPDFReal_anti_nonneg hvpos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])
                hx.2.le)
    have h2mul : ENNReal.ofReal 2 * (∑' n : ℕ, ENNReal.ofReal (M ((n : ℤ) + 1))) ≤ 1 := by
      rw [← ENNReal.tsum_mul_left]
      calc ∑' n : ℕ, ENNReal.ofReal 2 * ENNReal.ofReal (M ((n : ℤ) + 1))
          ≤ ∑' n : ℕ, ∫⁻ x in Ico (2 * (n : ℝ)) (2 * (n : ℝ) + 2), ENNReal.ofReal (p x) :=
            tsum_le_tsum hterm
        _ = ∫⁻ x in (⋃ n : ℕ, Ico (2 * (n : ℝ)) (2 * (n : ℝ) + 2)), ENNReal.ofReal (p x) := by
            symm
            refine lintegral_iUnion (fun _ => measurableSet_Ico) (fun i j hij => ?_) _
            exact ico_two_step_disjoint (by exact_mod_cast hij)
        _ ≤ ∫⁻ x, ENNReal.ofReal (p x) := setLIntegral_le_lintegral _ _
        _ = 1 := by
            simpa only [p, gaussianPDF, ENNReal.ofReal_coe_nnreal] using
              ProbabilityTheory.lintegral_gaussianPDF_eq_one (μ := 0) hvne
    have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    rw [h2eq] at h2mul
    calc ∑' n : ℕ, ENNReal.ofReal (M ((n : ℤ) + 1))
        = (2 : ℝ≥0∞)⁻¹ * (2 * ∑' n : ℕ, ENNReal.ofReal (M ((n : ℤ) + 1))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
      _ ≤ (2 : ℝ≥0∞)⁻¹ * 1 := by gcongr
      _ = 1 / 2 := by rw [mul_one, one_div]
  have hneg_sum : (∑' n : ℕ, ENNReal.ofReal (M (-((n : ℤ) + 2)))) ≤ (1 / 2 : ℝ≥0∞) := by
    have heq (n : ℕ) : M (-((n : ℤ) + 2)) = M ((n : ℤ) + 1) := by
      dsimp only [M, gaussianPeriodEnvelope]
      simp only [show ¬((1 : ℤ) ≤ -((n : ℤ) + 2)) by omega,
        show (-((n : ℤ) + 2)) ≤ -2 by omega, show (1 : ℤ) ≤ (n : ℤ) + 1 by omega, ↓reduceIte]
      have harg : 2 * ((-((n : ℤ) + 2) : ℤ) : ℝ) + 2 = -(2 * (((n : ℤ) + 1 : ℤ) : ℝ)) := by
        push_cast; ring
      rw [harg]
      exact gaussianPDFReal_even v _
    simp_rw [heq]
    exact hpos_sum
  have hmid : ENNReal.ofReal (M 0) + ENNReal.ofReal (M (-1)) ≤ 1 := by
    have h0 : M 0 = p 0 := by dsimp only [M, gaussianPeriodEnvelope, p]; simp
    have hm1 : M (-1) = p 0 := by dsimp only [M, gaussianPeriodEnvelope, p]; norm_num
    rw [h0, hm1, ← ENNReal.ofReal_add (gaussianPDFReal_nonneg 0 v 0)
      (gaussianPDFReal_nonneg 0 v 0)]
    have h2p0 : p 0 + p 0 ≤ 1 := by
      dsimp only [p, gaussianPDFReal]
      simp only [sub_zero, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero,
        mul_one]
      have hsqrt_gt : 2 ≤ Real.sqrt (2 * Real.pi * (v : ℝ)) := by
        conv_lhs => rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        apply Real.sqrt_le_sqrt
        nlinarith [Real.pi_gt_three, hv]
      have hinv : (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ ≤ 1 / 2 := by
        rw [one_div]
        exact inv_anti₀ (by norm_num) hsqrt_gt
      linarith
    exact (ENNReal.ofReal_le_ofReal h2p0).trans (by norm_num)
  have hz_split : (∑' k : ℤ, ENNReal.ofReal (M k)) ≤
      ENNReal.ofReal (M 0) + ENNReal.ofReal (M (-1)) +
        (∑' n : ℕ, ENNReal.ofReal (M ((n : ℤ) + 1))) +
        (∑' n : ℕ, ENNReal.ofReal (M (-((n : ℤ) + 2)))) := by
    let g : ℤ → ℝ≥0∞ := fun k => ENNReal.ofReal (M k)
    change ∑' k : ℤ, g k ≤ g 0 + g (-1) + (∑' n : ℕ, g ((n : ℤ) + 1)) +
      ∑' n : ℕ, g (-((n : ℤ) + 2))
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    let N : ℕ := s.sup Int.natAbs + 1
    let s0 : Finset ℤ := {0, -1}
    let s1 : Finset ℤ := (Finset.range N).image (fun n : ℕ => (n : ℤ) + 1)
    let s2 : Finset ℤ := (Finset.range N).image (fun n : ℕ => -((n : ℤ) + 2))
    have hsub : s ⊆ (s0 ∪ s1) ∪ s2 := by
      intro k hk
      have hnat : k.natAbs < N := Nat.lt_succ_of_le (Finset.le_sup (f := Int.natAbs) hk)
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range, s0, s1, s2]
      by_cases h0 : k = 0
      · left; left; left; exact h0
      · by_cases hm1 : k = -1
        · left; left; right; exact hm1
        · by_cases hpos : 1 ≤ k
          · left; right
            refine ⟨(k - 1).toNat, ?_, ?_⟩ <;> omega
          · right
            refine ⟨(-k - 2).toNat, ?_, ?_⟩ <;> omega
    have hd01 : Disjoint s0 s1 := by
      rw [Finset.disjoint_left]
      intro k hk0 hk1
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range, s0, s1] at hk0 hk1
      rcases hk1 with ⟨n, _, rfl⟩
      omega
    have hd012 : Disjoint (s0 ∪ s1) s2 := by
      rw [Finset.disjoint_left]
      intro k hk01 hk2
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_range, s0, s1, s2] at hk01 hk2
      rcases hk2 with ⟨n, _, rfl⟩
      rcases hk01 with (h0 | hm1) | ⟨m, _, hm⟩ <;> omega
    have hs0 : ∑ k ∈ s0, g k = g 0 + g (-1) := by
      dsimp only [s0]
      rw [Finset.sum_pair (by omega : (0 : ℤ) ≠ -1)]
    have hs1 : ∑ k ∈ s1, g k ≤ ∑' n : ℕ, g ((n : ℤ) + 1) := by
      dsimp only [s1]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      exact sum_le_tsum _
    have hs2 : ∑ k ∈ s2, g k ≤ ∑' n : ℕ, g (-((n : ℤ) + 2)) := by
      dsimp only [s2]
      rw [Finset.sum_image (fun a _ b _ h => by omega)]
      exact sum_le_tsum _
    calc ∑ k ∈ s, g k
        ≤ ∑ k ∈ (s0 ∪ s1) ∪ s2, g k := Finset.sum_le_sum_of_subset hsub
      _ = (∑ k ∈ s0, g k) + (∑ k ∈ s1, g k) + ∑ k ∈ s2, g k := by
          rw [Finset.sum_union hd012, Finset.sum_union hd01]
      _ ≤ g 0 + g (-1) + (∑' n : ℕ, g ((n : ℤ) + 1)) + ∑' n : ℕ, g (-((n : ℤ) + 2)) := by
          rw [hs0]; gcongr
  have hsum_2 : (1 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) = 2 := by
    have h12 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
      rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [h12, add_assoc, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, ENNReal.ofReal_one, one_add_one_eq_two]
  calc (∑' k : ℤ, ENNReal.ofReal (M k))
      ≤ ENNReal.ofReal (M 0) + ENNReal.ofReal (M (-1)) +
        (∑' n : ℕ, ENNReal.ofReal (M ((n : ℤ) + 1))) +
        (∑' n : ℕ, ENNReal.ofReal (M (-((n : ℤ) + 2)))) := hz_split
    _ ≤ 1 + (1 / 2 : ℝ≥0∞) + (1 / 2 : ℝ≥0∞) := add_le_add (add_le_add hmid hpos_sum) hneg_sum
    _ = 2 := hsum_2

theorem integral_periodic_gaussianReal_le {v : ℝ≥0} (hv : 1 ≤ (v : ℝ))
    {F : ℝ → ℝ} (hFm : Measurable F) (hF0 : ∀ q, 0 ≤ F q)
    (hFbdd : ∃ C : ℝ, ∀ q, F q ≤ C) (hFper : ∀ q, F (q + 2) = F q) :
    ∫ q, F q ∂(gaussianReal 0 v) ≤ 2 * ∫ q in (0 : ℝ)..2, F q := by
  have hvpos : 0 < (v : ℝ) := lt_of_lt_of_le zero_lt_one hv
  have hvne : v ≠ 0 := by
    intro h; subst h; simp at hvpos
  obtain ⟨C, hC⟩ := hFbdd
  have hFperZ (k : ℤ) (q : ℝ) : F (q + 2 * (k : ℝ)) = F q := by
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      have he : q + 2 * (((n : ℤ) + 1 : ℤ) : ℝ) = (q + 2 * (((n : ℤ) : ℝ))) + 2 := by
        push_cast; ring
      rw [he, hFper, ih]
    | pred n ih =>
      have he : q + 2 * ((-(n : ℤ) - 1 : ℤ) : ℝ) + 2 = q + 2 * ((-(n : ℤ) : ℤ) : ℝ) := by
        push_cast; ring
      rw [← hFper, he, ih]
  have hIco_eq (k : ℤ) :
      ∫⁻ q in Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2), ENNReal.ofReal (F q) =
        ∫⁻ q in Ico (0 : ℝ) 2, ENNReal.ofReal (F q) := by
    have hneg := MeasureTheory.lintegral_add_right_eq_self (μ := volume)
      (fun q => (Ico (0 : ℝ) 2).indicator (fun x => ENNReal.ofReal (F x)) q) (-(2 * (k : ℝ)))
    have hL2 : ∫⁻ q, (Ico (0 : ℝ) 2).indicator (fun x => ENNReal.ofReal (F x))
          (q + -(2 * (k : ℝ))) =
        ∫⁻ q in Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2), ENNReal.ofReal (F q) := by
      rw [← lintegral_indicator measurableSet_Ico]
      refine lintegral_congr fun q => ?_
      by_cases hq : q + -(2 * (k : ℝ)) ∈ Ico (0 : ℝ) 2
      · have hq' : q ∈ Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2) :=
          ⟨by linarith [hq.1], by linarith [hq.2]⟩
        have hper := hFperZ (-k) q
        rw [Int.cast_neg, mul_neg] at hper
        rw [indicator_of_mem hq, indicator_of_mem hq', hper]
      · have hq' : q ∉ Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2) := fun h =>
          hq ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [indicator_of_notMem hq, indicator_of_notMem hq']
    rw [← hL2, hneg, lintegral_indicator measurableSet_Ico]
  let p : ℝ → ℝ := gaussianPDFReal 0 v
  let M : ℤ → ℝ := gaussianPeriodEnvelope v
  have hM0 (k : ℤ) : 0 ≤ M k := by
    dsimp only [M, gaussianPeriodEnvelope]
    split_ifs <;> exact gaussianPDFReal_nonneg 0 v _
  have hM_le (k : ℤ) {q : ℝ} (hq : q ∈ Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2)) :
      p q ≤ M k := by
    dsimp only [M, gaussianPeriodEnvelope, p]
    split_ifs with h1 h2
    · exact gaussianPDFReal_anti_nonneg hvpos (by positivity) hq.1
    · rw [← gaussianPDFReal_even v q, ← gaussianPDFReal_even v (2 * (k : ℝ) + 2)]
      have hle0 : (2 * (k : ℝ) + 2) ≤ 0 := by
        have hk : (k : ℝ) ≤ -2 := by exact_mod_cast h2
        linarith
      exact gaussianPDFReal_anti_nonneg hvpos (by linarith) (by linarith [hq.2])
    · rcases le_total 0 q with hq0 | hq0
      · exact gaussianPDFReal_anti_nonneg hvpos le_rfl hq0
      · rw [← gaussianPDFReal_even v q]
        exact gaussianPDFReal_anti_nonneg hvpos le_rfl (by linarith)
  have hIco_cover : (⋃ k : ℤ, Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2)) = Set.univ := by
    ext q
    simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
    refine ⟨Int.floor (q / 2), ?_, ?_⟩
    · have h := Int.floor_le (q / 2); linarith
    · have h := Int.lt_floor_add_one (q / 2); linarith
  have hp_meas : Measurable p := measurable_gaussianPDFReal 0 v
  have hlint_le :
      ∫⁻ q, ENNReal.ofReal (p q * F q) ≤
        (∑' k : ℤ, ENNReal.ofReal (M k)) * ∫⁻ q in Ico (0 : ℝ) 2, ENNReal.ofReal (F q) := by
    calc ∫⁻ q, ENNReal.ofReal (p q * F q)
        = ∫⁻ q in (⋃ k : ℤ, Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2)),
            ENNReal.ofReal (p q * F q) := by rw [hIco_cover, Measure.restrict_univ]
      _ = ∑' k : ℤ, ∫⁻ q in Ico (2 * (k : ℝ)) (2 * (k : ℝ) + 2),
            ENNReal.ofReal (p q * F q) :=
          lintegral_iUnion (fun _ => measurableSet_Ico) ico_two_step_disjoint _
      _ ≤ ∑' k : ℤ, ENNReal.ofReal (M k) * ∫⁻ q in Ico (0 : ℝ) 2, ENNReal.ofReal (F q) := by
          refine tsum_le_tsum (fun k => ?_)
          rw [← hIco_eq k, ← lintegral_const_mul _ hFm.ennreal_ofReal]
          refine setLIntegral_mono_ae
            (measurable_const.mul hFm.ennreal_ofReal).aemeasurable
            (ae_of_all _ fun q hq => ?_)
          rw [← ENNReal.ofReal_mul (hM0 k)]
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hM_le k hq) (hF0 q))
      _ = (∑' k : ℤ, ENNReal.ofReal (M k)) * ∫⁻ q in Ico (0 : ℝ) 2, ENNReal.ofReal (F q) :=
          ENNReal.tsum_mul_right
  have hsum_M : (∑' k : ℤ, ENNReal.ofReal (M k)) ≤ 2 := tsum_gaussianPeriodEnvelope_le hv
  have hint_g : Integrable (fun q => p q * F q) volume := by
    have h1 : Integrable p volume := integrable_gaussianPDFReal 0 v
    refine (h1.mul_const (max C 0)).mono' (hp_meas.mul hFm).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 v q) (hF0 q))]
    exact mul_le_mul_of_nonneg_left ((hC q).trans (le_max_left C 0))
      (gaussianPDFReal_nonneg 0 v q)
  have hint_02 : IntegrableOn F (Ico (0 : ℝ) 2) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne) (C := max C 0)).mono'
      hFm.aestronglyMeasurable (ae_of_all _ fun q => by
        rw [Real.norm_of_nonneg (hF0 q)]
        exact (hC q).trans (le_max_left C 0))
  have hofL : ENNReal.ofReal (∫ q, F q ∂(gaussianReal 0 v)) =
      ∫⁻ q, ENNReal.ofReal (p q * F q) := by
    rw [integral_gaussianReal_eq_integral_smul hvne]
    simpa only [smul_eq_mul, p] using
      ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_of_all _ fun q => mul_nonneg (gaussianPDFReal_nonneg 0 v q) (hF0 q))
  have hofR : ENNReal.ofReal (2 * ∫ q in (0 : ℝ)..2, F q) =
      2 * ∫⁻ q in Ico (0 : ℝ) 2, ENNReal.ofReal (F q) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
      intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 2),
      ← Measure.restrict_congr_set Ico_ae_eq_Ioc,
      ofReal_integral_eq_lintegral_ofReal hint_02 (ae_of_all _ hF0)]
  have hnn : 0 ≤ 2 * ∫ q in (0 : ℝ)..2, F q :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun q _ => hF0 q)
  rw [← ENNReal.ofReal_le_ofReal_iff hnn, hofL, hofR]
  exact hlint_le.trans (by gcongr)

end SquareWaveFourier

section OneParticleBoostAndWedgeModes

private theorem oneParticleNontrivial (m : ℝ) (hm : 0 < m) :
    Nontrivial (OneParticleSpace m hm) := by
  obtain ⟨f, hf⟩ := massShellRestriction_nonzero m hm
  exact ⟨⟨massShellRestriction m hm f, 0, hf⟩⟩

private theorem scalarFockNontrivial' (m : ℝ) (hm : 0 < m) :
    Nontrivial (ScalarFockSpace m hm) :=
  segalFockNontrivial

attribute [local instance] oneParticleNontrivial scalarFockNontrivial'

private def boostP (s : ℝ) : PoincareCover := (0, xBoost s)

private theorem boostP_mul (s t : ℝ) : boostP s * boostP t = boostP (s + t) := by
  apply Prod.ext
  · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz (xBoost s)) 0 = 0
    simp [lorentzAction]
  · exact (xBoost_add s t).symm

private theorem boostP_zero : boostP 0 = 1 := by
  apply Prod.ext
  · rfl
  · exact xBoost_zero

def oneParticleBoostGroup (m : ℝ) (hm : 0 < m) :
    StronglyContUnitaryGroup (OneParticleSpace m hm) where
  U t :=
    { toClm := (poincareOneParticle m hm (boostP (-2 * Real.pi * t))).toContinuousLinearMap
      inner_preserving := fun x y =>
        (poincareOneParticle m hm (boostP (-2 * Real.pi * t))).inner_map_map x y
      surjective := fun y => by
        refine ⟨poincareOneParticle m hm (boostP (2 * Real.pi * t)) y, ?_⟩
        have hmul : boostP (-2 * Real.pi * t) * boostP (2 * Real.pi * t) = 1 := by
          rw [boostP_mul, show -2 * Real.pi * t + 2 * Real.pi * t = 0 by ring, boostP_zero]
        have hm1 := congrArg (fun T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => T y)
          (poincareOneParticle_mul m hm (boostP (-2 * Real.pi * t))
            (boostP (2 * Real.pi * t))).symm
        rw [hmul, poincareOneParticle_one] at hm1
        exact hm1 }
  map_zero := by
    apply UnitaryOp.ext'
    ext x
    change poincareOneParticle m hm (boostP (-2 * Real.pi * 0)) x = x
    rw [mul_zero, boostP_zero, poincareOneParticle_one]; rfl
  map_add s t := by
    ext x
    have hmul : boostP (-2 * Real.pi * s) * boostP (-2 * Real.pi * t) =
        boostP (-2 * Real.pi * (s + t)) := by
      rw [boostP_mul]; congr 1; ring
    have hm1 := congrArg (fun T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => T x)
      (poincareOneParticle_mul m hm (boostP (-2 * Real.pi * s)) (boostP (-2 * Real.pi * t)))
    rw [hmul] at hm1
    exact hm1
  strong_continuity x := by
    have hcont := continuous_poincareOneParticle m hm x
    exact hcont.comp
      (continuous_const.prodMk (continuous_xBoost.comp (continuous_const.mul continuous_id)))

def oneParticleBoostPVM (m : ℝ) (hm : 0 < m) : BorelPVM (OneParticleSpace m hm) :=
  stoneSpectralPVMB (stonesEquivB.symm (oneParticleBoostGroup m hm))

theorem stoneGroupB_oneParticleBoostPVM (m : ℝ) (hm : 0 < m) :
    BorelPVM.stoneGroupB (oneParticleBoostPVM m hm) = oneParticleBoostGroup m hm :=
  stonesEquivB.apply_symm_apply (oneParticleBoostGroup m hm)

private theorem wedgeOneParticleConj_comm_boost (m : ℝ) (hm : 0 < m)
    (t : ℝ) (u : OneParticleSpace m hm) :
    (wedgeOneParticleConj m hm).toFun
        (((BorelPVM.stoneGroupB (oneParticleBoostPVM m hm)).U t).toClm u) =
      ((BorelPVM.stoneGroupB (oneParticleBoostPVM m hm)).U t).toClm
        ((wedgeOneParticleConj m hm).toFun u) := by
  rw [stoneGroupB_oneParticleBoostPVM]
  let gr : PoincareCover := (0, xRotPi)
  let g : PoincareCover := boostP (-2 * Real.pi * t)
  change MassShellConjugation.conjugate m hm (poincareOneParticle m hm gr
    (poincareOneParticle m hm g u)) =
    poincareOneParticle m hm g
      (MassShellConjugation.conjugate m hm (poincareOneParticle m hm gr u))
  have hcomm : gr * g = g * gr := by
    apply Prod.ext
    · change (0 : MinkowskiSpace) + lorentzAction (sl2c_to_lorentz xRotPi) 0 =
        0 + lorentzAction (sl2c_to_lorentz (xBoost (-2 * Real.pi * t))) 0
      simp [lorentzAction]
    · exact xRotPi_mul_xBoost (-2 * Real.pi * t)
  have h1 : poincareOneParticle m hm gr (poincareOneParticle m hm g u) =
      poincareOneParticle m hm g (poincareOneParticle m hm gr u) := by
    have hL := congrArg (fun T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => T u)
      (poincareOneParticle_mul m hm gr g)
    have hR := congrArg (fun T : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => T u)
      (poincareOneParticle_mul m hm g gr)
    rw [hcomm] at hL
    exact hL.symm.trans hR
  rw [h1, conjugate_poincareOneParticle m hm g]
  have hneg : (-g.1, g.2) = g := by simp [g, boostP]
  rw [hneg]

private theorem scalarPVMMeasureB_eq_of_charFun {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (E : BorelPVM H₁) (F : BorelPVM H₂) (x : H₁) (y : H₂)
    (h : ∀ t : ℝ, inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x) =
      inner ℂ y (((BorelPVM.stoneGroupB F).U t).toClm y)) :
    BorelPVM.scalarPVMMeasureB E x = BorelPVM.scalarPVMMeasureB F y := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real]
  have hcharE :
      ∫ lam : ℝ, Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)
        ∂(BorelPVM.scalarPVMMeasureB E x) =
        inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x) := by
    rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
    refine integral_congr_ae (ae_of_all _ fun lam => ?_)
    simp only [expFun]; congr 1; ring
  have hcharF :
      ∫ lam : ℝ, Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)
        ∂(BorelPVM.scalarPVMMeasureB F y) =
        inner ℂ y (((BorelPVM.stoneGroupB F).U t).toClm y) := by
    rw [BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, BorelPVM.inner_offDiagOpB_self]
    refine integral_congr_ae (ae_of_all _ fun lam => ?_)
    simp only [expFun]; congr 1; ring
  rw [hcharE, hcharF, h t]

private theorem unitary_commute_offDiagOpB {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (E : BorelPVM H) (V : H ≃ₗᵢ[ℂ] H)
    (hcomm : ∀ t : ℝ, Commute (V : H →L[ℂ] H) ((BorelPVM.stoneGroupB E).U t).toClm)
    (g : ℝ → ℂ) {C : ℝ} (hm : Measurable g) (hb : ∀ t, ‖g t‖ ≤ C) :
    Commute (V : H →L[ℂ] H) (BorelPVM.offDiagOpB E g hm hb) := by
  have hmeas (x : H) :
      BorelPVM.scalarPVMMeasureB (UnitaryBorelConjugation.conjBorelPVM V E) x =
        BorelPVM.scalarPVMMeasureB E x := by
    rw [UnitaryBorelConjugation.scalarPVMMeasureB_conjBorelPVM]
    refine scalarPVMMeasureB_eq_of_charFun E E (V.symm x) x fun t => ?_
    have hc := congrArg (fun T : H →L[ℂ] H => T (V.symm x)) (hcomm t).eq
    change V (((BorelPVM.stoneGroupB E).U t).toClm (V.symm x)) =
      ((BorelPVM.stoneGroupB E).U t).toClm (V (V.symm x)) at hc
    rw [V.apply_symm_apply] at hc
    calc inner ℂ (V.symm x) (((BorelPVM.stoneGroupB E).U t).toClm (V.symm x))
        = inner ℂ (V (V.symm x)) (V (((BorelPVM.stoneGroupB E).U t).toClm (V.symm x))) :=
          (V.inner_map_map _ _).symm
      _ = inner ℂ x (((BorelPVM.stoneGroupB E).U t).toClm x) := by
          rw [V.apply_symm_apply, hc]
  have hoff (x y : H) :
      BorelPVM.offDiagIntegralB E g (V.symm x) (V.symm y) =
        BorelPVM.offDiagIntegralB E g x y := by
    rw [← UnitaryBorelConjugation.offDiagIntegralB_conjBorelPVM]
    simp only [BorelPVM.offDiagIntegralB, hmeas]
  change (V : H →L[ℂ] H) * BorelPVM.offDiagOpB E g hm hb =
    BorelPVM.offDiagOpB E g hm hb * (V : H →L[ℂ] H)
  ext y
  apply ext_inner_left ℂ
  intro x
  change inner ℂ x (V (BorelPVM.offDiagOpB E g hm hb y)) =
    inner ℂ x (BorelPVM.offDiagOpB E g hm hb (V y))
  have hx : x = V (V.symm x) := (V.apply_symm_apply x).symm
  conv_lhs => rw [hx]
  rw [V.inner_map_map, BorelPVM.offDiagOpB_inner, BorelPVM.offDiagOpB_inner]
  have h1 := hoff x (V y)
  rwa [V.symm_apply_apply] at h1

private theorem segalField_vacuum_eq_pureFock {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (f : h) :
    segalField f (vacuum h) = pureFock h 1 (fun _ => f) := by
  rw [segalField_vacuum]
  have hc := creation_pureFock h f 0 Fin.elim0
  rw [pureFock_zero] at hc
  refine hc.trans ?_
  congr 1
  ext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

private def fockOneParticleEmbed (h : Type*) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] : h →ₗᵢ[ℂ] BoseFockSpace h where
  toLinearMap := (continuousMultilinearCurryFin1 ℂ h (BoseFockSpace h) (pureFock h 1)).toLinearMap
  norm_map' u := by
    have heq : continuousMultilinearCurryFin1 ℂ h (BoseFockSpace h) (pureFock h 1) u =
        segalField u (vacuum h) := by
      rw [continuousMultilinearCurryFin1_apply, segalField_vacuum_eq_pureFock]
      congr 1
    change ‖continuousMultilinearCurryFin1 ℂ h (BoseFockSpace h) (pureFock h 1) u‖ = ‖u‖
    rw [heq, segalField_vacuum_norm]

private theorem fockOneParticleEmbed_apply {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u : h) :
    fockOneParticleEmbed h u = pureFock h 1 (fun _ => u) := by
  change continuousMultilinearCurryFin1 ℂ h (BoseFockSpace h) (pureFock h 1) u = _
  rw [continuousMultilinearCurryFin1_apply]
  congr 1

private theorem fockOneParticleEmbed_eq_segalField {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u : h) :
    fockOneParticleEmbed h u = segalField u (vacuum h) :=
  (fockOneParticleEmbed_apply u).trans (segalField_vacuum_eq_pureFock u).symm

private def fockOneParticleProj (h : Type*) [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] : OrthogonalProjection (BoseFockSpace h) where
  toClm := (fockOneParticleEmbed h).toContinuousLinearMap.comp
    (fockOneParticleEmbed h).toContinuousLinearMap.adjoint
  idempotent := by
    ext x
    change (fockOneParticleEmbed h).toContinuousLinearMap
      (((fockOneParticleEmbed h).toContinuousLinearMap.adjoint.comp
        (fockOneParticleEmbed h).toContinuousLinearMap)
        ((fockOneParticleEmbed h).toContinuousLinearMap.adjoint x)) = _
    rw [LinearIsometry.adjoint_comp_self]; rfl
  self_adjoint := by
    intro x y
    let V := (fockOneParticleEmbed h).toContinuousLinearMap
    change inner ℂ (V (V.adjoint x)) y = inner ℂ x (V (V.adjoint y))
    calc inner ℂ (V (V.adjoint x)) y
        = inner ℂ (V.adjoint x) (V.adjoint y) :=
          (ContinuousLinearMap.adjoint_inner_right V (V.adjoint x) y).symm
      _ = inner ℂ x (V (V.adjoint y)) :=
          ContinuousLinearMap.adjoint_inner_left V (V.adjoint y) x

private def oneParticleEmbed (m : ℝ) (hm : 0 < m) :
    OneParticleSpace m hm →ₗᵢ[ℂ] ScalarFockSpace m hm :=
  fockOneParticleEmbed (OneParticleSpace m hm)

private def oneParticleProj (m : ℝ) (hm : 0 < m) :
    OrthogonalProjection (ScalarFockSpace m hm) :=
  fockOneParticleProj (OneParticleSpace m hm)

private theorem oneParticleProj_apply_embed (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) :
    (oneParticleProj m hm).toClm (oneParticleEmbed m hm u) = oneParticleEmbed m hm u := by
  change (fockOneParticleEmbed (OneParticleSpace m hm)).toContinuousLinearMap
    (((fockOneParticleEmbed (OneParticleSpace m hm)).toContinuousLinearMap.adjoint.comp
      (fockOneParticleEmbed (OneParticleSpace m hm)).toContinuousLinearMap) u) = _
  rw [LinearIsometry.adjoint_comp_self]; rfl

private theorem oneParticleProj_comm_fockBoost (m : ℝ) (hm : 0 < m) (t : ℝ) :
    Commute (oneParticleProj m hm).toClm ((fockBoostGroup m hm).U t).toClm := by
  let V := (oneParticleEmbed m hm).toContinuousLinearMap
  let U := ((fockBoostGroup m hm).U t).toClm
  let Uinv := ((fockBoostGroup m hm).U (-t)).toClm
  let T := (poincareOneParticle m hm (boostP (-2 * Real.pi * t))).toContinuousLinearMap
  let Tinv := (poincareOneParticle m hm (boostP (2 * Real.pi * t))).toContinuousLinearMap
  have hUV (v : OneParticleSpace m hm) : U (V v) = V (T v) := by
    change secondQuantization (OneParticleSpace m hm)
        (poincareOneParticle m hm (boostP (-2 * Real.pi * t)))
        (fockOneParticleEmbed (OneParticleSpace m hm) v) =
      fockOneParticleEmbed (OneParticleSpace m hm)
        (poincareOneParticle m hm (boostP (-2 * Real.pi * t)) v)
    rw [fockOneParticleEmbed_apply, fockOneParticleEmbed_apply, secondQuantization_pureFock]
  have hUinvV (v : OneParticleSpace m hm) : Uinv (V v) = V (Tinv v) := by
    have hs : -2 * Real.pi * (-t) = 2 * Real.pi * t := by ring
    change secondQuantization (OneParticleSpace m hm)
        (poincareOneParticle m hm (boostP (-2 * Real.pi * (-t))))
        (fockOneParticleEmbed (OneParticleSpace m hm) v) =
      fockOneParticleEmbed (OneParticleSpace m hm)
        (poincareOneParticle m hm (boostP (2 * Real.pi * t)) v)
    rw [hs, fockOneParticleEmbed_apply, fockOneParticleEmbed_apply, secondQuantization_pureFock]
  have hUUinv (x : ScalarFockSpace m hm) : U (Uinv x) = x := by
    have h := congrArg (fun W : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm => W x)
      ((fockBoostGroup m hm).map_add t (-t))
    rw [add_neg_cancel, (fockBoostGroup m hm).map_zero] at h
    exact h.symm
  have hTTinv (v : OneParticleSpace m hm) : T (Tinv v) = v := by
    have hmul : boostP (-2 * Real.pi * t) * boostP (2 * Real.pi * t) = 1 := by
      rw [boostP_mul, show -2 * Real.pi * t + 2 * Real.pi * t = 0 by ring, boostP_zero]
    have h := congrArg (fun L : OneParticleSpace m hm →ₗᵢ[ℂ] OneParticleSpace m hm => L v)
      (poincareOneParticle_mul m hm (boostP (-2 * Real.pi * t)) (boostP (2 * Real.pi * t)))
    rw [hmul, poincareOneParticle_one] at h
    exact h.symm
  have hVadj_U (x : ScalarFockSpace m hm) : V.adjoint (U x) = T (V.adjoint x) := by
    apply ext_inner_left ℂ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_right]
    calc inner ℂ (V v) (U x)
        = inner ℂ (U (Uinv (V v))) (U x) := by rw [hUUinv]
      _ = inner ℂ (Uinv (V v)) x := ((fockBoostGroup m hm).U t).inner_preserving _ _
      _ = inner ℂ (V (Tinv v)) x := by rw [hUinvV]
      _ = inner ℂ (Tinv v) (V.adjoint x) := (ContinuousLinearMap.adjoint_inner_right V _ _).symm
      _ = inner ℂ (T (Tinv v)) (T (V.adjoint x)) :=
          ((poincareOneParticle m hm (boostP (-2 * Real.pi * t))).inner_map_map _ _).symm
      _ = inner ℂ v (T (V.adjoint x)) := by rw [hTTinv]
  change (oneParticleProj m hm).toClm.comp U = U.comp (oneParticleProj m hm).toClm
  ext x
  change V (V.adjoint (U x)) = U (V (V.adjoint x))
  rw [hVadj_U, hUV]

private theorem oneParticleEmbed_intertwines_calculus (m : ℝ) (hm : 0 < m)
    (g : BoundedContinuousFunction ℝ ℂ) (u : OneParticleSpace m hm) :
    oneParticleEmbed m hm ((borelRealSpectralCalculus (oneParticleBoostPVM m hm)).calculus g u) =
      (borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g (oneParticleEmbed m hm u) := by
  have hmeas (v : OneParticleSpace m hm) :
      BorelPVM.scalarPVMMeasureB (fockBoostPVM m hm) (oneParticleEmbed m hm v) =
        BorelPVM.scalarPVMMeasureB (oneParticleBoostPVM m hm) v := by
    refine scalarPVMMeasureB_eq_of_charFun _ _ _ _ fun t => ?_
    rw [stoneGroupB_fockBoostPVM, stoneGroupB_oneParticleBoostPVM]
    change inner ℂ (oneParticleEmbed m hm v)
      (poincare m hm (boostP (-2 * Real.pi * t)) (oneParticleEmbed m hm v)) =
      inner ℂ v (poincareOneParticle m hm (boostP (-2 * Real.pi * t)) v)
    have hact : poincare m hm (boostP (-2 * Real.pi * t)) (oneParticleEmbed m hm v) =
        oneParticleEmbed m hm (poincareOneParticle m hm (boostP (-2 * Real.pi * t)) v) := by
      change secondQuantization (OneParticleSpace m hm) _
          (fockOneParticleEmbed (OneParticleSpace m hm) v) =
        fockOneParticleEmbed (OneParticleSpace m hm) _
      rw [fockOneParticleEmbed_apply, fockOneParticleEmbed_apply, secondQuantization_pureFock]
    rw [hact, (oneParticleEmbed m hm).inner_map_map]
  have hoff (v w : OneParticleSpace m hm) :
      BorelPVM.offDiagIntegralB (fockBoostPVM m hm) g
          (oneParticleEmbed m hm v) (oneParticleEmbed m hm w) =
        BorelPVM.offDiagIntegralB (oneParticleBoostPVM m hm) g v w := by
    simp only [BorelPVM.offDiagIntegralB, ← map_add, ← map_sub, ← map_smul, hmeas]
  have hPcomm : Commute (oneParticleProj m hm).toClm
      ((borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g) := by
    let R := UnitaryBorelConjugation.projectionReflection (oneParticleProj m hm)
    have hRcomm : ∀ t : ℝ, Commute (UnitaryBorelConjugation.unitaryEquiv R :
        ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
        ((BorelPVM.stoneGroupB (fockBoostPVM m hm)).U t).toClm := by
      intro t
      rw [stoneGroupB_fockBoostPVM]
      exact (UnitaryBorelConjugation.commute_projectionReflection_iff _ _).mpr
        (oneParticleProj_comm_fockBoost m hm t)
    have hRc := unitary_commute_offDiagOpB (fockBoostPVM m hm)
      (UnitaryBorelConjugation.unitaryEquiv R) hRcomm g g.continuous.measurable g.norm_coe_le_norm
    exact (UnitaryBorelConjugation.commute_projectionReflection_iff _ _).mp hRc
  apply ext_inner_left ℂ
  intro Ψ
  have hL : inner ℂ Ψ (oneParticleEmbed m hm
      ((borelRealSpectralCalculus (oneParticleBoostPVM m hm)).calculus g u)) =
      inner ℂ ((oneParticleProj m hm).toClm Ψ) (oneParticleEmbed m hm
        ((borelRealSpectralCalculus (oneParticleBoostPVM m hm)).calculus g u)) := by
    conv_lhs => rw [← oneParticleProj_apply_embed m hm]
    exact ((oneParticleProj m hm).self_adjoint Ψ _).symm
  have hR : inner ℂ Ψ
      ((borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g (oneParticleEmbed m hm u)) =
      inner ℂ ((oneParticleProj m hm).toClm Ψ)
        ((borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g (oneParticleEmbed m hm u)) := by
    have hc := congrArg (fun T : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm =>
      T (oneParticleEmbed m hm u)) hPcomm.eq
    change (oneParticleProj m hm).toClm
      ((borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g (oneParticleEmbed m hm u)) =
      (borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g
        ((oneParticleProj m hm).toClm (oneParticleEmbed m hm u)) at hc
    rw [oneParticleProj_apply_embed m hm u] at hc
    conv_lhs => rw [← hc]
    exact ((oneParticleProj m hm).self_adjoint Ψ _).symm
  rw [hL, hR]
  let w : OneParticleSpace m hm :=
    (oneParticleEmbed m hm).toContinuousLinearMap.adjoint Ψ
  change inner ℂ (oneParticleEmbed m hm w)
      (oneParticleEmbed m hm
        ((borelRealSpectralCalculus (oneParticleBoostPVM m hm)).calculus g u)) =
    inner ℂ (oneParticleEmbed m hm w)
      ((borelRealSpectralCalculus (fockBoostPVM m hm)).calculus g (oneParticleEmbed m hm u))
  rw [(oneParticleEmbed m hm).inner_map_map]
  change inner ℂ w (BorelPVM.offDiagOpB (oneParticleBoostPVM m hm) g _ _ u) =
    inner ℂ (oneParticleEmbed m hm w)
      (BorelPVM.offDiagOpB (fockBoostPVM m hm) g _ _ (oneParticleEmbed m hm u))
  rw [BorelPVM.offDiagOpB_inner, BorelPVM.offDiagOpB_inner, hoff w u]

private theorem massShellRestriction_mem_oneParticle_halfGraph (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hf : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge) :
    (massShellRestriction m hm f,
      (wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f)) ∈
      (borelRealSpectralCalculus (oneParticleBoostPVM m hm)).halfGraph := by
  let u := massShellRestriction m hm f
  let Ω : ScalarFockSpace m hm := vacuum (OneParticleSpace m hm)
  let tseq : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have htpos (n : ℕ) : 0 < tseq n := by dsimp [tseq]; positivity
  let Wseq : ℝ → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    fun s => ((segalUnitaryGroup u).U s).toClm
  let aseq : ℕ → (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) := fun n =>
    ((-(Complex.I / (2 * (tseq n : ℂ)))) : ℂ) • (Wseq (tseq n) - Wseq (-tseq n))
  have ha_mem (n : ℕ) : aseq n ∈ wedgeVN m hm := by
    refine (wedgeVN m hm).smul_mem (sub_mem ?_ ?_) _
    · exact le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' rightRindlerWedge) f hf (tseq n))
    · exact le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' rightRindlerWedge) f hf (-tseq n))
  have ha_star (n : ℕ) : star (aseq n) = aseq n := by
    dsimp only [aseq]
    have hWp : star (Wseq (tseq n)) = Wseq (-tseq n) := segalUnitaryGroup_star u (tseq n)
    have hWm : star (Wseq (-tseq n)) = Wseq (tseq n) := by
      change star (((segalUnitaryGroup u).U (-tseq n)).toClm) =
        ((segalUnitaryGroup u).U (tseq n)).toClm
      simpa only [neg_neg] using segalUnitaryGroup_star u (-tseq n)
    rw [star_smul, star_sub, hWp, hWm, Complex.star_def]
    have hc : (starRingEnd ℂ) (-(Complex.I / (2 * (tseq n : ℂ)))) =
        Complex.I / (2 * (tseq n : ℂ)) := by
      simp [Complex.conj_I, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
      ring
    rw [hc, neg_smul, ← smul_neg, neg_sub]
  have ha_hg (n : ℕ) :
      (aseq n Ω, (wedgeFockConj m hm).toFun (aseq n Ω)) ∈
        (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph := by
    have hcore := (wedgeStandardModularData m hm).core_halfGraph (aseq n) (ha_mem n)
    rwa [ha_star n] at hcore
  have ht_zero : Tendsto tseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht_pos_nhds : Tendsto tseq atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
      (Eventually.of_forall fun n => (htpos n).ne')
  have ht_neg_nhds : Tendsto (fun n => -tseq n) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa only [neg_zero] using ht_zero.neg)
      (Eventually.of_forall fun n => neg_ne_zero.mpr (htpos n).ne')
  have hderiv := (hasDerivAt_iff_tendsto_slope.mp
    (segalUnitaryGroup_hasDerivAt_zero u (vacuum_mem_finiteParticle (OneParticleSpace m hm))))
  have hslope_p : Tendsto (fun n : ℕ =>
      ((tseq n)⁻¹ : ℝ) •
        (((segalUnitaryGroup u).U (tseq n)).toClm (vacuum (OneParticleSpace m hm)) -
          vacuum (OneParticleSpace m hm)))
      atTop (𝓝 (Complex.I • segalField u (vacuum (OneParticleSpace m hm)))) := by
    have h1 := hderiv.comp ht_pos_nhds
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, slope_def_module, sub_zero, segalUnitaryGroup_zero]
  have hslope_m : Tendsto (fun n : ℕ =>
      ((-tseq n)⁻¹ : ℝ) •
        (((segalUnitaryGroup u).U (-tseq n)).toClm (vacuum (OneParticleSpace m hm)) -
          vacuum (OneParticleSpace m hm)))
      atTop (𝓝 (Complex.I • segalField u (vacuum (OneParticleSpace m hm)))) := by
    have h1 := hderiv.comp ht_neg_nhds
    refine h1.congr fun n => ?_
    rw [Function.comp_apply, slope_def_module, sub_zero, segalUnitaryGroup_zero]
  have ha_tendsto : Tendsto (fun n : ℕ => aseq n Ω) atTop (𝓝 (oneParticleEmbed m hm u)) := by
    have hcomb := ((hslope_p.add hslope_m).const_smul ((-(Complex.I / 2)) : ℂ))
    have hlim : ((-(Complex.I / 2)) : ℂ) •
        (Complex.I • segalField u (vacuum (OneParticleSpace m hm)) +
          Complex.I • segalField u (vacuum (OneParticleSpace m hm))) =
        fockOneParticleEmbed (OneParticleSpace m hm) u := by
      have hc : (-(Complex.I / 2)) * Complex.I + (-(Complex.I / 2)) * Complex.I = (1 : ℂ) := by
        linear_combination -Complex.I_sq
      rw [smul_add, smul_smul, ← add_smul, hc, one_smul]
      exact (fockOneParticleEmbed_eq_segalField u).symm
    rw [hlim] at hcomb
    refine hcomb.congr fun n => ?_
    have htn : (tseq n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htpos n).ne'
    have h1 : (((tseq n)⁻¹ : ℝ) : ℂ) = (tseq n : ℂ)⁻¹ := Complex.ofReal_inv _
    have h2 : (((-tseq n)⁻¹ : ℝ) : ℂ) = -(tseq n : ℂ)⁻¹ := by
      rw [inv_neg, Complex.ofReal_neg, Complex.ofReal_inv]
    let a := ((segalUnitaryGroup u).U (tseq n)).toClm (vacuum (OneParticleSpace m hm))
    let b := ((segalUnitaryGroup u).U (-tseq n)).toClm (vacuum (OneParticleSpace m hm))
    let v0 := vacuum (OneParticleSpace m hm)
    change ((-(Complex.I / 2)) : ℂ) •
        (((tseq n)⁻¹ : ℝ) • (a - v0) + ((-tseq n)⁻¹ : ℝ) • (b - v0)) =
      ((-(Complex.I / (2 * (tseq n : ℂ)))) : ℂ) • (a - b)
    rw [← Complex.coe_smul, ← Complex.coe_smul, h1, h2]
    have hmid : (tseq n : ℂ)⁻¹ • (a - v0) + (-(tseq n : ℂ)⁻¹) • (b - v0) =
        (tseq n : ℂ)⁻¹ • (a - b) := by
      rw [neg_smul, smul_sub, smul_sub, smul_sub]; abel
    rw [hmid, smul_smul]
    congr 1
    field_simp [htn]
  have hJ_emb : (wedgeFockConj m hm).toFun (oneParticleEmbed m hm u) =
      oneParticleEmbed m hm ((wedgeOneParticleConj m hm).toFun u) := by
    change FockAntiunitary.lift _ (wedgeOneParticleConj m hm)
        (fockOneParticleEmbed (OneParticleSpace m hm) u) =
      fockOneParticleEmbed (OneParticleSpace m hm) ((wedgeOneParticleConj m hm).toFun u)
    rw [fockOneParticleEmbed_apply, fockOneParticleEmbed_apply, FockAntiunitary.lift_pureFock]
  have hpair_tendsto : Tendsto (fun n : ℕ => (aseq n Ω, (wedgeFockConj m hm).toFun (aseq n Ω)))
      atTop (𝓝 (oneParticleEmbed m hm u,
        oneParticleEmbed m hm ((wedgeOneParticleConj m hm).toFun u))) := by
    rw [← hJ_emb]
    exact ha_tendsto.prodMk_nhds (((wedgeFockConj m hm).continuous.tendsto _).comp ha_tendsto)
  have hhg_emb : (oneParticleEmbed m hm u,
      oneParticleEmbed m hm ((wedgeOneParticleConj m hm).toFun u)) ∈
      (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph :=
    (borelRealSpectralCalculus (fockBoostPVM m hm)).halfGraph_isClosed.mem_of_tendsto
      hpair_tendsto (Eventually.of_forall ha_hg)
  change Tendsto (fun n : ℕ =>
      (borelRealSpectralCalculus (oneParticleBoostPVM m hm)).calculus (halfExponentialCutoff n) u)
    atTop (𝓝 ((wedgeOneParticleConj m hm).toFun u))
  have ht_emb : Tendsto (fun n : ℕ =>
      oneParticleEmbed m hm ((borelRealSpectralCalculus (oneParticleBoostPVM m hm)).calculus
        (halfExponentialCutoff n) u))
      atTop (𝓝 (oneParticleEmbed m hm ((wedgeOneParticleConj m hm).toFun u))) := by
    refine hhg_emb.congr fun n => (oneParticleEmbed_intertwines_calculus m hm _ u).symm
  rw [Metric.tendsto_nhds] at ht_emb ⊢
  intro ε hε
  filter_upwards [ht_emb ε hε] with n hn
  rwa [dist_eq_norm, ← map_sub, (oneParticleEmbed m hm).norm_map, ← dist_eq_norm] at hn

private theorem segalWeyl_mem_wedgeVN_of_halfGraph (m : ℝ) (hm : 0 < m)
    {u : OneParticleSpace m hm}
    (hu : (u, (wedgeOneParticleConj m hm).toFun u) ∈
      (borelRealSpectralCalculus (oneParticleBoostPVM m hm)).halfGraph) (t : ℝ) :
    ((segalUnitaryGroup u).U t).toClm ∈ wedgeVN m hm := by
  let W : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := ((segalUnitaryGroup u).U t).toClm
  let Winv : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := ((segalUnitaryGroup u).U (-t)).toClm
  have hcomm_left (g : SchwartzSpace4)
      (hg : Function.support (g : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' leftRindlerWedge) :
      (inner ℂ u (massShellRestriction m hm g)).im = 0 := by
    let f : SchwartzSpace4 :=
      PauliJordan.reflect (poincareActTestFn ((0, xRotPi) : PoincareCover) g)
    have hf_supp : Function.support (f : PauliJordan.Position → ℝ) ⊆
        WithLp.ofLp ⁻¹' rightRindlerWedge := by
      intro x hx
      have hfx : f x = g (WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x))) :=
        reflect_xRotPi_apply g x
      have hne : g (WithLp.toLp 2 (wedgeReflection (WithLp.ofLp x))) ≠ 0 := by
        rw [← hfx]; exact hx
      have hmem : wedgeReflection (WithLp.ofLp x) ∈ leftRindlerWedge := hg hne
      exact (wedgeReflection_mem_left_iff (WithLp.ofLp x)).mp hmem
    have hRg : massShellRestriction m hm g =
        (wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f) := by
      have h1 := wedgeOneParticleConj_restriction m hm g
      have h2 := congrArg (wedgeOneParticleConj m hm).toFun h1
      rw [(wedgeOneParticleConj m hm).involution] at h2
      exact h2
    have hfg := massShellRestriction_mem_oneParticle_halfGraph m hm f hf_supp
    have hsym := (borelRealSpectralCalculus (oneParticleBoostPVM m hm)).halfGraph_symmetric hu hfg
    rw [hRg]
    have hconj : inner ℂ u ((wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f)) =
        starRingEnd ℂ
          (inner ℂ u ((wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f))) := by
      have hanti := (wedgeOneParticleConj m hm).antiunitary
        (massShellRestriction m hm f) ((wedgeOneParticleConj m hm).toFun u)
      rw [(wedgeOneParticleConj m hm).involution] at hanti
      calc inner ℂ u ((wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f))
          = inner ℂ ((wedgeOneParticleConj m hm).toFun u) (massShellRestriction m hm f) :=
            hsym.symm
        _ = inner ℂ ((wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f)) u :=
            hanti.symm
        _ = starRingEnd ℂ
              (inner ℂ u ((wedgeOneParticleConj m hm).toFun (massShellRestriction m hm f))) :=
            (inner_conj_symm _ _).symm
    have him := congrArg Complex.im hconj
    simp only [Complex.conj_im] at him
    linarith
  have hmem_comm : W ∈ (leftWedgeVN m hm).commutant := by
    change W ∈ ((bicommutantVN (regionAlgebra m hm leftRindlerWedge)).commutant : Set _)
    rw [bicommutantVN_commutant]
    let C : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
      { carrier := {A | A * W = W * A}
        mul_mem' := fun {a b} ha hb => by
          change a * b * W = W * (a * b)
          rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => by
          change (a + b) * W = W * (a + b)
          rw [add_mul, mul_add, ha, hb]
        zero_mem' := by simp
        algebraMap_mem' := fun c => by
          change algebraMap ℂ _ c * W = W * algebraMap ℂ _ c
          rw [Algebra.commutes]
        star_mem' := fun {a} ha => by
          change star a * W = W * star a
          have hinv : Winv * W = 1 := by
            ext x
            exact segalUnitaryGroup_neg u t x
          have hinv2 : W * Winv = 1 := by
            ext x
            change ((segalUnitaryGroup u).U t).toClm (((segalUnitaryGroup u).U (-t)).toClm x) = x
            simpa only [neg_neg] using segalUnitaryGroup_neg u (-t) x
          have h1 := congrArg star (by
            calc Winv * a = Winv * (a * (W * Winv)) := by rw [hinv2, mul_one]
              _ = (Winv * W) * a * Winv := by rw [← mul_assoc a, ha]; noncomm_ring
              _ = a * Winv := by rw [hinv, one_mul])
          have hstarWinv : star Winv = W := by
            change star (((segalUnitaryGroup u).U (-t)).toClm) = ((segalUnitaryGroup u).U t).toClm
            simpa only [neg_neg] using segalUnitaryGroup_star u (-t)
          rw [star_mul, star_mul, hstarWinv] at h1
          exact h1 }
    have hCcl : IsClosed (C : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
      isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
    have hsub : regionAlgebra m hm leftRindlerWedge ≤ C := by
      refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hCcl
      rintro _ ⟨v, ⟨g, hg, rfl⟩, s, rfl⟩
      ext Ψ
      exact segalUnitaryGroup_commute (massShellRestriction m hm g) u
        (by rw [← inner_conj_symm, Complex.conj_im, hcomm_left g hg, neg_zero]) s t Ψ
    intro A hA
    exact hsub hA
  have hhd := bisognano_wichmann_wedge_haag_duality m hm
  have hmem_bicomm : W ∈ (wedgeVN m hm).commutant.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro B hB
    have hBL : B ∈ leftWedgeVN m hm := by
      change B ∈ (leftWedgeVN m hm : Set _)
      rw [← hhd]; exact hB
    exact VonNeumannAlgebra.mem_commutant_iff.mp hmem_comm B hBL
  rwa [VonNeumannAlgebra.commutant_commutant] at hmem_bicomm

private def transMass (m : ℝ) (p : PauliJordan.Momentum) : ℝ :=
  Real.sqrt (m ^ 2 + p 1 ^ 2 + p 2 ^ 2)

private theorem transMass_pos {m : ℝ} (hm : 0 < m) (p : PauliJordan.Momentum) :
    0 < transMass m p := by
  unfold transMass; positivity

private def rapidity (m : ℝ) (p : PauliJordan.Momentum) : ℝ :=
  Real.log ((p 0 + MassShellLorentz.energy m p) / transMass m p)

private theorem p0_add_energy_pos {m : ℝ} (hm : 0 < m) (p : PauliJordan.Momentum) :
    0 < p 0 + MassShellLorentz.energy m p := by
  have he := MassShellLorentz.energy_sq hm p
  have hnorm : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hgt : p 0 ^ 2 < MassShellLorentz.energy m p ^ 2 := by
    nlinarith [sq_pos_of_pos hm, sq_nonneg (p 1), sq_nonneg (p 2)]
  nlinarith [MassShellLorentz.energy_pos hm p, abs_lt_of_sq_lt_sq hgt
    (MassShellLorentz.energy_pos hm p).le, (abs_lt.mp (abs_lt_of_sq_lt_sq hgt
      (MassShellLorentz.energy_pos hm p).le)).1]

private theorem rapidity_boost (m : ℝ) (hm : 0 < m) (s : ℝ) (p : PauliJordan.Momentum) :
    rapidity m (lorentzShellMap m (sl2c_to_lorentz (xBoost s)) p) = rapidity m p + s := by
  let Λ := sl2c_to_lorentz (xBoost s)
  have htr : (MassShellLorentz.transposeLorentz Λ).val =
      !![Real.cosh s, Real.sinh s, 0, 0;
         Real.sinh s, Real.cosh s, 0, 0;
         0, 0, 1, 0;
         0, 0, 0, 1] := by
    change Λ.val.transpose = _
    rw [sl2c_to_lorentz_xBoost_transpose, sl2c_to_lorentz_xBoost_val]
  let p' := lorentzShellMap m Λ p
  have hp0 : p' 0 = Real.sinh s * MassShellLorentz.energy m p + Real.cosh s * p 0 := by
    change (MassShellLorentz.transposeLorentz Λ).val.mulVec
      (WithLp.ofLp (MassShellLorentz.shell m p)) 1 = _
    rw [htr]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, MassShellLorentz.shell]
  have hp1 : p' 1 = p 1 := by
    change (MassShellLorentz.transposeLorentz Λ).val.mulVec
      (WithLp.ofLp (MassShellLorentz.shell m p)) 2 = _
    rw [htr]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, MassShellLorentz.shell]
  have hp2 : p' 2 = p 2 := by
    change (MassShellLorentz.transposeLorentz Λ).val.mulVec
      (WithLp.ofLp (MassShellLorentz.shell m p)) 3 = _
    rw [htr]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, MassShellLorentz.shell]
  have he' : MassShellLorentz.energy m p' =
      Real.cosh s * MassShellLorentz.energy m p + Real.sinh s * p 0 := by
    have hsh := congrArg (fun x : MassShellLorentz.FourMomentum => x 0)
      (MassShellLorentz.shell_shellMap m hm (MassShellLorentz.transposeLorentz Λ) p)
    change MassShellLorentz.energy m p' =
      ((MassShellLorentz.transposeLorentz Λ).val.mulVec
        (WithLp.ofLp (MassShellLorentz.shell m p))) 0 at hsh
    rw [hsh, htr]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, MassShellLorentz.shell]
  have hmT : transMass m p' = transMass m p := by
    simp only [transMass, hp1, hp2]
  have hsum : p' 0 + MassShellLorentz.energy m p' =
      Real.exp s * (p 0 + MassShellLorentz.energy m p) := by
    rw [hp0, he', ← Real.cosh_add_sinh s]
    ring
  unfold rapidity
  rw [hmT, hsum, mul_div_assoc, Real.log_mul (Real.exp_pos s).ne'
    (div_pos (p0_add_energy_pos hm p) (transMass_pos hm p)).ne', Real.log_exp, add_comm]

private def sinhSubIntegrand (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (Real.log ((x + Real.sqrt (x ^ 2 + a ^ 2)) / a)) * (1 / (2 * Real.sqrt (x ^ 2 + a ^ 2)))

private theorem integral_sinh_sub (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ x : ℝ, sinhSubIntegrand a f x = (1 / 2 : ℝ) * ∫ y : ℝ, f y := by
  unfold sinhSubIntegrand
  let φ : ℝ → ℝ := fun y => a * Real.sinh y
  have hderiv (y : ℝ) : HasDerivAt φ (a * Real.cosh y) y :=
    (Real.hasDerivAt_sinh y).const_mul a
  have hbij : Function.Bijective φ := by
    refine ⟨fun y₁ y₂ h => ?_, fun x => ?_⟩
    · have hs : Real.sinh y₁ = Real.sinh y₂ := mul_left_cancel₀ ha.ne' h
      exact Real.sinh_injective hs
    · refine ⟨Real.log ((x + Real.sqrt (x ^ 2 + a ^ 2)) / a), ?_⟩
      dsimp only [φ]
      have hpos : 0 < x + Real.sqrt (x ^ 2 + a ^ 2) := by
        have hgt : x ^ 2 < Real.sqrt (x ^ 2 + a ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; nlinarith [sq_pos_of_pos ha]
        have hab := abs_lt_of_sq_lt_sq hgt (Real.sqrt_nonneg _)
        linarith [(abs_lt.mp hab).1]
      have hqpos : 0 < (x + Real.sqrt (x ^ 2 + a ^ 2)) / a := div_pos hpos ha
      rw [Real.sinh_eq, Real.exp_log hqpos, Real.exp_neg, Real.exp_log hqpos]
      have hrat : (Real.sqrt (x ^ 2 + a ^ 2) + x) * (Real.sqrt (x ^ 2 + a ^ 2) - x) = a ^ 2 := by
        have hsq : Real.sqrt (x ^ 2 + a ^ 2) ^ 2 = x ^ 2 + a ^ 2 := Real.sq_sqrt (by positivity)
        nlinarith
      field_simp [ha.ne', hpos.ne']
      nlinarith [hrat]
  have him : φ '' (Set.univ : Set ℝ) = Set.univ := Set.image_univ_of_surjective hbij.2
  rw [← setIntegral_univ, ← him,
    integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
      (fun y _ => (hderiv y).hasFDerivAt.hasFDerivWithinAt) hbij.1.injOn]
  rw [setIntegral_univ, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hsqrt : Real.sqrt ((a * Real.sinh y) ^ 2 + a ^ 2) = a * Real.cosh y := by
    have he : (a * Real.sinh y) ^ 2 + a ^ 2 = (a * Real.cosh y) ^ 2 := by
      nlinarith [Real.cosh_sq_sub_sinh_sq y]
    rw [he, Real.sqrt_sq (mul_nonneg ha.le (Real.cosh_pos y).le)]
  have hlog : Real.log ((a * Real.sinh y + a * Real.cosh y) / a) = y := by
    have he : (a * Real.sinh y + a * Real.cosh y) / a = Real.exp y := by
      have hcs := Real.cosh_add_sinh y
      field_simp [ha.ne']; linarith
    rw [he, Real.log_exp]
  have hdet_eq : (ContinuousLinearMap.toSpanSingleton ℝ (a * Real.cosh y)).det =
      a * Real.cosh y := by
    change LinearMap.det
      (ContinuousLinearMap.toSpanSingleton ℝ (a * Real.cosh y)).toLinearMap = _
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (a * Real.cosh y)).toLinearMap =
        (a * Real.cosh y) • LinearMap.id := by
      ext; simp [smul_eq_mul, mul_comm]
    rw [heq, LinearMap.det_smul, LinearMap.det_id, Module.finrank_self, pow_one, mul_one]
  dsimp only [φ]
  rw [hdet_eq, abs_of_pos (mul_pos ha (Real.cosh_pos y)), smul_eq_mul, hsqrt, hlog]
  have hne : a * Real.cosh y ≠ 0 := (mul_pos ha (Real.cosh_pos y)).ne'
  field_simp [hne]

private def rapidityGaussianFn (m : ℝ) (p : PauliJordan.Momentum) : ℂ :=
  ((Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) : ℝ) : ℂ)

private theorem continuous_rapidity (m : ℝ) (hm : 0 < m) : Continuous (rapidity m) := by
  unfold rapidity transMass
  have hcont_e : Continuous (MassShellLorentz.energy m) :=
    (MassShellLorentz.energy_contDiff hm).continuous
  refine Continuous.log ?_ (fun p => (div_pos (p0_add_energy_pos hm p) (transMass_pos hm p)).ne')
  exact ((PiLp.continuous_apply 2 _ 0).add hcont_e).div
    (Real.continuous_sqrt.comp ((continuous_const.add ((PiLp.continuous_apply 2 _ 1).pow 2)).add
      ((PiLp.continuous_apply 2 _ 2).pow 2)))
    (fun p => (transMass_pos hm p).ne')

private theorem integral_rapidity_gaussian_prod (m : ℝ) (hm : 0 < m) (s : ℝ) :
    ∫ p : PauliJordan.Momentum,
      Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
        Real.exp (-((rapidity m p + s) ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2)
        ∂(massShellMeasure m hm) =
      (Real.pi * Real.sqrt Real.pi / 2) * Real.exp (-(s ^ 2 / 4)) := by
  have hmp_p : MeasurePreserving (WithLp.toLp (p := 2) : (Fin 3 → ℝ) → PauliJordan.Momentum)
      volume volume := PiLp.volume_preserving_toLp (Fin 3)
  have hmp_s : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm) volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm
  have hmp_t : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm) volume volume :=
    (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
  let g3 : PauliJordan.Momentum → ℝ := fun p =>
    Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
      Real.exp (-((rapidity m p + s) ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
      (1 / (2 * onShellEnergy m hm p))
  have hdens_meas : Measurable (fun p : PauliJordan.Momentum =>
      ENNReal.ofReal (1 / (2 * onShellEnergy m hm p))) :=
    (measurable_const.div (measurable_const.mul
      (onShellEnergy_contDiff m hm).continuous.measurable)).ennreal_ofReal
  have htoReal : ∫ p, Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
      Real.exp (-((rapidity m p + s) ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2)
      ∂(massShellMeasure m hm) = ∫ p, g3 p := by
    unfold massShellMeasure
    rw [integral_withDensity_eq_integral_toReal_smul hdens_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (massShellDensity_pos m hm p).le, smul_eq_mul, mul_comm]
  rw [htoReal]
  let φ : ℝ × (ℝ × ℝ) → PauliJordan.Momentum := fun q => WithLp.toLp 2 ![q.1, q.2.1, q.2.2]
  have hmp_fin1 : MeasurePreserving (fun x : ℝ => (fun _ : Fin 1 => x)) volume volume :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  let e1 : (ℝ × ℝ) ≃ᵐ (Fin 2 → ℝ) :=
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.funUnique (Fin 1) ℝ).symm).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).symm
  let e : (ℝ × (ℝ × ℝ)) ≃ᵐ PauliJordan.Momentum :=
    (((MeasurableEquiv.refl ℝ).prodCongr e1).trans
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).symm).trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ))
  have hmp_e : MeasurePreserving e volume volume :=
    hmp_p.comp (hmp_s.comp ((MeasurePreserving.id volume).prod
      (hmp_t.comp ((MeasurePreserving.id volume).prod hmp_fin1))))
  have he_eq (q : ℝ × (ℝ × ℝ)) : e q = φ q := by
    apply WithLp.ofLp_injective 2
    ext i
    fin_cases i <;> rfl
  rw [← hmp_e.integral_comp e.measurableEmbedding g3]
  have hintegrand (q : ℝ × (ℝ × ℝ)) :
      g3 (e q) =
        (Real.exp (-(Real.log ((q.1 + Real.sqrt (q.1 ^ 2 +
            (Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2)) /
            Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2 / 2)) *
          Real.exp (-((Real.log ((q.1 + Real.sqrt (q.1 ^ 2 +
            (Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2)) /
            Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) + s) ^ 2 / 2)) *
          (1 / (2 * Real.sqrt (q.1 ^ 2 + (Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2)))) *
        (Real.exp (-(q.2.1 ^ 2)) * Real.exp (-(q.2.2 ^ 2))) := by
    rw [he_eq]
    dsimp only [g3, φ, rapidity, transMass, MassShellLorentz.energy, onShellEnergy]
    have hnorm : ‖WithLp.toLp 2 ![q.1, q.2.1, q.2.2]‖ ^ 2 = q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
    have hsqa : (Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2 = m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h1 : q.1 ^ 2 + (Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)) ^ 2 =
        ‖WithLp.toLp 2 ![q.1, q.2.1, q.2.2]‖ ^ 2 + m ^ 2 := by rw [hnorm, hsqa]; ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [h1]
    have hexp_split (u : ℝ) :
        Real.exp (-(u ^ 2 / 2) - (q.2.1 ^ 2 + q.2.2 ^ 2) / 2) =
          Real.exp (-(u ^ 2 / 2)) * Real.exp (-(q.2.1 ^ 2 / 2)) * Real.exp (-(q.2.2 ^ 2 / 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hexp_split, hexp_split]
    have hq1 : Real.exp (-(q.2.1 ^ 2 / 2)) * Real.exp (-(q.2.1 ^ 2 / 2)) =
        Real.exp (-(q.2.1 ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    have hq2 : Real.exp (-(q.2.2 ^ 2 / 2)) * Real.exp (-(q.2.2 ^ 2 / 2)) =
        Real.exp (-(q.2.2 ^ 2)) := by rw [← Real.exp_add]; congr 1; ring
    let E0 := Real.sqrt (‖WithLp.toLp 2 ![q.1, q.2.1, q.2.2]‖ ^ 2 + m ^ 2)
    let mT := Real.sqrt (m ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2)
    change (Real.exp (-(Real.log ((q.1 + E0) / mT) ^ 2 / 2)) *
        Real.exp (-(q.2.1 ^ 2 / 2)) * Real.exp (-(q.2.2 ^ 2 / 2))) *
      (Real.exp (-((Real.log ((q.1 + E0) / mT) + s) ^ 2 / 2)) *
        Real.exp (-(q.2.1 ^ 2 / 2)) * Real.exp (-(q.2.2 ^ 2 / 2))) *
      (1 / (2 * E0)) =
      (Real.exp (-(Real.log ((q.1 + E0) / mT) ^ 2 / 2)) *
        Real.exp (-((Real.log ((q.1 + E0) / mT) + s) ^ 2 / 2)) *
        (1 / (2 * E0))) * (Real.exp (-(q.2.1 ^ 2)) * Real.exp (-(q.2.2 ^ 2)))
    calc _ = (Real.exp (-(Real.log ((q.1 + E0) / mT) ^ 2 / 2)) *
          Real.exp (-((Real.log ((q.1 + E0) / mT) + s) ^ 2 / 2)) *
          (1 / (2 * E0))) *
        ((Real.exp (-(q.2.1 ^ 2 / 2)) * Real.exp (-(q.2.1 ^ 2 / 2))) *
          (Real.exp (-(q.2.2 ^ 2 / 2)) * Real.exp (-(q.2.2 ^ 2 / 2)))) := by ring
      _ = _ := by rw [hq1, hq2]
  have h1g : ∫ x : ℝ, Real.exp (-(x ^ 2)) = Real.sqrt Real.pi := by
    simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)
  have hy : ∫ y : ℝ, Real.exp (-(y ^ 2 / 2)) * Real.exp (-((y + s) ^ 2 / 2)) =
      Real.sqrt Real.pi * Real.exp (-(s ^ 2 / 4)) := by
    have hcomp (y : ℝ) : Real.exp (-(y ^ 2 / 2)) * Real.exp (-((y + s) ^ 2 / 2)) =
        Real.exp (-(s ^ 2 / 4)) * Real.exp (-((y + s / 2) ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    simp_rw [hcomp]
    rw [integral_const_mul, integral_add_right_eq_self (fun y => Real.exp (-(y ^ 2))) (s / 2),
      h1g, mul_comm]
  have hint_g3e : Integrable (fun q : ℝ × (ℝ × ℝ) => g3 (e q)) volume := by
    have hcont : Continuous (fun q : ℝ × (ℝ × ℝ) => g3 (e q)) := by
      have hcg : Continuous g3 := by
        have hr := continuous_rapidity m hm
        have he := (onShellEnergy_contDiff m hm).continuous
        have htr : Continuous fun p : PauliJordan.Momentum => (p 1 ^ 2 + p 2 ^ 2) / 2 :=
          (((PiLp.continuous_apply 2 _ 1).pow 2).add
            ((PiLp.continuous_apply 2 _ 2).pow 2)).div_const 2
        exact ((Real.continuous_exp.comp (((hr.pow 2).div_const 2).neg.sub htr)).mul
          (Real.continuous_exp.comp ((((hr.add continuous_const).pow 2).div_const 2).neg.sub
            htr))).mul
          (continuous_const.div (continuous_const.mul he) (fun p =>
            (mul_pos two_pos (onShellEnergy_pos m hm p)).ne'))
      have hce : Continuous e := by
        have : (e : ℝ × (ℝ × ℝ) → PauliJordan.Momentum) = φ := funext he_eq
        rw [this]
        dsimp only [φ]
        apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
        apply continuous_pi
        intro i; fin_cases i <;> fun_prop
      exact hcg.comp hce
    refine ⟨hcont.aestronglyMeasurable, ?_⟩
    have hlt : (∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (g3 (e q))) < ⊤ := by
      have hswap : ∫⁻ q : ℝ × (ℝ × ℝ), ENNReal.ofReal (g3 (e q)) =
          ∫⁻ p23 : ℝ × ℝ, ∫⁻ q1 : ℝ, ENNReal.ofReal (g3 (e (q1, p23))) := by
        rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from rfl,
          lintegral_prod_symm _ hcont.measurable.ennreal_ofReal.aemeasurable]
      rw [hswap]
      have hinner (p23 : ℝ × ℝ) :
          ∫⁻ q1 : ℝ, ENNReal.ofReal (g3 (e (q1, p23))) =
            ENNReal.ofReal ((1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.exp (-(s ^ 2 / 4))) *
              (Real.exp (-(p23.1 ^ 2)) * Real.exp (-(p23.2 ^ 2)))) := by
        have hsub := integral_sinh_sub (Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2))
          (by positivity) (fun y => Real.exp (-(y ^ 2 / 2)) * Real.exp (-((y + s) ^ 2 / 2)))
        unfold sinhSubIntegrand at hsub; rw [hy] at hsub
        have hfin_int : ∫ q1 : ℝ, g3 (e (q1, p23)) =
            ((1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.exp (-(s ^ 2 / 4)))) *
              (Real.exp (-(p23.1 ^ 2)) * Real.exp (-(p23.2 ^ 2))) := by
          have heq1 : (fun q1 : ℝ => g3 (e (q1, p23))) =
              fun q1 => (Real.exp (-(Real.log ((q1 + Real.sqrt (q1 ^ 2 +
                (Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2)) ^ 2)) /
                Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2)) ^ 2 / 2)) *
              Real.exp (-((Real.log ((q1 + Real.sqrt (q1 ^ 2 +
                (Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2)) ^ 2)) /
                Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2)) + s) ^ 2 / 2)) *
              (1 / (2 * Real.sqrt (q1 ^ 2 + (Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2)) ^ 2)))) *
              (Real.exp (-(p23.1 ^ 2)) * Real.exp (-(p23.2 ^ 2))) :=
            funext fun q1 => hintegrand (q1, p23)
          rw [heq1, integral_mul_const, hsub]
        have h1d_int : Integrable (fun q1 : ℝ => g3 (e (q1, p23))) volume := by
          have hpos_val : 0 < ∫ q1 : ℝ, g3 (e (q1, p23)) := by rw [hfin_int]; positivity
          exact integrable_of_integral_eq_one
            (f := fun q1 => (∫ x, g3 (e (x, p23)))⁻¹ * g3 (e (q1, p23)))
            (by rw [integral_const_mul, inv_mul_cancel₀ hpos_val.ne'])
            |>.const_mul (∫ x, g3 (e (x, p23)))
            |>.congr (ae_of_all _ fun q1 => by
              dsimp only
              rw [← mul_assoc, mul_inv_cancel₀ hpos_val.ne', one_mul])
        have hnn1 : ∀ q1 : ℝ, 0 ≤ g3 (e (q1, p23)) := fun q1 =>
          mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            (massShellDensity_pos m hm _).le
        rw [← ofReal_integral_eq_lintegral_ofReal h1d_int (ae_of_all _ hnn1), hfin_int]
      simp_rw [hinner]
      have hg1' : Integrable (fun x : ℝ => Real.exp (-(x ^ 2))) volume := by
        simpa only [neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one
      have hg2 := (hg1'.mul_prod hg1').const_mul
        ((1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.exp (-(s ^ 2 / 4))))
      rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
        ← ofReal_integral_eq_lintegral_ofReal hg2 (ae_of_all _ fun _ => by positivity)]
      exact ENNReal.ofReal_lt_top
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun q =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
        (massShellDensity_pos m hm _).le)).mpr hlt
  rw [show (volume : Measure (ℝ × (ℝ × ℝ))) = volume.prod volume from rfl,
    integral_prod_symm _ hint_g3e]
  have hinner_eq (p23 : ℝ × ℝ) :
      ∫ q1 : ℝ, g3 (e (q1, p23)) =
        ((1 / 2 : ℝ) * (Real.sqrt Real.pi * Real.exp (-(s ^ 2 / 4)))) *
          (Real.exp (-(p23.1 ^ 2)) * Real.exp (-(p23.2 ^ 2))) := by
    simp_rw [hintegrand]; rw [integral_mul_const]
    have hsub := integral_sinh_sub (Real.sqrt (m ^ 2 + p23.1 ^ 2 + p23.2 ^ 2)) (by positivity)
      (fun y => Real.exp (-(y ^ 2 / 2)) * Real.exp (-((y + s) ^ 2 / 2)))
    unfold sinhSubIntegrand at hsub; rw [hsub, hy]
  simp_rw [hinner_eq]
  rw [integral_const_mul, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod_mul (fun x : ℝ => Real.exp (-(x ^ 2))) (fun y : ℝ => Real.exp (-(y ^ 2))),
    h1g, ← mul_assoc, mul_assoc ((1 / 2 : ℝ) * _), Real.mul_self_sqrt Real.pi_pos.le]
  ring

private theorem rapidityGaussianFn_memLp (m : ℝ) (hm : 0 < m) :
    MemLp (rapidityGaussianFn m) 2 (massShellMeasure m hm) := by
  have hcont : Continuous (rapidityGaussianFn m) := by
    unfold rapidityGaussianFn
    exact Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      ((((continuous_rapidity m hm).pow 2).div_const 2).neg.sub
        ((((PiLp.continuous_apply 2 _ 1).pow 2).add
          ((PiLp.continuous_apply 2 _ 2).pow 2)).div_const 2)))
  rw [memLp_two_iff_integrable_sq_norm hcont.aestronglyMeasurable]
  have hsq (p : PauliJordan.Momentum) :
      ‖rapidityGaussianFn m p‖ ^ 2 =
        Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
          Real.exp (-((rapidity m p + 0) ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) := by
    unfold rapidityGaussianFn
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, add_zero, sq]
  simp_rw [hsq]
  have hval := integral_rapidity_gaussian_prod m hm 0
  let c := ∫ x, Real.exp (-(rapidity m x ^ 2 / 2) - (x 1 ^ 2 + x 2 ^ 2) / 2) *
    Real.exp (-((rapidity m x + 0) ^ 2 / 2) - (x 1 ^ 2 + x 2 ^ 2) / 2)
    ∂(massShellMeasure m hm)
  have hc_pos : 0 < c := by dsimp [c]; rw [hval]; positivity
  exact (integrable_of_integral_eq_one
    (f := fun p => c⁻¹ * (Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
      Real.exp (-((rapidity m p + 0) ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2)))
    (by rw [integral_const_mul, inv_mul_cancel₀ hc_pos.ne'])).const_mul c |>.congr
      (ae_of_all _ fun p => by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul])

private def rapidityGaussian (m : ℝ) (hm : 0 < m) : OneParticleSpace m hm :=
  (rapidityGaussianFn_memLp m hm).toLp (rapidityGaussianFn m)

private theorem rapidityGaussian_boost_inner (m : ℝ) (hm : 0 < m) (t : ℝ) :
    inner ℂ (rapidityGaussian m hm)
        (((oneParticleBoostGroup m hm).U t).toClm (rapidityGaussian m hm)) =
      (((Real.pi * Real.sqrt Real.pi / 2) * Real.exp (-(Real.pi ^ 2 * t ^ 2)) : ℝ) : ℂ) := by
  let s : ℝ := -2 * Real.pi * t
  let Λ := sl2c_to_lorentz (xBoost s)
  have hU : ((oneParticleBoostGroup m hm).U t).toClm (rapidityGaussian m hm) =
      lorentzPullback m hm Λ (rapidityGaussian m hm) := by
    change poincareOneParticle m hm (0, xBoost s) (rapidityGaussian m hm) = _
    unfold poincareOneParticle
    rw [oneParticleTranslation_zero]; rfl
  rw [hU]
  let g : Lp ℂ 2 (massShellMeasure m hm) := rapidityGaussian m hm
  change inner ℂ g
    (Lp.compMeasurePreserving (lorentzShellMap m Λ) (lorentzShellMap_measurePreserving m hm Λ) g) =
    _
  rw [MeasureTheory.L2.inner_def]
  have h1 : (g : PauliJordan.Momentum → ℂ) =ᵐ[massShellMeasure m hm] rapidityGaussianFn m :=
    (rapidityGaussianFn_memLp m hm).coeFn_toLp
  have h2 := Lp.coeFn_compMeasurePreserving g (lorentzShellMap_measurePreserving m hm Λ)
  have h3 := (lorentzShellMap_measurePreserving m hm Λ).quasiMeasurePreserving.ae_eq_comp h1
  have hae : (fun p => inner ℂ (g p)
      ((Lp.compMeasurePreserving (lorentzShellMap m Λ)
        (lorentzShellMap_measurePreserving m hm Λ) g) p))
      =ᵐ[massShellMeasure m hm]
      fun p => ((Real.exp (-(rapidity m p ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) *
        Real.exp (-((rapidity m p + s) ^ 2 / 2) - (p 1 ^ 2 + p 2 ^ 2) / 2) : ℝ) : ℂ) := by
    filter_upwards [h1, h2, h3] with p hp1 hp2 hp3
    rw [hp1, hp2, hp3, Function.comp_apply]
    unfold rapidityGaussianFn
    rw [rapidity_boost m hm s p]
    have hp1' : lorentzShellMap m Λ p 1 = p 1 := by
      change (MassShellLorentz.transposeLorentz Λ).val.mulVec
        (WithLp.ofLp (MassShellLorentz.shell m p)) 2 = _
      have htr : (MassShellLorentz.transposeLorentz Λ).val =
          !![Real.cosh s, Real.sinh s, 0, 0;
             Real.sinh s, Real.cosh s, 0, 0;
             0, 0, 1, 0;
             0, 0, 0, 1] := by
        change Λ.val.transpose = _
        rw [sl2c_to_lorentz_xBoost_transpose, sl2c_to_lorentz_xBoost_val]
      rw [htr]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, MassShellLorentz.shell]
    have hp2' : lorentzShellMap m Λ p 2 = p 2 := by
      change (MassShellLorentz.transposeLorentz Λ).val.mulVec
        (WithLp.ofLp (MassShellLorentz.shell m p)) 3 = _
      have htr : (MassShellLorentz.transposeLorentz Λ).val =
          !![Real.cosh s, Real.sinh s, 0, 0;
             Real.sinh s, Real.cosh s, 0, 0;
             0, 0, 1, 0;
             0, 0, 0, 1] := by
        change Λ.val.transpose = _
        rw [sl2c_to_lorentz_xBoost_transpose, sl2c_to_lorentz_xBoost_val]
      rw [htr]; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, MassShellLorentz.shell]
    rw [hp1', hp2', RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul, mul_comm]
  rw [integral_congr_ae hae, integral_complex_ofReal, integral_rapidity_gaussian_prod m hm s]
  congr 1
  have hs : s ^ 2 / 4 = Real.pi ^ 2 * t ^ 2 := by dsimp [s]; ring
  rw [hs]

theorem exists_unit_boost_band (m : ℝ) (hm : 0 < m) {a b : ℝ} (hab : a < b) :
    ∃ ξ : OneParticleSpace m hm,
      ‖ξ‖ = 1 ∧
      ((oneParticleBoostPVM m hm).proj (Icc a b) measurableSet_Icc).toClm ξ = ξ := by
  let ψ := rapidityGaussian m hm
  have hnorm_sq : ‖ψ‖ ^ 2 = Real.pi * Real.sqrt Real.pi / 2 := by
    have h0 := rapidityGaussian_boost_inner m hm 0
    rw [(oneParticleBoostGroup m hm).map_zero] at h0
    change inner ℂ ψ ψ = _ at h0
    rw [inner_self_eq_norm_sq_to_K] at h0
    simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, neg_zero, Real.exp_zero, mul_one] at h0
    exact Complex.ofReal_injective (by push_cast at h0 ⊢; exact h0)
  have hnorm_pos : 0 < ‖ψ‖ := by
    have hp : 0 < ‖ψ‖ ^ 2 := by rw [hnorm_sq]; positivity
    nlinarith [norm_nonneg ψ, hp]
  let ψhat : OneParticleSpace m hm := ((‖ψ‖⁻¹ : ℝ) : ℂ) • ψ
  let v : ℝ≥0 := ⟨2 * Real.pi ^ 2, by positivity⟩
  have hmeas_eq : BorelPVM.scalarPVMMeasureB (oneParticleBoostPVM m hm) ψhat =
      gaussianReal 0 v := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
    have hchar : ∫ lam : ℝ, Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)
        ∂(BorelPVM.scalarPVMMeasureB (oneParticleBoostPVM m hm) ψhat) =
        inner ℂ ψhat (((oneParticleBoostGroup m hm).U t).toClm ψhat) := by
      rw [← stoneGroupB_oneParticleBoostPVM, BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
        BorelPVM.inner_offDiagOpB_self]
      refine integral_congr_ae (ae_of_all _ fun lam => ?_)
      simp only [expFun]; congr 1; ring
    rw [hchar]
    dsimp only [ψhat]
    rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
      rapidityGaussian_boost_inner m hm t]
    have h1 : (((‖ψ‖⁻¹ : ℝ) : ℂ) * (((‖ψ‖⁻¹ : ℝ) : ℂ) *
        (((Real.pi * Real.sqrt Real.pi / 2) * Real.exp (-(Real.pi ^ 2 * t ^ 2)) : ℝ) : ℂ))) =
        ((Real.exp (-(Real.pi ^ 2 * t ^ 2)) : ℝ) : ℂ) := by
      norm_cast
      rw [← mul_assoc, ← mul_assoc, ← hnorm_sq]
      field_simp [hnorm_pos.ne']
    rw [h1, Complex.ofReal_exp]
    have hv : (v : ℝ) = 2 * Real.pi ^ 2 := rfl
    rw [hv]
    congr 1; push_cast; ring
  let P := (oneParticleBoostPVM m hm).proj (Icc a b) measurableSet_Icc
  have hP_norm_sq : ENNReal.ofReal (‖P.toClm ψhat‖ ^ 2) = gaussianReal 0 v (Icc a b) := by
    rw [← hmeas_eq, BorelPVM.scalarPVMMeasureB_apply _ _ _ measurableSet_Icc, sq]
  have hpos_meas : 0 < gaussianReal 0 v (Icc a b) := by
    have hvpos : (0 : ℝ) < (v : ℝ) := by change 0 < 2 * Real.pi ^ 2; positivity
    have hvne : v ≠ 0 := by
      intro h
      have h0 : (v : ℝ) = 0 := congrArg NNReal.toReal h
      linarith
    rw [gaussianReal_apply 0 hvne (Icc a b), ← lintegral_indicator measurableSet_Icc]
    have hopen : Ioo a b ⊆ Icc a b := Ioo_subset_Icc_self
    have hlo : (0 : ℝ≥0∞) < ∫⁻ x in Ioo a b, gaussianPDF 0 v x := by
      have hmin : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ioo a b, c ≤ gaussianPDFReal 0 v x := by
        let R := max |a| |b|
        have hRpos : 0 < gaussianPDFReal 0 v R := by
          rw [gaussianPDFReal_def]; positivity
        refine ⟨gaussianPDFReal 0 v R, hRpos, fun x hx => ?_⟩
        have hax : |x| ≤ R := by
          dsimp only [R]
          rw [abs_le]
          constructor
          · linarith [hx.1, (abs_le.mp (le_max_left |a| |b|)).1]
          · linarith [hx.2, (abs_le.mp (le_max_right |a| |b|)).2]
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0] at hax
          exact gaussianPDFReal_anti_nonneg hvpos hx0 hax
        · rw [← gaussianPDFReal_even v x]
          rw [abs_of_nonpos hx0] at hax
          exact gaussianPDFReal_anti_nonneg hvpos (by linarith) hax
      obtain ⟨c, hc, hcle⟩ := hmin
      have h1 : ENNReal.ofReal c * volume (Ioo a b) ≤
          ∫⁻ x in Ioo a b, gaussianPDF 0 v x := by
        rw [← setLIntegral_const]
        refine setLIntegral_mono_ae (measurable_gaussianPDF 0 v).aemeasurable
          (ae_of_all _ fun x hx => ?_)
        exact ENNReal.ofReal_le_ofReal (hcle x hx)
      have hvol : 0 < volume (Ioo a b) := by
        rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)
      exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hc).ne' hvol.ne') h1
    exact lt_of_lt_of_le hlo (by
      rw [lintegral_indicator measurableSet_Icc]
      exact lintegral_mono_set hopen)
  have hPpos : 0 < ‖P.toClm ψhat‖ := by
    by_contra hle
    have h0 : ‖P.toClm ψhat‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
    rw [h0, zero_pow (by decide : 2 ≠ 0), ENNReal.ofReal_zero] at hP_norm_sq
    exact hpos_meas.ne hP_norm_sq
  refine ⟨((‖P.toClm ψhat‖⁻¹ : ℝ) : ℂ) • P.toClm ψhat, ?_, ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hPpos.le),
      inv_mul_cancel₀ hPpos.ne']
  · rw [map_smul, P.apply_apply]

private theorem dense_span_expVec {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] :
    Dense ((Submodule.span ℂ (Set.range (expVec (h := h))) : Submodule ℂ (BoseFockSpace h)) :
      Set (BoseFockSpace h)) := by
  let C : Submodule ℂ (BoseFockSpace h) :=
    (Submodule.span ℂ (Set.range (expVec (h := h)))).topologicalClosure
  let InvAlg : StarSubalgebra ℂ (BoseFockSpace h →L[ℂ] BoseFockSpace h) :=
    { carrier := {A | (∀ x ∈ C, A x ∈ C) ∧ (∀ x ∈ C, (star A) x ∈ C)}
      mul_mem' := fun {a b} ha hb =>
        ⟨fun x hx => ha.1 _ (hb.1 x hx), fun x hx => by
          rw [star_mul]; exact hb.2 _ (ha.2 x hx)⟩
      one_mem' := ⟨fun _ hx => hx, fun _ hx => by rw [star_one]; exact hx⟩
      add_mem' := fun {a b} ha hb =>
        ⟨fun x hx => C.add_mem (ha.1 x hx) (hb.1 x hx),
         fun x hx => by rw [star_add]; exact C.add_mem (ha.2 x hx) (hb.2 x hx)⟩
      zero_mem' := ⟨fun _ _ => C.zero_mem, fun _ _ => by rw [star_zero]; exact C.zero_mem⟩
      algebraMap_mem' := fun c =>
        ⟨fun x hx => C.smul_mem c hx, fun x hx => by
          rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one]
          exact C.smul_mem (star c) hx⟩
      star_mem' := fun {a} ha => ⟨ha.2, by simpa only [star_star] using ha.1⟩ }
  have hInv_cl : IsClosed (InvAlg : Set (BoseFockSpace h →L[ℂ] BoseFockSpace h)) := by
    have h1 : IsClosed {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, A x ∈ C} := by
      have heq : {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, A x ∈ C} =
          ⋂ x : C, {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | A x.val ∈ (C : Set _)} := by
        ext A; simp
      rw [heq]
      refine isClosed_iInter fun x => isClosed_closure.preimage
        (ContinuousLinearMap.apply ℂ (BoseFockSpace h) x.val).continuous
    have h2 : IsClosed {A : BoseFockSpace h →L[ℂ] BoseFockSpace h | ∀ x ∈ C, (star A) x ∈ C} :=
      h1.preimage continuous_star
    exact h1.inter h2
  have hgen_inv (f : h) (t : ℝ) (x : BoseFockSpace h) (hx : x ∈ C) :
      ((segalUnitaryGroup f).U t).toClm x ∈ C := by
    have hcl : IsClosed {z : BoseFockSpace h | ((segalUnitaryGroup f).U t).toClm z ∈ (C : Set _)} :=
      isClosed_closure.preimage ((segalUnitaryGroup f).U t).toClm.continuous
    refine closure_minimal ?_ hcl hx
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      change ((segalUnitaryGroup f).U t).toClm (expVec w) ∈ C
      rw [segalUnitaryGroup_expVec]
      exact C.smul_mem _ (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, rfl⟩))
    | zero =>
      change ((segalUnitaryGroup f).U t).toClm 0 ∈ C
      rw [map_zero]; exact C.zero_mem
    | add a b _ _ iha ihb =>
      change ((segalUnitaryGroup f).U t).toClm (a + b) ∈ C
      rw [map_add]; exact C.add_mem iha ihb
    | smul c a _ ih =>
      change ((segalUnitaryGroup f).U t).toClm (c • a) ∈ C
      rw [map_smul]; exact C.smul_mem c ih
  have hsub : segalLocalAlgebra (Set.univ : Set h) ≤ InvAlg := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hInv_cl
    rintro _ ⟨f, _, t, rfl⟩
    refine ⟨hgen_inv f t, fun x hx => ?_⟩
    rw [segalUnitaryGroup_star]
    exact hgen_inv f (-t) x hx
  have hd := segalLocalAlgebra_denseRange_vacuum (Set.univ : Set h) (by simp)
  have horb : VacuumAlgebraCyclicity.closedOrbit (segalLocalAlgebra (Set.univ : Set h)) (vacuum h) ≤
      C := by
    refine Submodule.topologicalClosure_minimal _ ?_ isClosed_closure
    rintro _ ⟨A, rfl⟩
    exact (hsub A.property).1 (vacuum h)
      (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨0, expVec_zero⟩))
  rw [Submodule.dense_iff_topologicalClosure_eq_top]
  rw [eq_top_iff]
  intro x _
  exact horb (hd x)

private theorem clm_ext_expVec {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] {A B : BoseFockSpace h →L[ℂ] BoseFockSpace h}
    (hab : ∀ w : h, A (expVec w) = B (expVec w)) : A = B := by
  apply ContinuousLinearMap.ext
  intro x
  refine dense_span_expVec.induction ?_ (isClosed_eq A.continuous B.continuous) x
  intro z hz
  induction hz using Submodule.span_induction with
  | mem y hy => obtain ⟨w, rfl⟩ := hy; exact hab w
  | zero => simp
  | add a b _ _ iha ihb => rw [map_add, map_add, iha, ihb]
  | smul c a _ ih => rw [map_smul, map_smul, ih]

private theorem segalUnitaryGroup_neg_vec {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u : h) (t : ℝ) :
    ((segalUnitaryGroup (-u)).U t).toClm = ((segalUnitaryGroup u).U (-t)).toClm := by
  apply clm_ext_expVec
  intro w
  rw [segalUnitaryGroup_expVec, segalUnitaryGroup_expVec]
  simp only [norm_neg, inner_neg_left, smul_neg, neg_smul, Complex.ofReal_neg, mul_neg, neg_mul,
    neg_sq]

private theorem wedge_boost_band_orth_J (m : ℝ) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) {x y : OneParticleSpace m hm}
    (hx : ((oneParticleBoostPVM m hm).proj (Icc (-(2 * ε)) (-ε)) measurableSet_Icc).toClm x = x)
    (hy : ((oneParticleBoostPVM m hm).proj (Icc (-(2 * ε)) (-ε)) measurableSet_Icc).toClm y = y) :
    inner ℂ x ((wedgeOneParticleConj m hm).toFun y) = 0 := by
  let E₁ := oneParticleBoostPVM m hm
  let J₁ := wedgeOneParticleConj m hm
  let S := Icc (-(2 * ε)) (-ε)
  have hflip := borel_antiunitary_flip E₁ J₁ (wedgeOneParticleConj_comm_boost m hm)
  let Sneg := Icc ε (2 * ε)
  have hJy : (E₁.proj Sneg measurableSet_Icc).toClm (J₁.toFun y) = J₁.toFun y := by
    have hp := congrArg (fun F : BorelPVM (OneParticleSpace m hm) =>
      (F.proj Sneg measurableSet_Icc).toClm (J₁.toFun y)) hflip
    change J₁.toFun ((E₁.proj (Neg.neg ⁻¹' Sneg) (measurable_neg measurableSet_Icc)).toClm
        (J₁.toFun (J₁.toFun y))) =
      (E₁.proj Sneg measurableSet_Icc).toClm (J₁.toFun y) at hp
    rw [J₁.involution] at hp
    have hpre2 : Neg.neg ⁻¹' Sneg = S := by
      ext u; simp only [Set.mem_preimage, mem_Icc, S, Sneg]
      constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
    have hcongr := BorelPVM.proj_congr E₁ hpre2 (measurable_neg measurableSet_Icc) measurableSet_Icc
    rw [hcongr, hy] at hp
    exact hp.symm
  have hdisj : S ∩ Sneg = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_Icc, mem_empty_iff_false, iff_false, S, Sneg]
    rintro ⟨⟨_, h1b⟩, ⟨h2a, _⟩⟩
    linarith
  rw [← hx, ← hJy, (E₁.proj S measurableSet_Icc).self_adjoint]
  have hmul := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm =>
    T (J₁.toFun y)) (E₁.proj_inter S Sneg measurableSet_Icc measurableSet_Icc)
  change (E₁.proj (S ∩ Sneg) _).toClm (J₁.toFun y) =
    (E₁.proj S measurableSet_Icc).toClm
      ((E₁.proj Sneg measurableSet_Icc).toClm (J₁.toFun y)) at hmul
  have hce := (BorelPVM.proj_congr E₁ hdisj (measurableSet_Icc.inter measurableSet_Icc)
    MeasurableSet.empty).trans E₁.proj_empty
  rw [← hmul, hce]
  change inner ℂ x 0 = 0
  exact inner_zero_right x

private theorem exists_squeezed_boost_band_pair (m : ℝ) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    let E₁ := oneParticleBoostPVM m hm
    let D₁ := borelRealSpectralCalculus E₁
    let J₁ := wedgeOneParticleConj m hm
    let S := Icc (-(2 * ε)) (-ε)
    ∃ ξ η : OneParticleSpace m hm,
      ‖ξ‖ = 1 ∧
      (E₁.proj S measurableSet_Icc).toClm ξ = ξ ∧
      (E₁.proj S measurableSet_Icc).toClm η = η ∧
      (ξ, η) ∈ D₁.halfGraph ∧
      (J₁.toFun η, J₁.toFun ξ) ∈ D₁.halfGraph ∧
      (∃ r : ℝ, inner ℂ ξ η = (r : ℂ)) ∧
      ‖η‖ ^ 2 ≤ Real.exp (-ε) ∧
      ‖ξ - η‖ ^ 2 ≤ (1 - Real.exp (-ε)) ^ 2 := by
  intro E₁ D₁ J₁ S
  have hSab : -(2 * ε) < -ε := by linarith
  obtain ⟨ξ, hξ_norm, hξ_band⟩ := exists_unit_boost_band m hm hSab
  have hS_sub : S ⊆ Icc (-(1 : ℝ)) 1 := by
    intro u hu; exact ⟨by linarith [hu.1, hε1], by linarith [hu.2, hε0]⟩
  have hξ_Icc1 : (E₁.proj (Icc (-(1 : ℝ)) 1) measurableSet_Icc).toClm ξ = ξ := by
    have hmul := E₁.proj_inter (Icc (-(1 : ℝ)) 1) S measurableSet_Icc measurableSet_Icc
    have hint : Icc (-(1 : ℝ)) 1 ∩ S = S := Set.inter_eq_right.mpr hS_sub
    have h1 := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T ξ) hmul
    change (E₁.proj (Icc (-(1 : ℝ)) 1 ∩ S) _).toClm ξ =
      (E₁.proj (Icc (-(1 : ℝ)) 1) measurableSet_Icc).toClm
        ((E₁.proj S measurableSet_Icc).toClm ξ) at h1
    rw [hξ_band] at h1
    rw [← h1]
    have hcongr := BorelPVM.proj_congr E₁ hint (measurableSet_Icc.inter measurableSet_Icc)
      measurableSet_Icc
    exact (congrArg (fun P : OrthogonalProjection (OneParticleSpace m hm) => P.toClm ξ)
      hcongr).trans hξ_band
  let η : OneParticleSpace m hm := D₁.calculus (halfExponentialCutoff 1) ξ
  have hη_band : (E₁.proj S measurableSet_Icc).toClm η = η := by
    have hcomm := BorelPVM.offDiagOpB_commutes_proj E₁ (halfExponentialCutoff 1)
      (halfExponentialCutoff 1).continuous.measurable (halfExponentialCutoff 1).norm_coe_le_norm
      (S := S) measurableSet_Icc
    have h1 := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T ξ) hcomm
    change (E₁.proj S measurableSet_Icc).toClm η =
      D₁.calculus (halfExponentialCutoff 1) ((E₁.proj S measurableSet_Icc).toClm ξ) at h1
    rw [hξ_band] at h1
    exact h1
  have hξη_hg : (ξ, η) ∈ D₁.halfGraph := by
    have h1 := proj_Icc_mem_halfGraph E₁ 1 ξ
    simp only [Nat.cast_one] at h1
    have h2 : (E₁.proj (Icc (-(1 : ℝ)) 1) measurableSet_Icc).toClm η = η := by
      have hcomm := BorelPVM.offDiagOpB_commutes_proj E₁ (halfExponentialCutoff 1)
        (halfExponentialCutoff 1).continuous.measurable (halfExponentialCutoff 1).norm_coe_le_norm
        (S := Icc (-(1 : ℝ)) 1) measurableSet_Icc
      have hc := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T ξ) hcomm
      change (E₁.proj (Icc (-(1 : ℝ)) 1) measurableSet_Icc).toClm η =
        D₁.calculus (halfExponentialCutoff 1)
          ((E₁.proj (Icc (-(1 : ℝ)) 1) measurableSet_Icc).toClm ξ) at hc
      rw [hξ_Icc1] at hc
      exact hc
    rwa [hξ_Icc1, h2] at h1
  have hJη_hg : (J₁.toFun η, J₁.toFun ξ) ∈ D₁.halfGraph := by
    have h1 : (ξ, J₁.toFun (J₁.toFun η)) ∈ D₁.halfGraph := by rwa [J₁.involution]
    exact borel_halfGraph_symmetric E₁ J₁ (wedgeOneParticleConj_comm_boost m hm) h1
  have hmeas_S : ∀ᵐ u ∂(BorelPVM.scalarPVMMeasureB E₁ ξ), u ∈ S := by
    rw [ae_iff]
    change BorelPVM.scalarPVMMeasureB E₁ ξ Sᶜ = 0
    rw [BorelPVM.scalarPVMMeasureB_apply _ _ _ measurableSet_Icc.compl]
    have h0 : (E₁.proj Sᶜ measurableSet_Icc.compl).toClm ξ = 0 := by
      have hdisj : Sᶜ ∩ S = ∅ := Set.compl_inter_self S
      have hmul := congrArg (fun T : OneParticleSpace m hm →L[ℂ] OneParticleSpace m hm => T ξ)
        (E₁.proj_inter Sᶜ S measurableSet_Icc.compl measurableSet_Icc)
      change (E₁.proj (Sᶜ ∩ S) _).toClm ξ =
        (E₁.proj Sᶜ measurableSet_Icc.compl).toClm ((E₁.proj S measurableSet_Icc).toClm ξ) at hmul
      rw [hξ_band] at hmul
      have hce := (BorelPVM.proj_congr E₁ hdisj
        (measurableSet_Icc.compl.inter measurableSet_Icc) MeasurableSet.empty).trans E₁.proj_empty
      rw [← hmul, hce]; rfl
    rw [h0, norm_zero, mul_zero, ENNReal.ofReal_zero]
  have hmu_univ : (BorelPVM.scalarPVMMeasureB E₁ ξ).real Set.univ = 1 := by
    rw [Measure.real, BorelPVM.scalarPVMMeasureB_univ, hξ_norm, mul_one, ENNReal.ofReal_one,
      ENNReal.toReal_one]
  have hr2_eq : ‖η‖ ^ 2 = ∫ u, Real.exp u ∂(BorelPVM.scalarPVMMeasureB E₁ ξ) := by
    change ‖BorelPVM.offDiagOpB E₁ (halfExponentialCutoff 1) _ _ ξ‖ ^ 2 = _
    rw [BorelPVM.norm_offDiagOpB_apply_sq]
    refine integral_congr_ae ?_
    filter_upwards [hmeas_S] with u hu
    change ‖(Real.exp (min (1 : ℝ) u / 2) : ℂ)‖ ^ 2 = Real.exp u
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      min_eq_right (le_trans hu.2 (by linarith)), ← Real.exp_natCast_mul]
    congr 1; ring
  have hη_inner_eq : inner ℂ ξ η =
      ((∫ u, Real.exp (u / 2) ∂(BorelPVM.scalarPVMMeasureB E₁ ξ) : ℝ) : ℂ) := by
    change inner ℂ ξ (BorelPVM.offDiagOpB E₁ (halfExponentialCutoff 1) _ _ ξ) = _
    rw [BorelPVM.inner_offDiagOpB_self, ← integral_complex_ofReal]
    refine integral_congr_ae ?_
    filter_upwards [hmeas_S] with u hu
    change (Real.exp (min (1 : ℝ) u / 2) : ℂ) = (Real.exp (u / 2) : ℂ)
    rw [min_eq_right (le_trans hu.2 (by linarith))]
  have hdiff_sq_eq : ‖ξ - η‖ ^ 2 =
      ∫ u, (1 - Real.exp (u / 2)) ^ 2 ∂(BorelPVM.scalarPVMMeasureB E₁ ξ) := by
    have h1 : ξ - η = BorelPVM.offDiagOpB E₁ (fun u => 1 - halfExponentialCutoff 1 u)
        (measurable_const.sub (halfExponentialCutoff 1).continuous.measurable)
        (C := 1 + ‖halfExponentialCutoff 1‖)
        (fun u => (norm_sub_le _ _).trans (by
          rw [norm_one]
          linarith [(halfExponentialCutoff 1).norm_coe_le_norm u])) ξ := by
      rw [BorelPVM.offDiagOpB_sub E₁ (fun _ => (1 : ℂ)) (halfExponentialCutoff 1)
        (Cf := 1) measurable_const (fun _ => by simp)
        (halfExponentialCutoff 1).continuous.measurable (halfExponentialCutoff 1).norm_coe_le_norm,
        BorelPVM.offDiagOpB_one]
      rfl
    rw [h1, BorelPVM.norm_offDiagOpB_apply_sq]
    refine integral_congr_ae ?_
    filter_upwards [hmeas_S] with u hu
    change ‖(1 : ℂ) - (Real.exp (min (1 : ℝ) u / 2) : ℂ)‖ ^ 2 = (1 - Real.exp (u / 2)) ^ 2
    rw [min_eq_right (le_trans hu.2 (by linarith)), ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint_exp : Integrable (fun u : ℝ => Real.exp u) (BorelPVM.scalarPVMMeasureB E₁ ξ) := by
    refine (integrable_const (1 : ℝ)).mono' Real.continuous_exp.aestronglyMeasurable ?_
    filter_upwards [hmeas_S] with u hu
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [hu.2, hε0])
  have hint_diff : Integrable (fun u : ℝ => (1 - Real.exp (u / 2)) ^ 2)
      (BorelPVM.scalarPVMMeasureB E₁ ξ) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop : Continuous fun u : ℝ =>
      (1 - Real.exp (u / 2)) ^ 2).aestronglyMeasurable ?_
    filter_upwards [hmeas_S] with u hu
    have hle1 : Real.exp (u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.2, hε0])
    have h0 : 0 ≤ 1 - Real.exp (u / 2) := by linarith
    have hle : 1 - Real.exp (u / 2) ≤ 1 := by linarith [Real.exp_pos (u / 2)]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith
  have hr2_le : ‖η‖ ^ 2 ≤ Real.exp (-ε) := by
    rw [hr2_eq]
    calc ∫ u, Real.exp u ∂(BorelPVM.scalarPVMMeasureB E₁ ξ)
        ≤ ∫ _u, Real.exp (-ε) ∂(BorelPVM.scalarPVMMeasureB E₁ ξ) :=
          integral_mono_ae hint_exp (integrable_const _)
            (hmeas_S.mono fun u hu => Real.exp_le_exp.mpr hu.2)
      _ = Real.exp (-ε) := by rw [integral_const, smul_eq_mul, hmu_univ, one_mul]
  have hdiff_le : ‖ξ - η‖ ^ 2 ≤ (1 - Real.exp (-ε)) ^ 2 := by
    rw [hdiff_sq_eq]
    calc ∫ u, (1 - Real.exp (u / 2)) ^ 2 ∂(BorelPVM.scalarPVMMeasureB E₁ ξ)
        ≤ ∫ _u, (1 - Real.exp (-ε)) ^ 2 ∂(BorelPVM.scalarPVMMeasureB E₁ ξ) := by
          refine integral_mono_ae hint_diff (integrable_const _) (hmeas_S.mono fun u hu => ?_)
          have h1 : Real.exp (-ε) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by linarith [hu.1])
          have h2 : Real.exp (u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.2])
          nlinarith
      _ = (1 - Real.exp (-ε)) ^ 2 := by rw [integral_const, smul_eq_mul, hmu_univ, one_mul]
  exact ⟨ξ, η, hξ_norm, hξ_band, hη_band, hξη_hg, hJη_hg, ⟨_, hη_inner_eq⟩, hr2_le, hdiff_le⟩

private theorem segalWeyl_conj_mem_commutant (m : ℝ) (hm : 0 < m)
    {w : OneParticleSpace m hm}
    (hw : ∀ t : ℝ, ((segalUnitaryGroup w).U t).toClm ∈ wedgeVN m hm) (t : ℝ) :
    ((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun w)).U t).toClm ∈
      (wedgeVN m hm).commutant := by
  have heq : ((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun w)).U t).toClm =
      antiunitaryConj (wedgeFockConj m hm) (((segalUnitaryGroup w).U (-t)).toClm) := by
    ext x
    change ((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun w)).U t).toClm x =
      (wedgeFockConj m hm).toFun
        (((segalUnitaryGroup w).U (-t)).toClm ((wedgeFockConj m hm).toFun x))
    rw [show (wedgeFockConj m hm).toFun = FockAntiunitary.lift _ (wedgeOneParticleConj m hm)
        from rfl,
      lift_segalUnitaryGroup, neg_neg]
    exact congrArg (((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun w)).U t).toClm)
      ((wedgeFockConj m hm).involution x).symm
  rw [heq]
  have hhd := bisognano_wichmann_wedge_haag_duality m hm
  change antiunitaryConj (wedgeFockConj m hm) (((segalUnitaryGroup w).U (-t)).toClm) ∈
    ((wedgeVN m hm).commutant : Set _)
  rw [hhd, ← wedgeFockConj_wedgeVN m hm]
  exact ⟨((segalUnitaryGroup w).U (-t)).toClm, hw (-t), rfl⟩

private theorem exists_two_mode_squeezed_wedge_pair (m : ℝ) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) :
    ∃ (uR vR uL vL : OneParticleSpace m hm),
      uL = (wedgeOneParticleConj m hm).toFun uR ∧
      vL = -((wedgeOneParticleConj m hm).toFun vR) ∧
      (∀ t : ℝ, ((segalUnitaryGroup uR).U t).toClm ∈ wedgeVN m hm) ∧
      (∀ t : ℝ, ((segalUnitaryGroup vR).U t).toClm ∈ wedgeVN m hm) ∧
      (∀ t : ℝ, ((segalUnitaryGroup uL).U t).toClm ∈ (wedgeVN m hm).commutant) ∧
      (∀ t : ℝ, ((segalUnitaryGroup vL).U t).toClm ∈ (wedgeVN m hm).commutant) ∧
      (inner ℂ uR vR).im = 1 ∧
      (inner ℂ uR uL).im = 0 ∧
      (inner ℂ vR vL).im = 0 ∧
      1 ≤ ‖uR‖ ^ 2 ∧
      ‖uR - uL‖ ^ 2 ≤ 2 * ε ∧
      ‖vR + vL‖ ^ 2 ≤ 2 * ε := by
  let D₁ := borelRealSpectralCalculus (oneParticleBoostPVM m hm)
  let J₁ := wedgeOneParticleConj m hm
  obtain ⟨ξ, η, hξ_norm, hξ_band, hη_band, hξη_hg, hJη_hg, ⟨rη, hη_inner_eq⟩,
    hr2_le, hdiff_le⟩ := exists_squeezed_boost_band_pair m hm hε0 hε1
  have h1_sub_r2_ge : 1 - Real.exp (-ε) ≤ 1 - ‖η‖ ^ 2 := by linarith
  have h1_sub_r2_pos : 0 < 1 - ‖η‖ ^ 2 := by
    have hlt : Real.exp (-ε) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith
  have h1_sub_exp_le : 1 - Real.exp (-ε) ≤ ε := by
    have h := Real.add_one_le_exp (-ε)
    linarith
  have h10 : inner ℂ ξ (J₁.toFun ξ) = 0 := wedge_boost_band_orth_J m hm hε0 hξ_band hξ_band
  have h12 : inner ℂ ξ (J₁.toFun η) = 0 := wedge_boost_band_orth_J m hm hε0 hξ_band hη_band
  have h22 : inner ℂ η (J₁.toFun η) = 0 := wedge_boost_band_orth_J m hm hε0 hη_band hη_band
  have h22' : inner ℂ (J₁.toFun η) η = 0 := by rw [← inner_conj_symm, h22, map_zero]
  have h21 : inner ℂ (J₁.toFun η) ξ = 0 := by rw [← inner_conj_symm, h12, map_zero]
  let s : ℝ := (Real.sqrt (1 - ‖η‖ ^ 2))⁻¹
  have hs_sq : s ^ 2 = (1 - ‖η‖ ^ 2)⁻¹ := by
    dsimp only [s]; rw [inv_pow, Real.sq_sqrt h1_sub_r2_pos.le]
  let uR : OneParticleSpace m hm := (s : ℂ) • (ξ + J₁.toFun η)
  let vR : OneParticleSpace m hm := (s : ℂ) • (Complex.I • ξ - Complex.I • J₁.toFun η)
  let uL : OneParticleSpace m hm := J₁.toFun uR
  let vL : OneParticleSpace m hm := -(J₁.toFun vR)
  have huR_hg : (uR, J₁.toFun uR) ∈ D₁.halfGraph := by
    have hsum : (ξ + J₁.toFun η, η + J₁.toFun ξ) ∈ D₁.halfGraph :=
      (hξη_hg.add hJη_hg).congr fun n => (map_add _ _ _).symm
    have hsm := RealSpectralCalculus.halfGraph_smul D₁ hsum (s : ℂ)
    have hJ : J₁.toFun uR = (s : ℂ) • (η + J₁.toFun ξ) := by
      dsimp only [uR]
      rw [J₁.map_smulc, Complex.conj_ofReal, J₁.map_add, J₁.involution, add_comm]
    rwa [hJ]
  have hvR_hg : (vR, J₁.toFun vR) ∈ D₁.halfGraph := by
    have h1 := RealSpectralCalculus.halfGraph_smul D₁ hξη_hg Complex.I
    have h2 := RealSpectralCalculus.halfGraph_smul D₁ hJη_hg Complex.I
    have hsub : (Complex.I • ξ - Complex.I • J₁.toFun η,
        Complex.I • η - Complex.I • J₁.toFun ξ) ∈ D₁.halfGraph :=
      (h1.sub h2).congr fun n => (map_sub _ _ _).symm
    have hsm := RealSpectralCalculus.halfGraph_smul D₁ hsub (s : ℂ)
    have hJ : J₁.toFun vR = (s : ℂ) • (Complex.I • η - Complex.I • J₁.toFun ξ) := by
      dsimp only [vR]
      rw [J₁.map_smulc, Complex.conj_ofReal, J₁.map_sub, J₁.map_smulc, J₁.map_smulc,
        Complex.conj_I, J₁.involution, neg_smul, neg_smul, sub_neg_eq_add, add_comm,
        sub_eq_add_neg]
    rwa [hJ]
  have huR_mem (t : ℝ) : ((segalUnitaryGroup uR).U t).toClm ∈ wedgeVN m hm :=
    segalWeyl_mem_wedgeVN_of_halfGraph m hm huR_hg t
  have hvR_mem (t : ℝ) : ((segalUnitaryGroup vR).U t).toClm ∈ wedgeVN m hm :=
    segalWeyl_mem_wedgeVN_of_halfGraph m hm hvR_hg t
  have huL_mem (t : ℝ) : ((segalUnitaryGroup uL).U t).toClm ∈ (wedgeVN m hm).commutant :=
    segalWeyl_conj_mem_commutant m hm huR_mem t
  have hvL_mem (t : ℝ) : ((segalUnitaryGroup vL).U t).toClm ∈ (wedgeVN m hm).commutant := by
    rw [segalUnitaryGroup_neg_vec (J₁.toFun vR) t]
    exact segalWeyl_conj_mem_commutant m hm hvR_mem (-t)
  have huv_im : (inner ℂ uR vR).im = 1 := by
    dsimp only [uR, vR]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
      inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, h12, h21, mul_zero, sub_zero, zero_sub,
      inner_self_eq_norm_sq_to_K, hξ_norm, J₁.antiunitary, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    have hval : (s : ℂ) * ((s : ℂ) * (Complex.I * ((1 : ℝ) : ℂ) ^ 2 +
        -(Complex.I * ((‖η‖ : ℂ) ^ 2)))) = Complex.I := by
      have h1 : (s : ℂ) * (s : ℂ) * (1 - (‖η‖ : ℂ) ^ 2) = 1 := by
        norm_cast; rw [← sq, hs_sq]; exact inv_mul_cancel₀ h1_sub_r2_pos.ne'
      push_cast; linear_combination Complex.I * h1
    rw [hval, Complex.I_im]
  have huL_eq : uL = (s : ℂ) • (J₁.toFun ξ + η) := by
    dsimp only [uL, uR]
    rw [J₁.map_smulc, Complex.conj_ofReal, J₁.map_add, J₁.involution]
  have hvL_eq : vL = (s : ℂ) • (Complex.I • J₁.toFun ξ - Complex.I • η) := by
    dsimp only [vL, vR]
    rw [J₁.map_smulc, Complex.conj_ofReal, J₁.map_sub, J₁.map_smulc, J₁.map_smulc,
      Complex.conj_I, J₁.involution, neg_smul, neg_smul, sub_neg_eq_add, ← smul_neg,
      neg_add, neg_neg, sub_eq_add_neg, add_comm]
  have huR_uL_im : (inner ℂ uR uL).im = 0 := by
    dsimp only [uR]; rw [huL_eq]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
      inner_add_right, inner_add_right, h10, h22', zero_add, add_zero, J₁.antiunitary,
      hη_inner_eq]
    have hreal : (s : ℂ) * ((s : ℂ) * ((rη : ℂ) + (rη : ℂ))) = ((s * s * (2 * rη) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.ofReal_im]
  have hvR_vL_im : (inner ℂ vR vL).im = 0 := by
    dsimp only [vR]; rw [hvL_eq]
    rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_sub_left,
      inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, Complex.conj_I, h10, h22', J₁.antiunitary, hη_inner_eq]
    have hreal : (s : ℂ) * ((s : ℂ) *
        (-Complex.I * (Complex.I * 0) - -Complex.I * (Complex.I * (rη : ℂ)) -
        (-Complex.I * (Complex.I * (rη : ℂ)) - -Complex.I * (Complex.I * 0)))) =
        ((-(s * s * (2 * rη)) : ℝ) : ℂ) := by
      have hi : -Complex.I * Complex.I = 1 := by linear_combination -Complex.I_sq
      push_cast; linear_combination -(2 * (s : ℂ) ^ 2 * (rη : ℂ)) * hi
    rw [hreal, Complex.ofReal_im]
  have huR_norm_ge : 1 ≤ ‖uR‖ ^ 2 := by
    have hsq : ‖uR‖ ^ 2 = (1 + ‖η‖ ^ 2) / (1 - ‖η‖ ^ 2) := by
      have hin : inner ℂ uR uR = (((1 + ‖η‖ ^ 2) / (1 - ‖η‖ ^ 2) : ℝ) : ℂ) := by
        dsimp only [uR]
        rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left,
          inner_add_right, inner_add_right, h12, h21, add_zero, zero_add,
          inner_self_eq_norm_sq_to_K, hξ_norm, J₁.antiunitary, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        have h1 : s * (s * (1 + ‖η‖ ^ 2)) = (1 + ‖η‖ ^ 2) / (1 - ‖η‖ ^ 2) := by
          rw [← mul_assoc, ← sq, hs_sq, div_eq_inv_mul]
        have h2 := congrArg Complex.ofReal h1
        push_cast at h2 ⊢; simpa only [one_pow] using h2
      rw [inner_self_eq_norm_sq_to_K] at hin
      exact Complex.ofReal_injective (by push_cast at hin ⊢; exact hin)
    rw [hsq, le_div_iff₀ h1_sub_r2_pos]; nlinarith [sq_nonneg ‖η‖]
  let d := ξ - η
  have horth_d : inner ℂ d (J₁.toFun d) = 0 :=
    wedge_boost_band_orth_J m hm hε0 (by dsimp [d]; rw [map_sub, hξ_band, hη_band])
      (by dsimp [d]; rw [map_sub, hξ_band, hη_band])
  have horth_d' : inner ℂ (J₁.toFun d) d = 0 := by rw [← inner_conj_symm, horth_d, map_zero]
  have h2d_le : 2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) ≤ 2 * ε := by
    rw [div_le_iff₀ h1_sub_r2_pos]
    have hnn : 0 ≤ 1 - Real.exp (-ε) := by
      linarith [Real.exp_lt_one_iff.mpr (by linarith : -ε < 0)]
    have h1 : 2 * ‖d‖ ^ 2 ≤ 2 * (1 - Real.exp (-ε)) ^ 2 := by dsimp [d]; linarith
    have h2 : 2 * (1 - Real.exp (-ε)) ^ 2 ≤ 2 * ε * (1 - Real.exp (-ε)) := by
      nlinarith [h1_sub_exp_le]
    nlinarith [h1_sub_r2_ge, hε0]
  have hu_diff : ‖uR - uL‖ ^ 2 ≤ 2 * ε := by
    have heq : uR - uL = (s : ℂ) • (d - J₁.toFun d) := by
      dsimp only [uR, d]; rw [huL_eq, ← smul_sub, J₁.map_sub]; congr 1; abel
    have hsq : ‖uR - uL‖ ^ 2 = 2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) := by
      have hin : inner ℂ (uR - uL) (uR - uL) = ((2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) : ℝ) : ℂ) := by
        rw [heq, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          inner_sub_left d (J₁.toFun d), inner_sub_right d d (J₁.toFun d),
          inner_sub_right (J₁.toFun d) d (J₁.toFun d), horth_d, horth_d', sub_zero, zero_sub,
          sub_neg_eq_add, J₁.antiunitary, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        have h1 : s * (s * (‖d‖ ^ 2 + ‖d‖ ^ 2)) = 2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) := by
          rw [← mul_assoc, ← sq, hs_sq, div_eq_inv_mul]; ring
        have h2 := congrArg Complex.ofReal h1
        push_cast at h2 ⊢; exact h2
      rw [inner_self_eq_norm_sq_to_K] at hin
      exact Complex.ofReal_injective (by push_cast at hin ⊢; exact hin)
    rw [hsq]; exact h2d_le
  have hv_add : ‖vR + vL‖ ^ 2 ≤ 2 * ε := by
    have heq : vR + vL = (s : ℂ) • (Complex.I • d + Complex.I • J₁.toFun d) := by
      dsimp only [vR, d]; rw [hvL_eq, ← smul_add, J₁.map_sub, smul_sub, smul_sub]; congr 1; abel
    have hsq : ‖vR + vL‖ ^ 2 = 2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) := by
      have hin : inner ℂ (vR + vL) (vR + vL) = ((2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) : ℝ) : ℂ) := by
        rw [heq, inner_smul_left, inner_smul_right, Complex.conj_ofReal,
          inner_add_left (Complex.I • d) (Complex.I • J₁.toFun d),
          inner_add_right (Complex.I • d) (Complex.I • d) (Complex.I • J₁.toFun d),
          inner_add_right (Complex.I • J₁.toFun d) (Complex.I • d) (Complex.I • J₁.toFun d),
          inner_smul_left, inner_smul_left, inner_smul_left, inner_smul_left,
          inner_smul_right, inner_smul_right, inner_smul_right, inner_smul_right, Complex.conj_I]
        simp only [horth_d, horth_d', mul_zero, add_zero, zero_add, J₁.antiunitary,
          inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
        have hi : -Complex.I * Complex.I = 1 := by linear_combination -Complex.I_sq
        have hsimpl : -Complex.I * (Complex.I * ((‖d‖ : ℂ) ^ 2)) +
            -Complex.I * (Complex.I * ((‖d‖ : ℂ) ^ 2)) = (2 : ℂ) * ((‖d‖ : ℂ) ^ 2) := by
          linear_combination (2 * ((‖d‖ : ℂ) ^ 2)) * hi
        rw [hsimpl]
        have h1 : s * (s * (2 * ‖d‖ ^ 2)) = 2 * ‖d‖ ^ 2 / (1 - ‖η‖ ^ 2) := by
          rw [← mul_assoc, ← sq, hs_sq, div_eq_inv_mul]
        have h2 := congrArg Complex.ofReal h1
        push_cast at h2 ⊢; exact h2
      rw [inner_self_eq_norm_sq_to_K] at hin
      exact Complex.ofReal_injective (by push_cast at hin ⊢; exact hin)
    rw [hsq]; exact h2d_le
  exact ⟨uR, vR, uL, vL, rfl, rfl, huR_mem, hvR_mem, huL_mem, hvL_mem,
    huv_im, huR_uL_im, hvR_vL_im, huR_norm_ge, hu_diff, hv_add⟩

end OneParticleBoostAndWedgeModes

section WeylPseudospinOperators

attribute [local instance] segalFockNontrivial scalarFockNontrivial'

private theorem segalUnitaryGroup_mul_eq {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u v : h) (t s : ℝ) :
    ((segalUnitaryGroup u).U t).toClm * ((segalUnitaryGroup v).U s).toClm =
      Complex.exp (-Complex.I * ((t * s * (inner ℂ u v).im : ℝ) : ℂ)) •
        ((segalUnitaryGroup (t • u + s • v)).U 1).toClm := by
  apply clm_ext_expVec
  intro w
  change ((segalUnitaryGroup u).U t).toClm (((segalUnitaryGroup v).U s).toClm (expVec w)) =
    Complex.exp (-Complex.I * ((t * s * (inner ℂ u v).im : ℝ) : ℂ)) •
      ((segalUnitaryGroup (t • u + s • v)).U 1).toClm (expVec w)
  rw [segalUnitaryGroup_expVec, map_smul, segalUnitaryGroup_expVec, segalUnitaryGroup_expVec,
    smul_smul, smul_smul, ← Complex.exp_add, ← Complex.exp_add]
  have hvec : w + (Complex.I * (s : ℂ)) • v + (Complex.I * (t : ℂ)) • u =
      w + (Complex.I * ((1 : ℝ) : ℂ)) • (t • u + s • v) := by
    rw [← Complex.coe_smul t u, ← Complex.coe_smul s v]
    simp only [Complex.ofReal_one, mul_one, smul_add, smul_smul]
    module
  rw [hvec]
  congr 2
  have hnorm : ‖t • u + s • v‖ ^ 2 =
      t ^ 2 * ‖u‖ ^ 2 + 2 * t * s * (inner ℂ u v).re + s ^ 2 * ‖v‖ ^ 2 := by
    rw [← Complex.coe_smul t u, ← Complex.coe_smul s v, norm_add_sq_complex, norm_smul, norm_smul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  rw [← Complex.coe_smul t u, ← Complex.coe_smul s v,
    inner_add_right, inner_smul_right, inner_add_left, inner_smul_left, inner_smul_left,
    Complex.coe_smul t u, Complex.coe_smul s v, hnorm]
  simp only [Complex.ofReal_one, one_pow, Complex.conj_ofReal]
  have him : inner ℂ u v = ((inner ℂ u v).re : ℂ) + ((inner ℂ u v).im : ℂ) * Complex.I :=
    (Complex.re_add_im (inner ℂ u v)).symm
  push_cast
  linear_combination (t : ℂ) * (s : ℂ) * inner ℂ u v * Complex.I_sq +
    (-(t : ℂ) * (s : ℂ)) * him

private theorem segalUnitaryGroup_conj_eq {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u v : h) (t s : ℝ) :
    ((segalUnitaryGroup v).U (-s)).toClm * ((segalUnitaryGroup u).U t).toClm *
        ((segalUnitaryGroup v).U s).toClm =
      Complex.exp (-((2 * t * s * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) •
        ((segalUnitaryGroup u).U t).toClm := by
  apply clm_ext_expVec
  intro w
  change ((segalUnitaryGroup v).U (-s)).toClm
      (((segalUnitaryGroup u).U t).toClm (((segalUnitaryGroup v).U s).toClm (expVec w))) =
    Complex.exp (-((2 * t * s * (inner ℂ u v).im : ℝ) : ℂ) * Complex.I) •
      ((segalUnitaryGroup u).U t).toClm (expVec w)
  rw [segalUnitaryGroup_expVec, map_smul, segalUnitaryGroup_expVec, map_smul, map_smul,
    segalUnitaryGroup_expVec, segalUnitaryGroup_expVec, smul_smul, smul_smul, smul_smul,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  have hvec : w + (Complex.I * (s : ℂ)) • v + (Complex.I * (t : ℂ)) • u +
      (Complex.I * ((-s : ℝ) : ℂ)) • v = w + (Complex.I * (t : ℂ)) • u := by
    push_cast; module
  rw [hvec]
  congr 2
  rw [inner_add_right, inner_smul_right, inner_add_right, inner_add_right, inner_smul_right,
    inner_smul_right, inner_self_eq_norm_sq_to_K, ← inner_conj_symm v u]
  have hsub := Complex.sub_conj (inner ℂ u v)
  push_cast at hsub ⊢
  linear_combination (-(s : ℂ) ^ 2 * (‖v‖ : ℂ) ^ 2 +
      (t : ℂ) * (s : ℂ) * (inner ℂ u v - starRingEnd ℂ (inner ℂ u v))) * Complex.I_sq -
    (t : ℂ) * (s : ℂ) * hsub

private theorem segalUnitaryGroup_vacuum_inner {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u : h) (t : ℝ) :
    inner ℂ (vacuum h) (((segalUnitaryGroup u).U t).toClm (vacuum h)) =
      ((Real.exp (-(t ^ 2 / 2 * ‖u‖ ^ 2)) : ℝ) : ℂ) := by
  rw [← expVec_zero, segalUnitaryGroup_expVec, inner_smul_right, inner_expVec]
  simp [Complex.ofReal_exp]

private theorem norm_segalUnitaryGroup_sub_one_vacuum {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (u : h) (t : ℝ) :
    ‖(((segalUnitaryGroup u).U t).toClm - 1) (vacuum h)‖ ^ 2 ≤ t ^ 2 * ‖u‖ ^ 2 := by
  have h1 := norm_sub_sq_complex (((segalUnitaryGroup u).U t).toClm (vacuum h)) (vacuum h)
  have hu : ‖((segalUnitaryGroup u).U t).toClm (vacuum h)‖ = 1 := by
    rw [((segalUnitaryGroup u).U t).norm_apply, vacuum_norm]
  have hv : ‖vacuum h‖ = 1 := vacuum_norm h
  have hin : (inner ℂ (((segalUnitaryGroup u).U t).toClm (vacuum h)) (vacuum h)).re =
      Real.exp (-(t ^ 2 / 2 * ‖u‖ ^ 2)) := by
    rw [← Complex.conj_re, inner_conj_symm, segalUnitaryGroup_vacuum_inner, Complex.ofReal_re]
  change ‖((segalUnitaryGroup u).U t).toClm (vacuum h) - vacuum h‖ ^ 2 ≤ _
  rw [h1, hu, hv, hin]
  have hexp := Real.add_one_le_exp (-(t ^ 2 / 2 * ‖u‖ ^ 2))
  linarith

private theorem norm_segalUnitaryGroup_sub_vacuum {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] {u v : h}
    (hcomm : (inner ℂ u v).im = 0) (t : ℝ) :
    ‖(((segalUnitaryGroup u).U t).toClm - ((segalUnitaryGroup v).U t).toClm) (vacuum h)‖ ^ 2 ≤
      t ^ 2 * ‖u - v‖ ^ 2 := by
  let Uv := ((segalUnitaryGroup v).U (-t))
  have heq : Uv.toClm ((((segalUnitaryGroup u).U t).toClm -
      ((segalUnitaryGroup v).U t).toClm) (vacuum h)) =
      (((segalUnitaryGroup (u - v)).U t).toClm - 1) (vacuum h) := by
    change Uv.toClm (((segalUnitaryGroup u).U t).toClm (vacuum h) -
      ((segalUnitaryGroup v).U t).toClm (vacuum h)) = _
    rw [map_sub]
    have h1 : Uv.toClm (((segalUnitaryGroup v).U t).toClm (vacuum h)) = vacuum h :=
      segalUnitaryGroup_neg v t (vacuum h)
    have h2 : Uv.toClm (((segalUnitaryGroup u).U t).toClm (vacuum h)) =
        ((segalUnitaryGroup (u - v)).U t).toClm (vacuum h) := by
      have hmul := congrArg (fun T : BoseFockSpace h →L[ℂ] BoseFockSpace h => T (vacuum h))
        (segalUnitaryGroup_mul_eq v u (-t) t)
      have him : (inner ℂ v u).im = 0 := by rw [← inner_conj_symm, Complex.conj_im, hcomm, neg_zero]
      rw [him, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul] at hmul
      have hsc : (-t) • v + t • u = t • (u - v) := by rw [smul_sub, neg_smul]; abel
      rw [hsc] at hmul
      have hsc_u : ((segalUnitaryGroup (t • (u - v))).U 1).toClm (vacuum h) =
          ((segalUnitaryGroup (u - v)).U t).toClm (vacuum h) := by
        rw [← expVec_zero, segalUnitaryGroup_expVec, segalUnitaryGroup_expVec]
        simp only [inner_zero_right, mul_zero, add_zero, one_pow, Complex.ofReal_one, mul_one,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        congr 1
        · congr 1; push_cast; ring
        · congr 1; rw [← Complex.coe_smul t (u - v), smul_smul]
      exact hmul.trans hsc_u
    rw [h1, h2]; rfl
  have hn : ‖(((segalUnitaryGroup u).U t).toClm -
      ((segalUnitaryGroup v).U t).toClm) (vacuum h)‖ =
      ‖(((segalUnitaryGroup (u - v)).U t).toClm - 1) (vacuum h)‖ := by
    rw [← Uv.norm_apply, heq]
  rw [hn]
  exact norm_segalUnitaryGroup_sub_one_vacuum (u - v) t

private theorem offDiagOpB_mem_wedgeVN_of_group_mem (m : ℝ) (hm : 0 < m)
    {u : OneParticleSpace m hm}
    (hu : ∀ t : ℝ, ((segalUnitaryGroup u).U t).toClm ∈ wedgeVN m hm)
    (g : ℝ → ℂ) {C : ℝ} (hgm : Measurable g) (hgb : ∀ t, ‖g t‖ ≤ C) :
    let E := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u))
    BorelPVM.offDiagOpB E g hgm hgb ∈ wedgeVN m hm := by
  intro E
  have hEG : BorelPVM.stoneGroupB E = segalUnitaryGroup u :=
    stonesEquivB.apply_symm_apply (segalUnitaryGroup u)
  let T := BorelPVM.offDiagOpB E g hgm hgb
  have hTstar : star T =
      BorelPVM.offDiagOpB E (fun lam => starRingEnd ℂ (g lam))
        (Complex.continuous_conj.measurable.comp hgm)
        (fun lam => by rw [Complex.norm_conj]; exact hgb lam) := by
    dsimp only [T]
    rw [ContinuousLinearMap.star_eq_adjoint, BorelPVM.offDiagOpB_adjoint]
  let Ts : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm := T
  let CommAlg : StarSubalgebra ℂ (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) :=
    { carrier := {A | A * Ts = Ts * A ∧ A * star Ts = star Ts * A}
      mul_mem' := fun {a b} ha hb =>
        ⟨by rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc],
         by rw [mul_assoc, hb.2, ← mul_assoc, ha.2, mul_assoc]⟩
      one_mem' := ⟨by simp, by simp⟩
      add_mem' := fun {a b} ha hb =>
        ⟨by rw [add_mul, mul_add, ha.1, hb.1], by rw [add_mul, mul_add, ha.2, hb.2]⟩
      zero_mem' := ⟨by simp, by simp⟩
      algebraMap_mem' := fun c => ⟨Algebra.commutes c Ts, Algebra.commutes c (star Ts)⟩
      star_mem' := fun {a} ha =>
        ⟨by
           have h := congrArg star ha.2
           simpa only [star_mul, star_star] using h.symm,
         by
           have h := congrArg star ha.1
           simpa only [star_mul, star_star] using h.symm⟩ }
  have hComm_cl : IsClosed (CommAlg : Set (ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)) :=
    (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)).inter
      (isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id))
  have hsub : regionAlgebra m hm leftRindlerWedge ≤ CommAlg := by
    refine StarSubalgebra.topologicalClosure_minimal (StarAlgebra.adjoin_le ?_) hComm_cl
    rintro _ ⟨v, ⟨f, hf, rfl⟩, s, rfl⟩
    let V := UnitaryBorelConjugation.unitaryEquiv
      ((segalUnitaryGroup (massShellRestriction m hm f)).U s)
    let Vs : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm :=
      ((segalUnitaryGroup (massShellRestriction m hm f)).U s).toClm
    have hVmem : Vs ∈ (wedgeVN m hm).commutant := by
      have hhd := bisognano_wichmann_wedge_haag_duality m hm
      change Vs ∈ ((wedgeVN m hm).commutant : Set _)
      rw [hhd]
      exact le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
        (WithLp.ofLp ⁻¹' leftRindlerWedge) f hf s)
    have hVcomm : ∀ t : ℝ, Commute (V : BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
        BoseFockSpace (OneParticleSpace m hm))
        ((BorelPVM.stoneGroupB E).U t).toClm := by
      intro t
      rw [hEG]
      exact ((VonNeumannAlgebra.mem_commutant_iff.mp hVmem) _ (hu t)).symm
    have h1 := unitary_commute_offDiagOpB E V hVcomm g hgm hgb
    have h2 := unitary_commute_offDiagOpB E V hVcomm (fun lam => starRingEnd ℂ (g lam))
      (Complex.continuous_conj.measurable.comp hgm)
      (fun lam => by rw [Complex.norm_conj]; exact hgb lam)
    refine ⟨h1.eq, ?_⟩
    change (V : BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
        BoseFockSpace (OneParticleSpace m hm)) * star T =
      star T * (V : BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
        BoseFockSpace (OneParticleSpace m hm))
    rw [hTstar]
    exact h2.eq
  have hmem_Lcomm : Ts ∈ (leftWedgeVN m hm).commutant := by
    change Ts ∈ ((bicommutantVN (regionAlgebra m hm leftRindlerWedge)).commutant : Set _)
    rw [bicommutantVN_commutant]
    intro A hA
    exact (hsub hA).1
  have hhd := bisognano_wichmann_wedge_haag_duality m hm
  have hmem_bicomm : Ts ∈ (wedgeVN m hm).commutant.commutant := by
    rw [VonNeumannAlgebra.mem_commutant_iff]
    intro B hB
    have hBL : B ∈ leftWedgeVN m hm := by
      change B ∈ (leftWedgeVN m hm : Set _); rw [← hhd]; exact hB
    exact VonNeumannAlgebra.mem_commutant_iff.mp hmem_Lcomm B hBL
  rwa [VonNeumannAlgebra.commutant_commutant] at hmem_bicomm

private theorem squareWave_conj_weyl (m : ℝ) (hm : 0 < m)
    {u v : OneParticleSpace m hm} (huv : (inner ℂ u v).im = 1) :
    let E := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u))
    let Z := BorelPVM.offDiagOpB E (fun lam => (squareWave lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_squareWave) (C := 1)
      (fun lam => by rw [Complex.norm_real, Real.norm_eq_abs, squareWave_abs])
    let U := ((segalUnitaryGroup v).U (1 / 2)).toClm
    Z * U = -(U * Z) := by
  intro E Z U
  have hEG : BorelPVM.stoneGroupB E = segalUnitaryGroup u :=
    stonesEquivB.apply_symm_apply (segalUnitaryGroup u)
  let V := UnitaryBorelConjugation.unitaryEquiv ((segalUnitaryGroup v).U (1 / 2))
  let E' := UnitaryBorelConjugation.conjBorelPVM V.symm E
  let Eshift := E.pushforward (fun lam : ℝ => lam - 1) (by fun_prop)
  have hmeas_eq (x : BoseFockSpace (OneParticleSpace m hm)) :
      BorelPVM.scalarPVMMeasureB E' x = BorelPVM.scalarPVMMeasureB Eshift x := by
    refine Measure.ext_of_charFun (funext fun t => ?_)
    rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real,
      UnitaryBorelConjugation.scalarPVMMeasureB_conjBorelPVM,
      BorelPVM.scalarPVMMeasureB_pushforward,
      integral_map (by fun_prop : Measurable fun lam : ℝ => lam - 1).aemeasurable
        (by fun_prop : Continuous fun lam : ℝ =>
          Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)).aestronglyMeasurable]
    have hL : ∫ lam : ℝ, Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)
        ∂(BorelPVM.scalarPVMMeasureB E (V x)) =
        inner ℂ (V x) (((segalUnitaryGroup u).U t).toClm (V x)) := by
      have h1 : (fun lam : ℝ => Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)) = expFun t := by
        funext lam; simp only [expFun]; congr 1; ring
      rw [h1, ← BorelPVM.inner_offDiagOpB_self E (expFun t) (expFun_measurable t)
        (BorelPVM.expFun_bdd_one t), ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, hEG]
    have hR : ∫ lam : ℝ, Complex.exp ((t : ℂ) * ((lam - 1 : ℝ) : ℂ) * Complex.I)
        ∂(BorelPVM.scalarPVMMeasureB E x) =
        Complex.exp (-((t : ℂ) * Complex.I)) *
          inner ℂ x (((segalUnitaryGroup u).U t).toClm x) := by
      have h1 : (fun lam : ℝ => Complex.exp ((t : ℂ) * ((lam - 1 : ℝ) : ℂ) * Complex.I)) =
          fun lam => Complex.exp (-((t : ℂ) * Complex.I)) * expFun t lam := by
        funext lam
        simp only [expFun, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, integral_const_mul, ← BorelPVM.inner_offDiagOpB_self E (expFun t)
        (expFun_measurable t) (BorelPVM.expFun_bdd_one t),
        ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, hEG]
    change ∫ lam : ℝ, Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)
        ∂(BorelPVM.scalarPVMMeasureB E (V.symm.symm x)) = _
    rw [LinearIsometryEquiv.symm_symm, hL, hR]
    have hconj := segalUnitaryGroup_conj_eq u v t (1 / 2)
    rw [huv] at hconj
    have harg : -((2 * t * (1 / 2) * 1 : ℝ) : ℂ) * Complex.I = -((t : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg] at hconj
    have hVadj : inner ℂ (V x) (((segalUnitaryGroup u).U t).toClm (V x)) =
        inner ℂ x ((((segalUnitaryGroup v).U (-(1 / 2))).toClm *
          ((segalUnitaryGroup u).U t).toClm * ((segalUnitaryGroup v).U (1 / 2)).toClm) x) := by
      change inner ℂ (((segalUnitaryGroup v).U (1 / 2)).toClm x)
        (((segalUnitaryGroup u).U t).toClm (((segalUnitaryGroup v).U (1 / 2)).toClm x)) = _
      rw [← ContinuousLinearMap.adjoint_inner_right (((segalUnitaryGroup v).U (1 / 2)).toClm),
        ← ContinuousLinearMap.star_eq_adjoint, segalUnitaryGroup_star]
      rfl
    rw [hVadj, hconj]
    change inner ℂ x (Complex.exp (-((t : ℂ) * Complex.I)) •
      ((segalUnitaryGroup u).U t).toClm x) = _
    exact inner_smul_right _ _ _
  have hUstar_Z_U : star U * Z * U = -Z := by
    ext y
    apply ext_inner_left ℂ
    intro x
    have hUadj : inner ℂ x ((star U * Z * U) y) = inner ℂ (V x) (Z (V y)) := by
      change inner ℂ x ((star U) (Z (U y))) = _
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      rfl
    rw [hUadj]
    have h1 : inner ℂ (V x) (Z (V y)) =
        BorelPVM.offDiagIntegralB E' (fun lam => (squareWave lam : ℂ)) x y := by
      rw [UnitaryBorelConjugation.offDiagIntegralB_conjBorelPVM]
      simp only [LinearIsometryEquiv.symm_symm]
      exact BorelPVM.offDiagOpB_inner E (fun lam => (squareWave lam : ℂ)) _ _ (V x) (V y)
    have h2 : BorelPVM.offDiagIntegralB E' (fun lam => (squareWave lam : ℂ)) x y =
        BorelPVM.offDiagIntegralB Eshift (fun lam => (squareWave lam : ℂ)) x y := by
      simp only [BorelPVM.offDiagIntegralB, hmeas_eq]
    have h3 : BorelPVM.offDiagIntegralB Eshift (fun lam => (squareWave lam : ℂ)) x y =
        BorelPVM.offDiagIntegralB E (fun lam => -(squareWave lam : ℂ)) x y := by
      have hint_push (z : BoseFockSpace (OneParticleSpace m hm)) :
          ∫ lam : ℝ, (squareWave lam : ℂ) ∂(BorelPVM.scalarPVMMeasureB Eshift z) =
            ∫ lam : ℝ, -(squareWave lam : ℂ) ∂(BorelPVM.scalarPVMMeasureB E z) := by
        dsimp only [Eshift]
        rw [BorelPVM.scalarPVMMeasureB_pushforward,
          integral_map (by fun_prop : Measurable fun lam : ℝ => lam - 1).aemeasurable
            (f := fun lam : ℝ => (squareWave lam : ℂ))
            (Complex.continuous_ofReal.measurable.comp measurable_squareWave).aestronglyMeasurable]
        refine integral_congr_ae (ae_of_all _ fun lam => ?_)
        dsimp only
        rw [squareWave_shift_one, Complex.ofReal_neg]
      simp only [BorelPVM.offDiagIntegralB, hint_push]
    rw [h1, h2, h3, ← BorelPVM.offDiagOpB_inner E (fun lam => -(squareWave lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_squareWave).neg (C := 1)
      (fun lam => by rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, squareWave_abs]),
      BorelPVM.offDiagOpB_neg]
  have hU_Ustar : U * star U = 1 := by
    dsimp only [U]
    rw [segalUnitaryGroup_star]
    ext x
    change ((segalUnitaryGroup v).U (1 / 2)).toClm
      (((segalUnitaryGroup v).U (-(1 / 2))).toClm x) = x
    simpa only [neg_neg] using segalUnitaryGroup_neg v (-(1 / 2)) x
  calc Z * U = (U * star U) * Z * U := by rw [hU_Ustar, one_mul]
    _ = U * (star U * Z * U) := by noncomm_ring
    _ = U * (-Z) := by rw [hUstar_Z_U]
    _ = -(U * Z) := mul_neg U Z

private theorem continuous_squareWaveApprox (N : ℕ) : Continuous (squareWaveApprox N) := by
  unfold squareWaveApprox
  exact continuous_const.mul (continuous_sum_range N _ fun k => by fun_prop)

private theorem norm_squareWaveTerm_le_one (k : ℕ) (lam : ℝ) :
    ‖(((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), Real.norm_eq_abs]
  have h1 : (2 * (k : ℝ) + 1)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h2 : |Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam)| ≤ 1 := Real.abs_sin_le_one _
  calc (2 * (k : ℝ) + 1)⁻¹ * |Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam)|
      ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

private theorem norm_squareWaveSum_le (N : ℕ) (lam : ℝ) :
    ‖∑ k ∈ Finset.range N, (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)‖ ≤ (N : ℝ) := by
  calc ‖∑ k ∈ Finset.range N, _‖
      ≤ ∑ k ∈ Finset.range N, ‖(((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => norm_squareWaveTerm_le_one k lam
    _ = (N : ℝ) := by simp

private theorem norm_squareWaveApprox_le (N : ℕ) (lam : ℝ) :
    ‖(squareWaveApprox N lam : ℂ)‖ ≤ (4 / Real.pi) * (N : ℝ) := by
  have heq : (squareWaveApprox N lam : ℂ) = ((4 / Real.pi : ℝ) : ℂ) *
      ∑ k ∈ Finset.range N, (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ) := by
    unfold squareWaveApprox
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_inv_mul]
  rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (norm_squareWaveSum_le N lam) (by positivity)

private theorem measurable_sin_mul_complex (ω : ℝ) :
    Measurable fun lam : ℝ => (Real.sin (ω * lam) : ℂ) :=
  Complex.continuous_ofReal.measurable.comp
    (by fun_prop : Continuous fun lam : ℝ => Real.sin (ω * lam)).measurable

private theorem measurable_squareWaveTerm (k : ℕ) :
    Measurable fun lam : ℝ => (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
      (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ) :=
  measurable_const.mul (measurable_sin_mul_complex ((2 * (k : ℝ) + 1) * Real.pi))

private theorem measurable_squareWaveSum (M : ℕ) :
    Measurable fun lam : ℝ => ∑ k ∈ Finset.range M,
      (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ) :=
  Finset.measurable_sum _ fun k _ => measurable_squareWaveTerm k

private theorem offDiagOpB_squareWaveApprox_eq_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (E : BorelPVM H) (N : ℕ) :
    BorelPVM.offDiagOpB E (fun lam => (squareWaveApprox N lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
      (norm_squareWaveApprox_le N) =
    ((4 / Real.pi : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((BorelPVM.stoneGroupB E).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((BorelPVM.stoneGroupB E).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm)) := by
  have hsin_op (ω : ℝ) :
      BorelPVM.offDiagOpB E (fun lam => (Real.sin (ω * lam) : ℂ))
        (measurable_sin_mul_complex ω) (C := 1)
        (fun lam => by rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _) =
      ((-(Complex.I / 2)) : ℂ) • (((BorelPVM.stoneGroupB E).U ω).toClm -
        ((BorelPVM.stoneGroupB E).U (-ω)).toClm) := by
    have hfun : (fun lam : ℝ => (Real.sin (ω * lam) : ℂ)) =
        fun lam => (-(Complex.I / 2)) • (expFun ω lam - expFun (-ω) lam) := by
      funext lam
      rw [Complex.ofReal_sin, Complex.sin, smul_eq_mul]
      simp only [expFun, Complex.ofReal_mul, Complex.ofReal_neg]
      have h1 : ((ω : ℂ) * (lam : ℂ)) * Complex.I = Complex.I * (ω : ℂ) * (lam : ℂ) := by ring
      have h2 : -((ω : ℂ) * (lam : ℂ)) * Complex.I =
          Complex.I * -(ω : ℂ) * (lam : ℂ) := by ring
      rw [h1, h2]
      ring
    have hmeas_diff : Measurable fun lam => expFun ω lam - expFun (-ω) lam :=
      (expFun_measurable ω).sub (expFun_measurable (-ω))
    have hbdd_diff (lam : ℝ) : ‖expFun ω lam - expFun (-ω) lam‖ ≤ 2 :=
      (norm_sub_le _ _).trans
        (by linarith [BorelPVM.expFun_bdd_one ω lam, BorelPVM.expFun_bdd_one (-ω) lam])
    rw [BorelPVM.offDiagOpB_congr E hfun _ _ (hmeas_diff.const_smul (-(Complex.I / 2)))
      (C₂ := ‖-(Complex.I / 2)‖ * 2) (fun lam => by
        rw [smul_eq_mul, norm_mul]
        exact mul_le_mul_of_nonneg_left (hbdd_diff lam) (norm_nonneg _)),
      BorelPVM.offDiagOpB_const_smul E (-(Complex.I / 2))
        (fun lam => expFun ω lam - expFun (-ω) lam) hmeas_diff hbdd_diff,
      BorelPVM.offDiagOpB_sub E (expFun ω) (expFun (-ω)) (expFun_measurable ω)
        (BorelPVM.expFun_bdd_one ω) (expFun_measurable (-ω)) (BorelPVM.expFun_bdd_one (-ω)),
      ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB,
      ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB]
  have hterm_inner (k : ℕ) (x y : H) :
      inner ℂ x (((((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((BorelPVM.stoneGroupB E).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((BorelPVM.stoneGroupB E).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm))) y) =
      BorelPVM.offDiagIntegralB E
        (fun lam => (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)) x y := by
    rw [← hsin_op ((2 * (k : ℝ) + 1) * Real.pi), _root_.smul_apply, inner_smul_right,
      BorelPVM.offDiagOpB_inner, ← smul_eq_mul, ← BorelPVM.offDiagIntegralB_smul]
    simp only [smul_eq_mul]
  have hsum_inner (M : ℕ) (x y : H) :
      inner ℂ x ((∑ k ∈ Finset.range M, (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((BorelPVM.stoneGroupB E).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((BorelPVM.stoneGroupB E).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm))) y) =
      BorelPVM.offDiagIntegralB E (fun lam => ∑ k ∈ Finset.range M,
        (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
          (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)) x y := by
    induction M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, _root_.zero_apply, inner_zero_right,
        BorelPVM.offDiagIntegralB_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ, _root_.add_apply, inner_add_right, ih, hterm_inner]
      have hsplit : (fun lam : ℝ => ∑ k ∈ Finset.range (M + 1),
          (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
            (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)) =
          fun lam => (∑ k ∈ Finset.range M,
            (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
              (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)) +
            (((2 * (M : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
              (Real.sin ((2 * (M : ℝ) + 1) * Real.pi * lam) : ℂ) :=
        funext fun lam => Finset.sum_range_succ _ M
      rw [hsplit, BorelPVM.offDiagIntegralB_add_of_bounded E _ _ x y
        (measurable_squareWaveSum M) (measurable_squareWaveTerm M)
        (norm_squareWaveSum_le M) (norm_squareWaveTerm_le_one M)]
  symm
  apply BorelPVM.eq_offDiagOpB_of_inner
  intro x y
  rw [_root_.smul_apply, inner_smul_right, hsum_inner, ← smul_eq_mul,
    ← BorelPVM.offDiagIntegralB_smul]
  have hfunN : (fun lam : ℝ => ((4 / Real.pi : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) *
        (Real.sin ((2 * (k : ℝ) + 1) * Real.pi * lam) : ℂ)) =
      fun lam => (squareWaveApprox N lam : ℂ) := by
    funext lam
    unfold squareWaveApprox
    rw [smul_eq_mul]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [div_eq_inv_mul]
  rw [hfunN]

private theorem squareWaveApprox_op_eq_sum (m : ℝ) (hm : 0 < m)
    (u : OneParticleSpace m hm) (N : ℕ) :
    BorelPVM.offDiagOpB (stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u)))
      (fun lam => (squareWaveApprox N lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
      (norm_squareWaveApprox_le N) =
    ((4 / Real.pi : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((segalUnitaryGroup u).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((segalUnitaryGroup u).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm)) := by
  have h := offDiagOpB_squareWaveApprox_eq_sum
    (stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u))) N
  have hEG : BorelPVM.stoneGroupB (stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u))) =
      segalUnitaryGroup u := stonesEquivB.apply_symm_apply (segalUnitaryGroup u)
  rwa [hEG] at h

private theorem scalarPVMMeasureB_segalUnitaryGroup_vacuum (m : ℝ) (hm : 0 < m)
    (u : OneParticleSpace m hm) :
    BorelPVM.scalarPVMMeasureB (stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u)))
      (vacuum (OneParticleSpace m hm)) = gaussianReal 0 (⟨‖u‖ ^ 2, sq_nonneg _⟩ : ℝ≥0) := by
  let E := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u))
  let v : ℝ≥0 := ⟨‖u‖ ^ 2, sq_nonneg _⟩
  change BorelPVM.scalarPVMMeasureB E (vacuum (OneParticleSpace m hm)) = gaussianReal 0 v
  have hEG : BorelPVM.stoneGroupB E = segalUnitaryGroup u :=
    stonesEquivB.apply_symm_apply (segalUnitaryGroup u)
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [MeasureTheory.charFun_apply_real, ProbabilityTheory.charFun_gaussianReal]
  have h1 : (fun lam : ℝ => Complex.exp ((t : ℂ) * (lam : ℂ) * Complex.I)) = expFun t := by
    funext lam; simp only [expFun]; congr 1; ring
  rw [h1, ← BorelPVM.inner_offDiagOpB_self E (expFun t) (expFun_measurable t)
    (BorelPVM.expFun_bdd_one t), ← BorelPVM.stoneGroupB_U_toClm_eq_offDiagOpB, hEG,
    segalUnitaryGroup_vacuum_inner, Complex.ofReal_exp]
  have hv : (v : ℝ) = ‖u‖ ^ 2 := rfl
  rw [hv]
  congr 1; push_cast; ring

private theorem squareWave_op_involution (m : ℝ) (hm : 0 < m) (u : OneParticleSpace m hm) :
    IsSelfAdjointInvolution
      (BorelPVM.offDiagOpB (stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u)))
        (fun lam => (squareWave lam : ℂ))
        (Complex.continuous_ofReal.measurable.comp measurable_squareWave) (C := 1)
        (fun lam => by rw [Complex.norm_real, Real.norm_eq_abs, squareWave_abs])) := by
  let ER := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup u))
  refine ⟨?_, ?_⟩
  · change star (BorelPVM.offDiagOpB ER _ _ _) = BorelPVM.offDiagOpB ER _ _ _
    rw [ContinuousLinearMap.star_eq_adjoint, BorelPVM.offDiagOpB_adjoint]
    exact BorelPVM.offDiagOpB_congr ER (funext fun lam => Complex.conj_ofReal _) _ _ _ _
  · change (BorelPVM.offDiagOpB ER _ _ _).comp (BorelPVM.offDiagOpB ER _ _ _) = 1
    rw [BorelPVM.offDiagOpB_mul ER (fun lam => (squareWave lam : ℂ))
      (fun lam => (squareWave lam : ℂ)) _ _ _ _
      ((Complex.continuous_ofReal.measurable.comp measurable_squareWave).mul
        (Complex.continuous_ofReal.measurable.comp measurable_squareWave))
      (Cp := 1) (fun lam => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, squareWave_abs, mul_one])]
    have h1 : (fun lam : ℝ => (squareWave lam : ℂ) * (squareWave lam : ℂ)) =
        fun _ => (1 : ℂ) := by
      funext lam
      rw [← Complex.ofReal_mul, ← sq, squareWave_sq, Complex.ofReal_one]
    rw [BorelPVM.offDiagOpB_congr ER h1 _ _ measurable_const (C₂ := 1) (fun _ => by simp),
      BorelPVM.offDiagOpB_one]

private theorem wedge_U_mul_error (m : ℝ) (hm : 0 < m)
    {vR vL : OneParticleSpace m hm} {ε : ℝ}
    (hvR_vL_im : (inner ℂ vR vL).im = 0) (hv_add : ‖vR + vL‖ ^ 2 ≤ 2 * ε) :
    ‖(((segalUnitaryGroup vR).U (1 / 2)).toClm * ((segalUnitaryGroup vL).U (1 / 2)).toClm - 1)
      (vacuum (OneParticleSpace m hm))‖ ^ 2 ≤ ε / 2 := by
  have hmul : ((segalUnitaryGroup vR).U (1 / 2)).toClm *
      ((segalUnitaryGroup vL).U (1 / 2)).toClm =
      ((segalUnitaryGroup (vR + vL)).U (1 / 2)).toClm := by
    rw [segalUnitaryGroup_mul_eq vR vL (1 / 2) (1 / 2), hvR_vL_im, mul_zero,
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul, ← smul_add]
    apply clm_ext_expVec
    intro w
    rw [segalUnitaryGroup_expVec, segalUnitaryGroup_expVec,
      ← Complex.coe_smul (1 / 2 : ℝ) (vR + vL)]
    simp only [one_pow, Complex.ofReal_one, mul_one, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, smul_smul,
      inner_smul_left, Complex.conj_ofReal]
    congr 2
    push_cast; ring
  rw [hmul]
  have h1 := norm_segalUnitaryGroup_sub_one_vacuum (vR + vL) (1 / 2)
  nlinarith [hv_add]

private theorem wedge_Z_approx_error (m : ℝ) (hm : 0 < m)
    {uR : OneParticleSpace m hm} (huR_norm_ge : 1 ≤ ‖uR‖ ^ 2) (N : ℕ) :
    let ER := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup uR))
    let ZR := BorelPVM.offDiagOpB ER (fun lam => (squareWave lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp measurable_squareWave) (C := 1)
      (fun lam => by rw [Complex.norm_real, Real.norm_eq_abs, squareWave_abs])
    let HR := BorelPVM.offDiagOpB ER (fun lam => (squareWaveApprox N lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
      (norm_squareWaveApprox_le N)
    ‖(ZR - HR) (vacuum (OneParticleSpace m hm))‖ ^ 2 ≤
      2 * ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 := by
  intro ER ZR HR
  have hdiff : ZR - HR = BorelPVM.offDiagOpB ER
      (fun lam => ((squareWave lam - squareWaveApprox N lam : ℝ) : ℂ))
      (Complex.continuous_ofReal.measurable.comp
        (measurable_squareWave.sub (continuous_squareWaveApprox N).measurable))
      (C := 1 + (4 / Real.pi) * (N : ℝ)) (fun lam => by
        rw [Complex.ofReal_sub]
        exact (norm_sub_le _ _).trans (add_le_add
          (by rw [Complex.norm_real, Real.norm_eq_abs, squareWave_abs])
          (norm_squareWaveApprox_le N lam))) := by
    dsimp only [ZR, HR]
    symm
    rw [BorelPVM.offDiagOpB_congr ER (funext fun lam => Complex.ofReal_sub _ _) _ _
      ((Complex.continuous_ofReal.measurable.comp measurable_squareWave).sub
        (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable))
      (C₂ := 1 + (4 / Real.pi) * (N : ℝ)) (fun lam => (norm_sub_le _ _).trans (add_le_add
        (by rw [Complex.norm_real, Real.norm_eq_abs, squareWave_abs])
        (norm_squareWaveApprox_le N lam))),
      BorelPVM.offDiagOpB_sub]
  rw [hdiff, BorelPVM.norm_offDiagOpB_apply_sq, scalarPVMMeasureB_segalUnitaryGroup_vacuum]
  have hnorm_eq : (fun t : ℝ => ‖((squareWave t - squareWaveApprox N t : ℝ) : ℂ)‖ ^ 2) =
      fun t => (squareWave t - squareWaveApprox N t) ^ 2 := by
    funext t; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hnorm_eq]
  refine integral_periodic_gaussianReal_le (v := ⟨‖uR‖ ^ 2, sq_nonneg _⟩) huR_norm_ge
    ((measurable_squareWave.sub (continuous_squareWaveApprox N).measurable).pow_const 2)
    (fun _ => sq_nonneg _) ⟨(1 + (4 / Real.pi) * (N : ℝ)) ^ 2, fun q => ?_⟩
    (fun q => by rw [squareWave_periodic, squareWaveApprox_periodic])
  have hab : |squareWave q - squareWaveApprox N q| ≤ 1 + (4 / Real.pi) * (N : ℝ) := by
    have h1 := norm_squareWaveApprox_le N q
    rw [Complex.norm_real, Real.norm_eq_abs] at h1
    calc |squareWave q - squareWaveApprox N q| ≤ |squareWave q| + |squareWaveApprox N q| :=
          abs_sub _ _
      _ ≤ 1 + (4 / Real.pi) * (N : ℝ) := by rw [squareWave_abs]; linarith
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) hab 2

private theorem clm_fourier_sum_sub_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (c : ℂ) (d : ℕ → ℂ) (e : ℂ)
    (A B C D : ℕ → H →L[ℂ] H) (N : ℕ) (Ω : H) :
    (c • ∑ k ∈ Finset.range N, d k • (e • (A k - B k))) Ω -
      (c • ∑ k ∈ Finset.range N, d k • (e • (C k - D k))) Ω =
    c • ∑ k ∈ Finset.range N, d k • (e • (((A k - C k) Ω) - ((B k - D k) Ω))) := by
  have hclm_sum (M : ℕ) (f : ℕ → H →L[ℂ] H) :
      (∑ k ∈ Finset.range M, f k) Ω = ∑ k ∈ Finset.range M, f k Ω := by
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      change (∑ k ∈ Finset.range M, f k) Ω + f M Ω = _
      rw [ih]
  rw [_root_.smul_apply, _root_.smul_apply, hclm_sum, hclm_sum,
    ← smul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [_root_.smul_apply, _root_.smul_apply, _root_.smul_apply, _root_.smul_apply,
    ← smul_sub, ← smul_sub]
  congr 1; congr 1
  change (A k Ω - B k Ω) - (C k Ω - D k Ω) = (A k Ω - C k Ω) - (B k Ω - D k Ω)
  exact sub_sub_sub_comm _ _ _ _

private theorem wedge_H_diff_error (m : ℝ) (hm : 0 < m)
    {uR uL : OneParticleSpace m hm} {ε : ℝ}
    (huL_eq : uL = (wedgeOneParticleConj m hm).toFun uR)
    (huR_uL_im : (inner ℂ uR uL).im = 0) (hu_diff : ‖uR - uL‖ ^ 2 ≤ 2 * ε) (N : ℕ) :
    let J : AntiunitaryInvolution (BoseFockSpace (OneParticleSpace m hm)) := wedgeFockConj m hm
    let ER := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup uR))
    let HR := BorelPVM.offDiagOpB ER (fun lam => (squareWaveApprox N lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
      (norm_squareWaveApprox_le N)
    let HL := antiunitaryConj J HR
    ‖(HR - HL) (vacuum (OneParticleSpace m hm))‖ ≤ 4 * (N : ℝ) * Real.sqrt (2 * ε) := by
  intro J ER HR HL
  let Ω := vacuum (OneParticleSpace m hm)
  have hHR_eq : HR = ((4 / Real.pi : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((segalUnitaryGroup uR).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((segalUnitaryGroup uR).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm)) :=
    squareWaveApprox_op_eq_sum m hm uR N
  have hJ_sin (ω : ℝ) :
      antiunitaryConj J (((-(Complex.I / 2)) : ℂ) •
        (((segalUnitaryGroup uR).U ω).toClm - ((segalUnitaryGroup uR).U (-ω)).toClm)) =
      ((-(Complex.I / 2)) : ℂ) •
        (((segalUnitaryGroup uL).U ω).toClm - ((segalUnitaryGroup uL).U (-ω)).toClm) := by
    ext x
    change (FockAntiunitary.lift _ (wedgeOneParticleConj m hm))
      (((-(Complex.I / 2)) : ℂ) •
        (((segalUnitaryGroup uR).U ω).toClm
          ((FockAntiunitary.lift _ (wedgeOneParticleConj m hm)) x) -
        ((segalUnitaryGroup uR).U (-ω)).toClm
          ((FockAntiunitary.lift _ (wedgeOneParticleConj m hm)) x))) = _
    rw [(FockAntiunitary.lift _ (wedgeOneParticleConj m hm)).map_smulₛₗ,
      map_sub, lift_segalUnitaryGroup, lift_segalUnitaryGroup, neg_neg, ← huL_eq]
    have hinv : (FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm))
        ((FockAntiunitary.lift (OneParticleSpace m hm) (wedgeOneParticleConj m hm)) x) = x :=
      (wedgeFockConj m hm).involution x
    rw [hinv]
    have hc : (starRingEnd ℂ) (-(Complex.I / 2)) = Complex.I / 2 := by
      simp [Complex.conj_I, map_div₀, map_ofNat]
      ring
    rw [hc]
    change (Complex.I / 2) • (((segalUnitaryGroup uL).U (-ω)).toClm x -
        ((segalUnitaryGroup uL).U ω).toClm x) =
      ((-(Complex.I / 2)) : ℂ) • (((segalUnitaryGroup uL).U ω).toClm x -
        ((segalUnitaryGroup uL).U (-ω)).toClm x)
    rw [neg_smul, ← smul_neg, neg_sub]
  have hJ_sum (M : ℕ) (f : ℕ → BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
      BoseFockSpace (OneParticleSpace m hm)) :
      antiunitaryConj J (∑ k ∈ Finset.range M, f k) =
        ∑ k ∈ Finset.range M, antiunitaryConj J (f k) := by
    induction M with
    | zero =>
      ext x; simp [antiunitaryConj_apply, J.map_zero]
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      ext x
      change J.toFun ((∑ k ∈ Finset.range M, f k) (J.toFun x) + f M (J.toFun x)) =
        (∑ k ∈ Finset.range M, antiunitaryConj J (f k)) x + antiunitaryConj J (f M) x
      rw [J.map_add, ← ih]; rfl
  have hJ_rsmul (r : ℝ) (A : BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
      BoseFockSpace (OneParticleSpace m hm)) :
      antiunitaryConj J ((r : ℂ) • A) = (r : ℂ) • antiunitaryConj J A := by
    ext x
    change J.toFun ((r : ℂ) • A (J.toFun x)) = (r : ℂ) • J.toFun (A (J.toFun x))
    rw [J.map_smulc, Complex.conj_ofReal]
  have hHL_eq : HL = ((4 / Real.pi : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
      (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((segalUnitaryGroup uL).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((segalUnitaryGroup uL).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm)) := by
    dsimp only [HL]
    rw [hHR_eq, hJ_rsmul, hJ_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hJ_rsmul, hJ_sin]
  have hdiff_eq : (HR - HL) Ω =
      ((4 / Real.pi : ℝ) : ℂ) • ∑ k ∈ Finset.range N,
        (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
          (((-(Complex.I / 2)) : ℂ) •
            (((((segalUnitaryGroup uR).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
              ((segalUnitaryGroup uL).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm) Ω) -
            ((((segalUnitaryGroup uR).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm -
              ((segalUnitaryGroup uL).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm) Ω))) := by
    change HR Ω - HL Ω = _
    rw [hHR_eq, hHL_eq]
    exact clm_fourier_sum_sub_apply ((4 / Real.pi : ℝ) : ℂ)
      (fun k => (((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ)) (-(Complex.I / 2))
      (fun k => ((segalUnitaryGroup uR).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm)
      (fun k => ((segalUnitaryGroup uR).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm)
      (fun k => ((segalUnitaryGroup uL).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm)
      (fun k => ((segalUnitaryGroup uL).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm) N Ω
  change ‖(HR - HL) Ω‖ ≤ _
  rw [hdiff_eq, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hterm_le (k : ℕ) :
      ‖(((2 * (k : ℝ) + 1)⁻¹ : ℝ) : ℂ) •
        (((-(Complex.I / 2)) : ℂ) •
          (((((segalUnitaryGroup uR).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm -
            ((segalUnitaryGroup uL).U ((2 * (k : ℝ) + 1) * Real.pi)).toClm) Ω) -
          ((((segalUnitaryGroup uR).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm -
            ((segalUnitaryGroup uL).U (-((2 * (k : ℝ) + 1) * Real.pi))).toClm) Ω)))‖ ≤
        Real.pi * Real.sqrt (2 * ε) := by
    let ω : ℝ := (2 * (k : ℝ) + 1) * Real.pi
    have hωpos : 0 < ω := by dsimp [ω]; positivity
    have hW (t : ℝ) : ‖(((segalUnitaryGroup uR).U t).toClm -
        ((segalUnitaryGroup uL).U t).toClm) Ω‖ ≤ |t| * Real.sqrt (2 * ε) := by
      have hsq := (norm_segalUnitaryGroup_sub_vacuum huR_uL_im t).trans
        (mul_le_mul_of_nonneg_left hu_diff (sq_nonneg t))
      have hrt := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq_eq_abs] at hrt
      exact hrt
    have hhalf : ‖-(Complex.I / 2)‖ = 1 / 2 := by
      rw [norm_neg, norm_div, Complex.norm_I, show ‖(2 : ℂ)‖ = 2 by norm_num]
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hhalf]
    have htri : ‖((((segalUnitaryGroup uR).U ω).toClm - ((segalUnitaryGroup uL).U ω).toClm) Ω) -
          ((((segalUnitaryGroup uR).U (-ω)).toClm - ((segalUnitaryGroup uL).U (-ω)).toClm) Ω)‖ ≤
        2 * ω * Real.sqrt (2 * ε) := by
      calc _ ≤ ‖(((segalUnitaryGroup uR).U ω).toClm - ((segalUnitaryGroup uL).U ω).toClm) Ω‖ +
            ‖(((segalUnitaryGroup uR).U (-ω)).toClm - ((segalUnitaryGroup uL).U (-ω)).toClm) Ω‖ :=
          norm_sub_le _ _
        _ ≤ |ω| * Real.sqrt (2 * ε) + |-ω| * Real.sqrt (2 * ε) := add_le_add (hW ω) (hW (-ω))
        _ = 2 * ω * Real.sqrt (2 * ε) := by
            rw [abs_neg, abs_of_pos hωpos]; ring
    calc (2 * (k : ℝ) + 1)⁻¹ * ((1 / 2 : ℝ) * _)
        ≤ (2 * (k : ℝ) + 1)⁻¹ * ((1 / 2 : ℝ) * (2 * ω * Real.sqrt (2 * ε))) := by
          gcongr
      _ = Real.pi * Real.sqrt (2 * ε) := by
          dsimp only [ω]
          have hne : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hne]
  calc (4 / Real.pi) * ‖∑ k ∈ Finset.range N, _‖
      ≤ (4 / Real.pi) * ∑ k ∈ Finset.range N, ‖_‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (4 / Real.pi) * ∑ _k ∈ Finset.range N, (Real.pi * Real.sqrt (2 * ε)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hterm_le k) (by positivity)
    _ = 4 * (N : ℝ) * Real.sqrt (2 * ε) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi]

private theorem segalUnitaryGroup_star_mul {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (v : h) (t : ℝ) :
    star ((segalUnitaryGroup v).U t).toClm * ((segalUnitaryGroup v).U t).toClm = 1 := by
  rw [segalUnitaryGroup_star]
  ext x
  exact segalUnitaryGroup_neg v t x

private theorem segalUnitaryGroup_mul_star {h : Type*} [NormedAddCommGroup h]
    [InnerProductSpace ℂ h] [CompleteSpace h] (v : h) (t : ℝ) :
    ((segalUnitaryGroup v).U t).toClm * star ((segalUnitaryGroup v).U t).toClm = 1 := by
  rw [segalUnitaryGroup_star]
  ext x
  change ((segalUnitaryGroup v).U t).toClm (((segalUnitaryGroup v).U (-t)).toClm x) = x
  simpa only [neg_neg] using segalUnitaryGroup_neg v (-t) x

private theorem antiunitaryConj_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H) :
    antiunitaryConj J (1 : H →L[ℂ] H) = 1 := by
  ext x; simp [antiunitaryConj_apply, J.involution]

private theorem antiunitaryConj_neg {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H) (A : H →L[ℂ] H) :
    antiunitaryConj J (-A) = -(antiunitaryConj J A) := by
  ext x
  change J.toFun (-(A (J.toFun x))) = -(J.toFun (A (J.toFun x)))
  exact J.map_neg _

private theorem antiunitaryConj_isSelfAdjointInvolution {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H) {A : H →L[ℂ] H}
    (hA : IsSelfAdjointInvolution A) : IsSelfAdjointInvolution (antiunitaryConj J A) :=
  ⟨by change star (antiunitaryConj J A) = antiunitaryConj J A
      rw [← antiunitaryConj_star, hA.1.star_eq],
   by rw [← antiunitaryConj_mul, hA.2, antiunitaryConj_one]⟩

private theorem antiunitaryConj_unitary_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H) {U : H →L[ℂ] H}
    (hU : star U * U = 1) : star (antiunitaryConj J U) * antiunitaryConj J U = 1 := by
  rw [← antiunitaryConj_star, ← antiunitaryConj_mul, hU, antiunitaryConj_one]

private theorem antiunitaryConj_unitary_right {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H) {U : H →L[ℂ] H}
    (hU : U * star U = 1) : antiunitaryConj J U * star (antiunitaryConj J U) = 1 := by
  rw [← antiunitaryConj_star, ← antiunitaryConj_mul, hU, antiunitaryConj_one]

private theorem antiunitaryConj_anticomm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H) {A B : H →L[ℂ] H}
    (h : A * B = -(B * A)) :
    antiunitaryConj J A * antiunitaryConj J B = -(antiunitaryConj J B * antiunitaryConj J A) := by
  rw [← antiunitaryConj_mul, h, antiunitaryConj_neg, antiunitaryConj_mul]

private theorem norm_sub_le_two_approx_add_diff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {Z H1 Z' H2 : H →L[ℂ] H} {Ω : H} {r s : ℝ}
    (h1 : ‖(Z - H1) Ω‖ ≤ r) (h2 : ‖(Z' - H2) Ω‖ = ‖(Z - H1) Ω‖) (h3 : ‖(H1 - H2) Ω‖ ≤ s) :
    ‖(Z - Z') Ω‖ ≤ 2 * r + s := by
  have hsplit : (Z - Z') Ω = (Z - H1) Ω + (H1 - H2) Ω - (Z' - H2) Ω := by
    change Z Ω - Z' Ω = (Z Ω - H1 Ω) + (H1 Ω - H2 Ω) - (Z' Ω - H2 Ω); abel
  rw [hsplit]
  calc ‖(Z - H1) Ω + (H1 - H2) Ω - (Z' - H2) Ω‖
      ≤ ‖(Z - H1) Ω + (H1 - H2) Ω‖ + ‖(Z' - H2) Ω‖ := norm_sub_le _ _
    _ ≤ (‖(Z - H1) Ω‖ + ‖(H1 - H2) Ω‖) + ‖(Z' - H2) Ω‖ := add_le_add (norm_add_le _ _) le_rfl
    _ = 2 * ‖(Z - H1) Ω‖ + ‖(H1 - H2) Ω‖ := by rw [h2]; ring
    _ ≤ 2 * r + s := by linarith

private theorem antiunitaryConj_norm_sub_fixed {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (J : AntiunitaryInvolution H)
    {A B : H →L[ℂ] H} {Ω : H} (hΩ : J.toFun Ω = Ω) :
    ‖(antiunitaryConj J A - antiunitaryConj J B) Ω‖ = ‖(A - B) Ω‖ := by
  have hsub : (antiunitaryConj J A - antiunitaryConj J B) Ω = J.toFun ((A - B) Ω) := by
    change J.toFun (A (J.toFun Ω)) - J.toFun (B (J.toFun Ω)) = J.toFun (A Ω - B Ω)
    rw [hΩ, J.map_sub]
  rw [hsub, J.norm_map]

private theorem wedge_pseudospin_error_bounds (m : ℝ) (hm : 0 < m)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 2) (N : ℕ) :
    ∃ (ZR UR ZL UL : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) (r s : ℝ),
      ZR ∈ wedgeVN m hm ∧ UR ∈ wedgeVN m hm ∧
      ZL ∈ (wedgeVN m hm).commutant ∧ UL ∈ (wedgeVN m hm).commutant ∧
      IsSelfAdjointInvolution ZR ∧ IsSelfAdjointInvolution ZL ∧
      star UR * UR = 1 ∧ UR * star UR = 1 ∧
      star UL * UL = 1 ∧ UL * star UL = 1 ∧
      ZR * UR = -(UR * ZR) ∧ ZL * UL = -(UL * ZL) ∧
      0 ≤ r ∧ r ^ 2 ≤ 2 * ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 ∧
      0 ≤ s ∧ s ^ 2 ≤ ε / 2 ∧
      ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ ≤ 2 * r + 8 * (N : ℝ) * s ∧
      ‖(UR * UL - 1) (vacuum (OneParticleSpace m hm))‖ ≤ s := by
  obtain ⟨uR, vR, uL, vL, huL_eq, hvL_eq, huR_mem, hvR_mem, _, _,
    huv_im, huR_uL_im, hvR_vL_im, huR_norm_ge, hu_diff, hv_add⟩ :=
    exists_two_mode_squeezed_wedge_pair m hm hε0 hε1
  let Ω := vacuum (OneParticleSpace m hm)
  let J : AntiunitaryInvolution (BoseFockSpace (OneParticleSpace m hm)) := wedgeFockConj m hm
  let ER := stoneSpectralPVMB (stonesEquivB.symm (segalUnitaryGroup uR))
  let ZR := BorelPVM.offDiagOpB ER (fun lam => (squareWave lam : ℂ))
    (Complex.continuous_ofReal.measurable.comp measurable_squareWave) (C := 1)
    (fun lam => by rw [Complex.norm_real, Real.norm_eq_abs, squareWave_abs])
  let UR := ((segalUnitaryGroup vR).U (1 / 2)).toClm
  let ZL := antiunitaryConj J ZR
  let UL := antiunitaryConj J UR
  have hZR_mem : (ZR : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈ wedgeVN m hm :=
    offDiagOpB_mem_wedgeVN_of_group_mem m hm huR_mem _ _ _
  have hUR_mem : (UR : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈ wedgeVN m hm :=
    hvR_mem (1 / 2)
  have hJ_to_comm (A : BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
      BoseFockSpace (OneParticleSpace m hm))
      (hA : (A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈ wedgeVN m hm) :
      (antiunitaryConj J A : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈
        (wedgeVN m hm).commutant := by
    have hhd := bisognano_wichmann_wedge_haag_duality m hm
    change antiunitaryConj (wedgeFockConj m hm) A ∈ ((wedgeVN m hm).commutant : Set _)
    rw [hhd, ← wedgeFockConj_wedgeVN m hm]
    exact ⟨A, hA, rfl⟩
  have hZL_mem : (ZL : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈
      (wedgeVN m hm).commutant := hJ_to_comm ZR hZR_mem
  have hUL_mem : (UL : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm) ∈
      (wedgeVN m hm).commutant := hJ_to_comm UR hUR_mem
  have hZR_inv : IsSelfAdjointInvolution ZR := squareWave_op_involution m hm uR
  have hZL_inv : IsSelfAdjointInvolution ZL := antiunitaryConj_isSelfAdjointInvolution J hZR_inv
  have hUR1 : star UR * UR = 1 := segalUnitaryGroup_star_mul vR (1 / 2)
  have hUR2 : UR * star UR = 1 := segalUnitaryGroup_mul_star vR (1 / 2)
  have hUL1 : star UL * UL = 1 := antiunitaryConj_unitary_left J hUR1
  have hUL2 : UL * star UL = 1 := antiunitaryConj_unitary_right J hUR2
  have hantiR : ZR * UR = -(UR * ZR) := squareWave_conj_weyl m hm huv_im
  have hantiL : ZL * UL = -(UL * ZL) := antiunitaryConj_anticomm J hantiR
  have hUL_eq : UL = ((segalUnitaryGroup vL).U (1 / 2)).toClm := by
    ext x
    change (FockAntiunitary.lift _ (wedgeOneParticleConj m hm))
      (((segalUnitaryGroup vR).U (1 / 2)).toClm
        ((FockAntiunitary.lift _ (wedgeOneParticleConj m hm)) x)) = _
    rw [lift_segalUnitaryGroup]
    change ((segalUnitaryGroup ((wedgeOneParticleConj m hm).toFun vR)).U (-(1 / 2))).toClm
      (J.toFun (J.toFun x)) = _
    rw [J.involution, hvL_eq]
    exact congrArg (fun T : BoseFockSpace (OneParticleSpace m hm) →L[ℂ]
      BoseFockSpace (OneParticleSpace m hm) => T x)
      (segalUnitaryGroup_neg_vec ((wedgeOneParticleConj m hm).toFun vR) (1 / 2)).symm
  let r : ℝ := Real.sqrt (2 * ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2)
  let s : ℝ := Real.sqrt (ε / 2)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hIN0 : 0 ≤ 2 * ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 :=
    mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _)
  have hr2 : r ^ 2 ≤ 2 * ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 :=
    (Real.sq_sqrt hIN0).le
  have hs2 : s ^ 2 ≤ ε / 2 := (Real.sq_sqrt (by positivity)).le
  have hU_err : ‖(UR * UL - 1) Ω‖ ≤ s := by
    rw [hUL_eq]
    have hsq := wedge_U_mul_error m hm hvR_vL_im hv_add
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
  have hZ_approx : ‖(ZR - BorelPVM.offDiagOpB ER (fun lam => (squareWaveApprox N lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
      (norm_squareWaveApprox_le N)) Ω‖ ≤ r := by
    have hsq := wedge_Z_approx_error m hm huR_norm_ge N
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hrt
  have h2s : Real.sqrt (2 * ε) = 2 * s := by
    dsimp only [s]
    have h1 : 2 * ε = 4 * (ε / 2) := by ring
    rw [h1, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by norm_num]
  have hH_err : ‖(BorelPVM.offDiagOpB ER (fun lam => (squareWaveApprox N lam : ℂ))
      (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
      (norm_squareWaveApprox_le N) - antiunitaryConj J (BorelPVM.offDiagOpB ER
        (fun lam => (squareWaveApprox N lam : ℂ))
        (Complex.continuous_ofReal.measurable.comp (continuous_squareWaveApprox N).measurable)
        (norm_squareWaveApprox_le N))) Ω‖ ≤ 8 * (N : ℝ) * s := by
    have h := wedge_H_diff_error m hm huL_eq huR_uL_im hu_diff N
    rw [h2s] at h
    linarith
  have hZ_err : ‖(ZR - ZL) Ω‖ ≤ 2 * r + 8 * (N : ℝ) * s :=
    norm_sub_le_two_approx_add_diff hZ_approx
      (antiunitaryConj_norm_sub_fixed J (wedgeFockConj_vacuum m hm)) hH_err
  exact ⟨ZR, UR, ZL, UL, r, s, hZR_mem, hUR_mem, hZL_mem, hUL_mem, hZR_inv, hZL_inv,
    hUR1, hUR2, hUL1, hUL2, hantiR, hantiL, hr0, hr2, hs0, hs2, hZ_err, hU_err⟩

end WeylPseudospinOperators

section SummersWernerMain

attribute [local instance] segalFockNontrivial scalarFockNontrivial'

theorem summers_werner_maximal_wedge_bell_violation (m : ℝ) (hm : 0 < m)
    {η : ℝ} (hη : 0 < η) :
    ∃ A₁ A₂ B₁ B₂ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      A₁ ∈ wedgeVN m hm ∧ A₂ ∈ wedgeVN m hm ∧
      B₁ ∈ (wedgeVN m hm).commutant ∧ B₂ ∈ (wedgeVN m hm).commutant ∧
      B₁ ∈ leftWedgeVN m hm ∧ B₂ ∈ leftWedgeVN m hm ∧
      IsSelfAdjointInvolution A₁ ∧ IsSelfAdjointInvolution A₂ ∧
      IsSelfAdjointInvolution B₁ ∧ IsSelfAdjointInvolution B₂ ∧
      IsSelfAdjointContraction A₁ ∧ IsSelfAdjointContraction A₂ ∧
      IsSelfAdjointContraction B₁ ∧ IsSelfAdjointContraction B₂ ∧
      2 * Real.sqrt 2 - η <
        (inner ℂ (vacuum (OneParticleSpace m hm))
          (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re ∧
      (inner ℂ (vacuum (OneParticleSpace m hm))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re ≤ 2 * Real.sqrt 2 := by
  let δ : ℝ := min (1 / 4) (η / 32)
  have hδpos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ4 : δ ≤ 1 / 4 := min_le_left _ _
  have hδη : δ ≤ η / 32 := min_le_right _ _
  have hev := tendsto_integral_squareWave_sub_approx_sq.eventually
    (Metric.ball_mem_nhds (0 : ℝ) (by positivity : 0 < δ ^ 2 / 8))
  obtain ⟨N, hN⟩ := hev.exists
  rw [Real.dist_eq, sub_zero] at hN
  have hIN_nonneg : 0 ≤ ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ => sq_nonneg _
  have hIN_lt : ∫ q in (0 : ℝ)..2, (squareWave q - squareWaveApprox N q) ^ 2 < δ ^ 2 / 8 := by
    rwa [abs_of_nonneg hIN_nonneg] at hN
  let ε : ℝ := min (1 / 2) (min (δ ^ 2) (δ ^ 2 / (32 * ((N : ℝ) + 1) ^ 2)))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (sq_pos_of_pos hδpos) (by positivity))
  have hε1 : ε ≤ 1 / 2 := min_le_left _ _
  have hε_d2 : ε ≤ δ ^ 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_N : ε ≤ δ ^ 2 / (32 * ((N : ℝ) + 1) ^ 2) := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ZR, UR, ZL, UL, r, s, hmZR, hmUR, hmZL, hmUL, hZR, hZL,
    hUR1, hUR2, hUL1, hUL2, hantiR, hantiL, hr0, hr2, hs0, hs2, hZ_err, hU_err⟩ :=
    wedge_pseudospin_error_bounds m hm hε0 hε1 N
  have hcomm : ∀ a ∈ (wedgeVN m hm).toStarSubalgebra,
      ∀ b ∈ (wedgeVN m hm).commutant.toStarSubalgebra, Commute a b :=
    fun a ha b hb => VonNeumannAlgebra.mem_commutant_iff.mp hb a ha
  have hlb := pseudospin_chsh_lower_bound hcomm (vacuum_norm (OneParticleSpace m hm))
    hmZR hmUR hmZL hmUL hZR hZL hUR1 hUR2 hUL1 hUL2 hantiR hantiL
  obtain ⟨hmA₁, hmA₂, hmB₁, hmB₂, hA₁, hA₂, hB₁, hB₂, hge⟩ := hlb
  have hhd := bisognano_wichmann_wedge_haag_duality m hm
  have hmB₁L : ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL + pseudospinX ZL UL) ∈ leftWedgeVN m hm :=
    SetLike.mem_coe.mp (hhd ▸ SetLike.mem_coe.mpr hmB₁)
  have hmB₂L : ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL - pseudospinX ZL UL) ∈ leftWedgeVN m hm :=
    SetLike.mem_coe.mp (hhd ▸ SetLike.mem_coe.mpr hmB₂)
  have hterm1 : 2 * r < δ := by nlinarith [hr0, hr2, hIN_lt, hδpos]
  have hterm2 : 8 * (N : ℝ) * s ≤ δ := by
    have hden : 0 < 32 * ((N : ℝ) + 1) ^ 2 := by positivity
    have hmul := (le_div_iff₀ hden).mp hε_N
    have hNle : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) N]
    have hsq : (8 * (N : ℝ) * s) ^ 2 ≤ δ ^ 2 := by nlinarith [hs2, hmul, hNle, hε0]
    nlinarith [hs0, hδpos, Nat.cast_nonneg (α := ℝ) N]
  have hdZ : ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ < 2 * δ := by linarith
  have hdU : ‖(UR * UL - 1) (vacuum (OneParticleSpace m hm))‖ ≤ δ := by
    have hs_le : s ≤ δ := by nlinarith [hs0, hs2, hε_d2, hδpos]
    exact hU_err.trans hs_le
  have hsqrt2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have herr_lt : Real.sqrt 2 * ((3 / 4 : ℝ) * ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ ^ 2 +
      ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ +
      2 * ‖(UR * UL - 1) (vacuum (OneParticleSpace m hm))‖) < η := by
    have hdZ_sq : ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ ^ 2 ≤ 4 * δ ^ 2 := by
      have hle := pow_le_pow_left₀ (norm_nonneg _) hdZ.le 2
      linarith
    have hdZ_sq' : 4 * δ ^ 2 ≤ δ := by nlinarith [hδ4, hδpos]
    have hbr : (3 / 4 : ℝ) * ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ ^ 2 +
        ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ +
        2 * ‖(UR * UL - 1) (vacuum (OneParticleSpace m hm))‖ < 5 * δ := by
      linarith
    have hmul : Real.sqrt 2 * ((3 / 4 : ℝ) * ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ ^ 2 +
        ‖(ZR - ZL) (vacuum (OneParticleSpace m hm))‖ +
        2 * ‖(UR * UL - 1) (vacuum (OneParticleSpace m hm))‖) < 2 * (5 * δ) := by
      nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2), hsqrt2_lt, hbr, hδpos]
    linarith
  have hcA₁ := hA₁.isSelfAdjointContraction
  have hcA₂ := hA₂.isSelfAdjointContraction
  have hcB₁ := hB₁.isSelfAdjointContraction
  have hcB₂ := hB₂.isSelfAdjointContraction
  have hub : (inner ℂ (vacuum (OneParticleSpace m hm))
      (chshOp ZR (pseudospinX ZR UR)
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL + pseudospinX ZL UL))
        (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL - pseudospinX ZL UL))
        (vacuum (OneParticleSpace m hm)))).re ≤ 2 * Real.sqrt 2 := by
    have h1 := algebraicState_chsh_norm_le_two_sqrt_two
      (vectorState (vacuum (OneParticleSpace m hm)) (vacuum_norm _))
      hcA₁.2 hcA₂.2 hcB₁.2 hcB₂.2
    exact (Complex.re_le_norm _).trans h1
  exact ⟨ZR, pseudospinX ZR UR,
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL + pseudospinX ZL UL),
    ((Real.sqrt 2 / 2 : ℝ) : ℂ) • (ZL - pseudospinX ZL UL),
    hmA₁, hmA₂, hmB₁, hmB₂, hmB₁L, hmB₂L,
    hA₁, hA₂, hB₁, hB₂, hcA₁, hcA₂, hcB₁, hcB₂,
    lt_of_lt_of_le (sub_lt_sub_left herr_lt (2 * Real.sqrt 2)) hge, hub⟩

theorem summers_werner_wedge_chsh_strict_violation (m : ℝ) (hm : 0 < m) :
    ∃ A₁ A₂ B₁ B₂ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      A₁ ∈ wedgeVN m hm ∧ A₂ ∈ wedgeVN m hm ∧
      B₁ ∈ (wedgeVN m hm).commutant ∧ B₂ ∈ (wedgeVN m hm).commutant ∧
      B₁ ∈ leftWedgeVN m hm ∧ B₂ ∈ leftWedgeVN m hm ∧
      IsSelfAdjointContraction A₁ ∧ IsSelfAdjointContraction A₂ ∧
      IsSelfAdjointContraction B₁ ∧ IsSelfAdjointContraction B₂ ∧
      2 < (inner ℂ (vacuum (OneParticleSpace m hm))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re ∧
      (inner ℂ (vacuum (OneParticleSpace m hm))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re ≤ 2 * Real.sqrt 2 := by
  have hη : 0 < 2 * Real.sqrt 2 - 2 := by
    have h1 : (1 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  obtain ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, hmB₁L, hmB₂L, _, _, _, _,
    hcA₁, hcA₂, hcB₁, hcB₂, hgt, hub⟩ :=
    summers_werner_maximal_wedge_bell_violation m hm hη
  refine ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, hmB₁L, hmB₂L,
    hcA₁, hcA₂, hcB₁, hcB₂, ?_, hub⟩
  linarith

theorem summers_werner_wedge_bell_supremum_eq_tsirelson (m : ℝ) (hm : 0 < m) :
    sSup {r : ℝ | ∃ A₁ A₂ B₁ B₂ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      A₁ ∈ wedgeVN m hm ∧ A₂ ∈ wedgeVN m hm ∧
      B₁ ∈ (wedgeVN m hm).commutant ∧ B₂ ∈ (wedgeVN m hm).commutant ∧
      IsSelfAdjointContraction A₁ ∧ IsSelfAdjointContraction A₂ ∧
      IsSelfAdjointContraction B₁ ∧ IsSelfAdjointContraction B₂ ∧
      r = (inner ℂ (vacuum (OneParticleSpace m hm))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re} =
      2 * Real.sqrt 2 := by
  let S : Set ℝ := {r : ℝ | ∃ A₁ A₂ B₁ B₂ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm,
      A₁ ∈ wedgeVN m hm ∧ A₂ ∈ wedgeVN m hm ∧
      B₁ ∈ (wedgeVN m hm).commutant ∧ B₂ ∈ (wedgeVN m hm).commutant ∧
      IsSelfAdjointContraction A₁ ∧ IsSelfAdjointContraction A₂ ∧
      IsSelfAdjointContraction B₁ ∧ IsSelfAdjointContraction B₂ ∧
      r = (inner ℂ (vacuum (OneParticleSpace m hm))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re}
  have hne : S.Nonempty := by
    obtain ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, _, _, hcA₁, hcA₂, hcB₁, hcB₂, _, _⟩ :=
      summers_werner_wedge_chsh_strict_violation m hm
    exact ⟨_, A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, hcA₁, hcA₂, hcB₁, hcB₂, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨2 * Real.sqrt 2, ?_⟩
    rintro r ⟨A₁, A₂, B₁, B₂, _, _, _, _, hcA₁, hcA₂, hcB₁, hcB₂, rfl⟩
    exact (Complex.re_le_norm _).trans (algebraicState_chsh_norm_le_two_sqrt_two
      (vectorState (vacuum (OneParticleSpace m hm)) (vacuum_norm _))
      hcA₁.2 hcA₂.2 hcB₁.2 hcB₂.2)
  apply le_antisymm
  · exact csSup_le hne fun r hr => by
      obtain ⟨A₁, A₂, B₁, B₂, _, _, _, _, hcA₁, hcA₂, hcB₁, hcB₂, rfl⟩ := hr
      exact (Complex.re_le_norm _).trans (algebraicState_chsh_norm_le_two_sqrt_two
        (vectorState (vacuum (OneParticleSpace m hm)) (vacuum_norm _))
        hcA₁.2 hcA₂.2 hcB₁.2 hcB₂.2)
  · refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, _, _, _, _, _, _,
      hcA₁, hcA₂, hcB₁, hcB₂, hgt, _⟩ :=
      summers_werner_maximal_wedge_bell_violation m hm hη
    have hmem : (inner ℂ (vacuum (OneParticleSpace m hm))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))).re ∈ S :=
      ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, hcA₁, hcA₂, hcB₁, hcB₂, rfl⟩
    have hle := le_csSup hbdd hmem
    linarith

theorem wedge_vacuum_not_separable (m : ℝ) (hm : 0 < m) :
    ¬ IsSeparableState (wedgeVN m hm).toStarSubalgebra
      (wedgeVN m hm).commutant.toStarSubalgebra
      (vectorState (vacuum (OneParticleSpace m hm)) (vacuum_norm _)) := by
  obtain ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁, hmB₂, _, _, hcA₁, hcA₂, hcB₁, hcB₂, hgt, _⟩ :=
    summers_werner_wedge_chsh_strict_violation m hm
  exact not_isSeparableState_of_chsh_gt_two
    (PhysProof.ModularTheory.BoundedRecovery.vonNeumannAlgebra_isClosed (wedgeVN m hm))
    (PhysProof.ModularTheory.BoundedRecovery.vonNeumannAlgebra_isClosed (wedgeVN m hm).commutant)
    hmA₁ hmA₂ hmB₁ hmB₂ hcA₁ hcA₂ hcB₁ hcB₂ hgt

theorem wedge_single_mode_chsh_le_two (m : ℝ) (hm : 0 < m)
    (f : SchwartzSpace4)
    (hf : Function.support (f : PauliJordan.Position → ℝ) ⊆ WithLp.ofLp ⁻¹' rightRindlerWedge)
    {g₁ g₂ : ℝ → ℝ} (hm₁ : Measurable g₁) (hm₂ : Measurable g₂)
    (hb₁ : ∀ t, |g₁ t| ≤ 1) (hb₂ : ∀ t, |g₂ t| ≤ 1)
    {B₁ B₂ : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm}
    (hmB₁ : B₁ ∈ (wedgeVN m hm).commutant) (hmB₂ : B₂ ∈ (wedgeVN m hm).commutant)
    (hnB₁ : ‖B₁‖ ≤ 1) (hnB₂ : ‖B₂‖ ≤ 1) :
    let E := stoneSpectralPVMB (stonesEquivB.symm
      (segalUnitaryGroup (massShellRestriction m hm f)))
    let A₁ := BorelPVM.offDiagOpB E (fun t => (g₁ t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm₁) (C := 1)
      (fun t => by simpa [Complex.norm_real] using hb₁ t)
    let A₂ := BorelPVM.offDiagOpB E (fun t => (g₂ t : ℂ))
      (Complex.continuous_ofReal.measurable.comp hm₂) (C := 1)
      (fun t => by simpa [Complex.norm_real] using hb₂ t)
    A₁ ∈ wedgeVN m hm ∧ A₂ ∈ wedgeVN m hm ∧
    ‖inner ℂ (vacuum (OneParticleSpace m hm))
      (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace m hm)))‖ ≤ 2 := by
  intro E A₁ A₂
  have hgen (t : ℝ) :
      ((segalUnitaryGroup (massShellRestriction m hm f)).U t).toClm ∈ wedgeVN m hm :=
    le_bicommutantVN _ (FreeScalarLocalAlgebras.generator_mem m hm
      (WithLp.ofLp ⁻¹' rightRindlerWedge) f hf t)
  have hmA₁ : A₁ ∈ wedgeVN m hm := offDiagOpB_mem_wedgeVN_of_group_mem m hm hgen _ _ _
  have hmA₂ : A₂ ∈ wedgeVN m hm := offDiagOpB_mem_wedgeVN_of_group_mem m hm hgen _ _ _
  have hcomm (B : ScalarFockSpace m hm →L[ℂ] ScalarFockSpace m hm)
      (hB : B ∈ (wedgeVN m hm).commutant)
      (g : ℝ → ℂ) (hg : Measurable g) (C : ℝ) (hb : ∀ t, ‖g t‖ ≤ C) :
      Commute (BorelPVM.offDiagOpB E g hg hb) B := by
    have hmem : BorelPVM.offDiagOpB E g hg hb ∈ wedgeVN m hm :=
      offDiagOpB_mem_wedgeVN_of_group_mem m hm hgen g hg hb
    exact VonNeumannAlgebra.mem_commutant_iff.mp hB _ hmem
  exact ⟨hmA₁, hmA₂, vectorState_chsh_le_two_of_single_pvm E hm₁ hm₂ hb₁ hb₂ hnB₁ hnB₂
    (hcomm B₁ hmB₁) (hcomm B₂ hmB₂) (vacuum_norm (OneParticleSpace m hm))⟩

theorem wedge_vacuum_bell_violation_unit_mass_witness :
    (∃ A₁ A₂ B₁ B₂ : ScalarFockSpace 1 one_pos →L[ℂ] ScalarFockSpace 1 one_pos,
      A₁ ∈ wedgeVN 1 one_pos ∧ A₂ ∈ wedgeVN 1 one_pos ∧
      B₁ ∈ leftWedgeVN 1 one_pos ∧ B₂ ∈ leftWedgeVN 1 one_pos ∧
      IsSelfAdjointContraction A₁ ∧ IsSelfAdjointContraction A₂ ∧
      IsSelfAdjointContraction B₁ ∧ IsSelfAdjointContraction B₂ ∧
      2 < (inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace 1 one_pos)))).re ∧
      (inner ℂ (vacuum (OneParticleSpace 1 one_pos))
        (chshOp A₁ A₂ B₁ B₂ (vacuum (OneParticleSpace 1 one_pos)))).re ≤ 2 * Real.sqrt 2) ∧
    ¬ IsSeparableState (wedgeVN 1 one_pos).toStarSubalgebra
      (wedgeVN 1 one_pos).commutant.toStarSubalgebra
      (vectorState (vacuum (OneParticleSpace 1 one_pos)) (vacuum_norm _)) := by
  refine ⟨?_, wedge_vacuum_not_separable 1 one_pos⟩
  obtain ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, _, _, hmB₁L, hmB₂L, hcA₁, hcA₂, hcB₁, hcB₂, hgt, hub⟩ :=
    summers_werner_wedge_chsh_strict_violation 1 one_pos
  exact ⟨A₁, A₂, B₁, B₂, hmA₁, hmA₂, hmB₁L, hmB₂L, hcA₁, hcA₂, hcB₁, hcB₂, hgt, hub⟩

end SummersWernerMain

assert_pure_kernel chshOp
assert_pure_kernel landau_chsh_sq
assert_pure_kernel chshOp_norm_le_two_sqrt_two
assert_pure_kernel chshOp_norm_le_two_of_commute_involutions
assert_pure_kernel AlgebraicStateOn.norm_apply_le_of_isClosed
assert_pure_kernel AlgebraicState.norm_apply_le
assert_pure_kernel algebraicState_chsh_norm_le_two_sqrt_two
assert_pure_kernel product_state_chsh_le_two
assert_pure_kernel convex_separable_state_chsh_le_two
assert_pure_kernel separable_state_chsh_le_two
assert_pure_kernel not_isSeparableState_of_chsh_gt_two
assert_pure_kernel vectorState_chsh_le_two_of_single_pvm
assert_pure_kernel pseudospinX_involution_and_anticomm
assert_pure_kernel pseudospin_chsh_lower_bound
assert_pure_kernel standardModularData_eq_scalar_of_productState
assert_pure_kernel standardModularData_not_productState_of_nonabelian
assert_pure_kernel wedgeVN_nonabelian
assert_pure_kernel wedge_vacuum_not_productState
assert_pure_kernel integral_squareWave_sub_approx_sq
assert_pure_kernel tendsto_integral_squareWave_sub_approx_sq
assert_pure_kernel integral_periodic_gaussianReal_le
assert_pure_kernel exists_unit_boost_band
assert_pure_kernel summers_werner_maximal_wedge_bell_violation
assert_pure_kernel summers_werner_wedge_chsh_strict_violation
assert_pure_kernel summers_werner_wedge_bell_supremum_eq_tsirelson
assert_pure_kernel wedge_vacuum_not_separable
assert_pure_kernel wedge_single_mode_chsh_le_two
assert_pure_kernel wedge_vacuum_bell_violation_unit_mass_witness

assert_statement_coupled landau_chsh_sq [chshOp]
assert_statement_coupled chshOp_norm_le_two_sqrt_two [chshOp]
assert_statement_coupled product_state_chsh_le_two
  [IsProductState, chshOp, IsSelfAdjointContraction]
assert_statement_coupled separable_state_chsh_le_two
  [IsSeparableState, chshOp, IsSelfAdjointContraction]
assert_statement_coupled standardModularData_not_productState_of_nonabelian
  [IsProductState, vectorState]
assert_statement_coupled wedge_vacuum_not_productState [wedgeVN, IsProductState, vectorState]
assert_statement_coupled summers_werner_maximal_wedge_bell_violation
  [wedgeVN, leftWedgeVN, chshOp, IsSelfAdjointInvolution, IsSelfAdjointContraction]
assert_statement_coupled summers_werner_wedge_chsh_strict_violation
  [wedgeVN, leftWedgeVN, chshOp, IsSelfAdjointContraction]
assert_statement_coupled summers_werner_wedge_bell_supremum_eq_tsirelson
  [wedgeVN, chshOp, IsSelfAdjointContraction]
assert_statement_coupled wedge_vacuum_not_separable [wedgeVN, IsSeparableState, vectorState]
assert_statement_coupled wedge_single_mode_chsh_le_two [wedgeVN, chshOp]
assert_statement_coupled wedge_vacuum_bell_violation_unit_mass_witness
  [wedgeVN, leftWedgeVN, chshOp, IsSeparableState]

end

end PhysProof.Physics.QFT.FreeField.VacuumBellViolation
