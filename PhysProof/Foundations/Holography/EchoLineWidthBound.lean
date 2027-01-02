import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Util.AssertNoSorry
import PhysProof.Util.AssertPureKernel
import PhysProof.Foundations.Metatheory.StatementCoupling

/-! Echo Line-Width Bound — Textbook identity equating a periodic Lorentzian comb, the closed-form Poisson kernel, and the exponentially damped cosine echo series, yielding the echo-amplitude lower bound on line width. -/

set_option linter.style.longLine false

namespace PhysProof
namespace Holography
namespace EchoLineWidthBound

noncomputable def lorentzianCombTerm (D G w : ℝ) (n : ℤ) : ℝ :=
  (D / Real.pi) * (G / 2) / ((w - (n : ℝ) * D) ^ 2 + (G / 2) ^ 2)

noncomputable def poissonKernelClosed (D G w : ℝ) : ℝ :=
  Real.sinh (Real.pi * G / D) / (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D))

noncomputable def echoCosineTerm (D G w : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-(Real.pi * G / D)) ^ Int.natAbs k * Real.cos (2 * Real.pi * (k : ℝ) * w / D)

private lemma exp_add_exp_neg_mul_I (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) + Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) =
      2 * (Real.cos θ : ℂ) := by
  apply Complex.ext
  · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re,
      Real.cos_neg, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im]
    ring

private lemma complex_echo_hasSum {α : ℝ} (hα : 0 < α) (θ S : ℝ)
    (hS : S * (Real.cosh α - Real.cos θ) = Real.sinh α) :
    HasSum
      (fun k : ℤ =>
        Complex.exp (((-(α * |(k : ℝ)|) : ℝ) : ℂ)) *
          Complex.exp (((θ * (k : ℝ) : ℝ) : ℂ) * Complex.I))
      (S : ℂ) := by
  let q : ℝ := Real.exp (-α)
  let z : ℂ := (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  let z' : ℂ := (q : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)
  have hq_pos : 0 < q := Real.exp_pos (-α)
  have hq_lt1 : q < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα)
  have hz_norm : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hq_lt1
  have hz'_norm : ‖z'‖ < 1 := by
    simp only [z', norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq_pos,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hq_lt1
  have h1z_ne : (1 : ℂ) - z ≠ 0 := by
    intro h
    have heq : z = 1 := by linear_combination -h
    rw [heq, norm_one] at hz_norm
    exact lt_irrefl _ hz_norm
  have h1z'_ne : (1 : ℂ) - z' ≠ 0 := by
    intro h
    have heq : z' = 1 := by linear_combination -h
    rw [heq, norm_one] at hz'_norm
    exact lt_irrefl _ hz'_norm
  have hnat : HasSum
      (fun n : ℕ =>
        Complex.exp (((-(α * |((n : ℤ) : ℝ)|) : ℝ) : ℂ)) *
          Complex.exp (((θ * ((n : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))
      (1 - z)⁻¹ := by
    have hgeom := hasSum_geometric_of_norm_lt_one hz_norm
    refine hgeom.congr_fun fun n => ?_
    simp only [z, mul_pow, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    congr 1
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_exp]
      congr 1
      rw [← Real.exp_natCast_mul]
      congr 1
      ring
    · rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
  have hneg : HasSum
      (fun n : ℕ =>
        Complex.exp (((-(α * |((-(n + 1 : ℕ) : ℤ) : ℝ)|) : ℝ) : ℂ)) *
          Complex.exp (((θ * ((-(n + 1 : ℕ) : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I))
      (z' * (1 - z')⁻¹) := by
    have hgeom := (hasSum_geometric_of_norm_lt_one hz'_norm).mul_left z'
    refine hgeom.congr_fun fun n => ?_
    have hpow : z' * z' ^ n = z' ^ (n + 1) := by rw [pow_succ']
    rw [hpow]
    simp only [z', mul_pow, Int.cast_neg, Int.cast_natCast, abs_neg,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (n + 1))]
    congr 1
    · rw [← Complex.ofReal_pow, ← Complex.ofReal_exp]
      congr 1
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    · rw [← Complex.exp_natCast_mul]
      congr 1
      push_cast
      ring
  have hsum : HasSum
      (fun k : ℤ =>
        Complex.exp (((-(α * |(k : ℝ)|) : ℝ) : ℂ)) *
          Complex.exp (((θ * (k : ℝ) : ℝ) : ℂ) * Complex.I))
      ((1 - z)⁻¹ + z' * (1 - z')⁻¹) := by
    exact HasSum.of_nat_of_neg_add_one hnat (by simpa [Nat.cast_add, Nat.cast_one] using hneg)
  have hval : (1 - z)⁻¹ + z' * (1 - z')⁻¹ = (S : ℂ) := by
    have hdenom_pos : 0 < Real.cosh α - Real.cos θ := by
      have hcosh : 1 < Real.cosh α := Real.one_lt_cosh.mpr hα.ne'
      have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
      linarith
    have hzz' : z * z' = ((q ^ 2 : ℝ) : ℂ) := by
      simp only [z, z']
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [← Complex.exp_add]
        have hzero : (θ : ℂ) * Complex.I + ((-θ : ℝ) : ℂ) * Complex.I = 0 := by
          push_cast; ring
        rw [hzero, Complex.exp_zero]
      calc ((q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) *
            ((q : ℂ) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I))
          = ((q : ℂ) * (q : ℂ)) *
              (Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (((-θ : ℝ) : ℂ) * Complex.I)) := by ring
        _ = ((q ^ 2 : ℝ) : ℂ) := by rw [hexp, mul_one]; push_cast; ring
    have hz_add : z + z' = ((2 * q * Real.cos θ : ℝ) : ℂ) := by
      simp only [z, z']
      rw [← mul_add, exp_add_exp_neg_mul_I]
      push_cast
      ring
    have hq_inv : Real.exp α * q = 1 := by
      simp only [q, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hsinh_mul : 2 * q * Real.sinh α = 1 - q ^ 2 := by
      rw [Real.sinh_eq]
      have h1 : 2 * q * ((Real.exp α - Real.exp (-α)) / 2) = Real.exp α * q - q ^ 2 := by
        simp only [q]; ring
      rw [h1, hq_inv]
    have hcosh_mul : 2 * q * (Real.cosh α - Real.cos θ) = 1 - 2 * q * Real.cos θ + q ^ 2 := by
      rw [Real.cosh_eq]
      have h1 : 2 * q * ((Real.exp α + Real.exp (-α)) / 2 - Real.cos θ) =
          Real.exp α * q + q ^ 2 - 2 * q * Real.cos θ := by
        simp only [q]; ring
      rw [h1, hq_inv]
      ring
    have hden_eq : (1 - z) * (1 - z') = (((2 * q * (Real.cosh α - Real.cos θ) : ℝ) : ℂ)) := by
      have hexp : (1 - z) * (1 - z') = 1 - (z + z') + z * z' := by ring
      rw [hexp, hz_add, hzz', hcosh_mul]
      push_cast
      ring
    have hnum_eq : (1 - z') + z' * (1 - z) = (((2 * q * Real.sinh α : ℝ) : ℂ)) := by
      have hexp : (1 - z') + z' * (1 - z) = 1 - z * z' := by ring
      rw [hexp, hzz', hsinh_mul]
      push_cast
      ring
    have hden_c : (((2 * q * (Real.cosh α - Real.cos θ) : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast (mul_pos (mul_pos two_pos hq_pos) hdenom_pos).ne'
    have hlhs : (1 - z)⁻¹ + z' * (1 - z')⁻¹ = ((1 - z') + z' * (1 - z)) / ((1 - z) * (1 - z')) := by
      field_simp [h1z_ne, h1z'_ne]
    have hS_c : (S : ℂ) * ((Real.cosh α - Real.cos θ : ℝ) : ℂ) = (Real.sinh α : ℂ) := by
      exact_mod_cast hS
    rw [hlhs, hnum_eq, hden_eq, div_eq_iff hden_c]
    push_cast at hS_c ⊢
    linear_combination -((2 : ℂ) * (q : ℂ)) * hS_c
  rw [hval] at hsum
  exact hsum

private lemma fourier_damped_exp_mul {α : ℝ} (hα : 0 < α) (θ : ℝ) (n : ℤ) :
    FourierTransform.fourier
      (fun t : ℝ =>
        Complex.exp (((-(α * |t|) : ℝ) : ℂ)) *
          Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I))
      (n : ℝ) *
      (((α ^ 2 + (θ - 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) =
    ((2 * α : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let β : ℝ := θ - 2 * Real.pi * (n : ℝ)
  let aPos : ℂ := -((α : ℂ)) + (β : ℂ) * Complex.I
  let aNeg : ℂ := (α : ℂ) + (β : ℂ) * Complex.I
  let F : ℝ → ℂ := fun t =>
    Complex.exp (((-2 * Real.pi * t * (n : ℝ) : ℝ) : ℂ) * Complex.I) •
      (Complex.exp (((-(α * |t|) : ℝ) : ℂ)) *
        Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I))
  have haPos : aPos.re < 0 := by
    simp [aPos]
    linarith
  have haNeg : 0 < aNeg.re := by
    simp [aNeg]
    linarith
  have haPos_ne : aPos ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [aPos] at this
    linarith
  have haNeg_ne : aNeg ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [aNeg] at this
    linarith
  have hEqIoi : Set.EqOn (fun t : ℝ => Complex.exp (aPos * (t : ℂ))) F (Set.Ioi (0 : ℝ)) := by
    intro t ht
    have htpos : 0 < t := ht
    simp only [F, smul_eq_mul, abs_of_pos htpos]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [aPos, β]
    push_cast
    ring
  have hEqIic : Set.EqOn (fun t : ℝ => Complex.exp (aNeg * (t : ℂ))) F (Set.Iic (0 : ℝ)) := by
    intro t ht
    have htle : t ≤ 0 := ht
    simp only [F, smul_eq_mul, abs_of_nonpos htle]
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [aNeg, β]
    push_cast
    ring
  have hIntIic : MeasureTheory.IntegrableOn F (Set.Iic (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Iic haNeg 0).congr_fun hEqIic measurableSet_Iic
  have hIntIoi : MeasureTheory.IntegrableOn F (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_complex_Ioi haPos 0).congr_fun hEqIoi measurableSet_Ioi
  have hsplit : (∫ t : ℝ, F t) =
      (∫ t in Set.Iic (0 : ℝ), F t) + (∫ t in Set.Ioi (0 : ℝ), F t) := by
    rw [← MeasureTheory.setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      MeasureTheory.setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hIntIic hIntIoi]
  have hIic_val : (∫ t in Set.Iic (0 : ℝ), F t) = 1 / aNeg := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic hEqIic.symm,
      integral_exp_mul_complex_Iic haNeg 0]
    simp
  have hIoi_val : (∫ t in Set.Ioi (0 : ℝ), F t) = -1 / aPos := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hEqIoi.symm,
      integral_exp_mul_complex_Ioi haPos 0]
    simp
  change (∫ t : ℝ, F t) * (((α ^ 2 + β ^ 2 : ℝ) : ℂ)) = ((2 * α : ℝ) : ℂ)
  rw [hsplit, hIic_val, hIoi_val]
  have hprod : aNeg * (-aPos) = (((α ^ 2 + β ^ 2 : ℝ) : ℂ)) := by
    simp only [aNeg, aPos]
    push_cast
    linear_combination -(β : ℂ) ^ 2 * Complex.I_sq
  have hsum_ab : (-aPos) + aNeg = ((2 * α : ℝ) : ℂ) := by
    simp only [aNeg, aPos]
    push_cast
    ring
  rw [← hprod, ← hsum_ab]
  field_simp [haNeg_ne, haPos_ne]
  ring

private lemma sinh_two_mul_and_cosh_identities (x : ℝ) :
    Real.sinh (2 * x) = 2 * Real.sinh x * Real.cosh x ∧
    Real.cosh (2 * x) - 1 = 2 * Real.sinh x ^ 2 ∧
    Real.cosh (2 * x) + 1 = 2 * Real.cosh x ^ 2 := by
  have h1 : Real.exp (2 * x) = Real.exp x * Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  have h3 : Real.exp x * Real.exp (-x) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, h1, h2]
    ring
  · rw [Real.cosh_eq, Real.sinh_eq, h1, h2]
    linear_combination h3
  · rw [Real.cosh_eq, Real.cosh_eq, h1, h2]
    linear_combination -h3

theorem poisson_kernel_denom_pos {D G : ℝ} (hD : D ≠ 0) (hG : G ≠ 0) (w : ℝ) :
    0 < Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D) := by
  have hne : Real.pi * G / D ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hG) hD
  have hcosh : 1 < Real.cosh (Real.pi * G / D) := Real.one_lt_cosh.mpr hne
  have hcos : Real.cos (2 * Real.pi * w / D) ≤ 1 := Real.cos_le_one _
  linarith

theorem lorentzian_comb_hasSum_poisson_kernel {D G : ℝ} (hD : 0 < D) (hG : 0 < G) (w : ℝ) :
    0 < Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D) ∧
    0 < Real.sinh (Real.pi * G / D) /
      (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D)) ∧
    HasSum (fun n : ℤ => (D / Real.pi) * (G / 2) / ((w - (n : ℝ) * D) ^ 2 + (G / 2) ^ 2))
      (Real.sinh (Real.pi * G / D) /
        (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D))) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdenom : 0 < Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D) :=
    poisson_kernel_denom_pos hD.ne' hG.ne' w
  have hα : 0 < Real.pi * G / D := by positivity
  have hsinh_pos : 0 < Real.sinh (Real.pi * G / D) := Real.sinh_pos_iff.mpr hα
  have hkernel_pos : 0 < Real.sinh (Real.pi * G / D) /
      (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D)) :=
    div_pos hsinh_pos hdenom
  let α : ℝ := Real.pi * G / D
  let θ : ℝ := 2 * Real.pi * w / D
  let g : ℝ → ℂ := fun t =>
    Complex.exp (((-(α * |t|) : ℝ) : ℂ)) * Complex.exp (((θ * t : ℝ) : ℂ) * Complex.I)
  have hc : Continuous g := by
    refine Continuous.mul ?_ ?_
    · exact Complex.continuous_exp.comp
        (Complex.continuous_ofReal.comp ((continuous_const.mul continuous_abs).neg))
    · exact Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hf : Asymptotics.IsBigO (Filter.cocompact ℝ) g (fun t : ℝ => |t| ^ (-(2 : ℝ))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨4 / α ^ 2, ?_⟩
    have hge1 : ∀ᶠ t : ℝ in Filter.cocompact ℝ, (1 : ℝ) ≤ |t| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
      refine ⟨?_, ?_⟩
      · filter_upwards [Filter.eventually_le_atBot (-1 : ℝ)] with t ht
        have : 1 ≤ -t := by linarith
        simpa [abs_of_nonpos (by linarith : t ≤ 0)] using this
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
        simpa [abs_of_nonneg (by linarith : 0 ≤ t)] using ht
    filter_upwards [hge1] with t ht
    have htpos : 0 < |t| := by linarith
    have hgnorm : ‖g t‖ = Real.exp (-(α * |t|)) := by
      simp only [g, norm_mul, Complex.norm_exp_ofReal, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrpow : ‖|t| ^ (-(2 : ℝ))‖ = (|t| ^ 2)⁻¹ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        Real.rpow_neg (abs_nonneg t), Real.rpow_two]
    rw [hgnorm, hrpow]
    have hs_pos : 0 < α * |t| := mul_pos hα htpos
    have hexp_half : α * |t| / 2 ≤ Real.exp (α * |t| / 2) := by
      linarith [Real.add_one_le_exp (α * |t| / 2)]
    have hexp_sq : (α * |t| / 2) ^ 2 ≤ Real.exp (α * |t|) := by
      have hsq : (α * |t| / 2) ^ 2 ≤ (Real.exp (α * |t| / 2)) ^ 2 := by
        nlinarith [Real.exp_pos (α * |t| / 2)]
      have h2 : (Real.exp (α * |t| / 2)) ^ 2 = Real.exp (α * |t|) := by
        rw [sq, ← Real.exp_add]
        congr 1
        ring
      linarith
    have hden_pos : 0 < (α * |t| / 2) ^ 2 := by positivity
    have hinv : Real.exp (-(α * |t|)) ≤ ((α * |t| / 2) ^ 2)⁻¹ := by
      rw [le_inv_comm₀ (Real.exp_pos _) hden_pos]
      have : (Real.exp (-(α * |t|)))⁻¹ = Real.exp (α * |t|) := by
        rw [Real.exp_neg, inv_inv]
      rw [this]
      exact hexp_sq
    have heq_rhs : ((α * |t| / 2) ^ 2)⁻¹ = 4 / α ^ 2 * (|t| ^ 2)⁻¹ := by
      field_simp [hα.ne', htpos.ne']
      ring
    rw [heq_rhs] at hinv
    exact hinv
  have hFg : ∀ n : ℤ, FourierTransform.fourier g (n : ℝ) = ((lorentzianCombTerm D G w n : ℝ) : ℂ) := by
    intro n
    have hmul := fourier_damped_exp_mul hα θ n
    have hden_pos : 0 < α ^ 2 + (θ - 2 * Real.pi * (n : ℝ)) ^ 2 := by positivity
    have hden_c : (((α ^ 2 + (θ - 2 * Real.pi * (n : ℝ)) ^ 2 : ℝ) : ℂ)) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have hdiv : FourierTransform.fourier g (n : ℝ) =
        (((2 * α / (α ^ 2 + (θ - 2 * Real.pi * (n : ℝ)) ^ 2) : ℝ) : ℂ)) := by
      rw [Complex.ofReal_div]
      exact (eq_div_iff hden_c).mpr hmul
    rw [hdiv]
    congr 1
    unfold lorentzianCombTerm
    have hLden_pos : 0 < (w - (n : ℝ) * D) ^ 2 + (G / 2) ^ 2 := by positivity
    simp only [α, θ] at hden_pos ⊢
    field_simp [hD.ne', hpi.ne', hLden_pos.ne', hden_pos.ne']
    ring
  have hL_summable : Summable (lorentzianCombTerm D G w) := by
    let C : ℝ := 2 * G / (Real.pi * D)
    have hbase : Summable (fun n : ℤ => C * |(n : ℝ)| ^ (-(2 : ℝ))) :=
      (Real.summable_abs_int_rpow one_lt_two).mul_left C
    refine hbase.of_norm_bounded_eventually ?_
    let M : ℝ := 2 * |w| / D + 1
    have hM_cocompact : ∀ᶠ x : ℝ in Filter.cocompact ℝ, M ≤ |x| := by
      rw [cocompact_eq_atBot_atTop, Filter.eventually_sup]
      refine ⟨?_, ?_⟩
      · filter_upwards [Filter.eventually_le_atBot (-M)] with x hx
        have hM_pos : 0 < M := by positivity
        have hxle : x ≤ 0 := by linarith
        rw [abs_of_nonpos hxle]
        linarith
      · filter_upwards [Filter.eventually_ge_atTop M] with x hx
        have hM_pos : 0 < M := by positivity
        rw [abs_of_nonneg (by linarith : 0 ≤ x)]
        exact hx
    filter_upwards [Int.tendsto_coe_cofinite.eventually hM_cocompact] with n hn
    have hn_pos : 0 < |(n : ℝ)| := by
      have : 0 < M := by positivity
      linarith
    have hw_le : |w| ≤ (1 / 2) * |(n : ℝ)| * D := by
      have h1 : 2 * |w| / D ≤ |(n : ℝ)| := by linarith
      have h2 : 2 * |w| ≤ |(n : ℝ)| * D := (div_le_iff₀ hD).mp h1
      linarith
    have hsub_ge : (1 / 2) * |(n : ℝ)| * D ≤ |w - (n : ℝ) * D| := by
      have htri : |(n : ℝ) * D| - |w| ≤ |(n : ℝ) * D - w| := abs_sub_abs_le_abs_sub ((n : ℝ) * D) w
      rw [abs_mul, abs_of_pos hD, abs_sub_comm] at htri
      linarith
    have hden_ge : (1 / 4) * D ^ 2 * |(n : ℝ)| ^ 2 ≤ (w - (n : ℝ) * D) ^ 2 + (G / 2) ^ 2 := by
      have hsq : ((1 / 2) * |(n : ℝ)| * D) ^ 2 ≤ |w - (n : ℝ) * D| ^ 2 := by
        nlinarith [mul_pos hn_pos hD]
      rw [sq_abs] at hsq
      nlinarith [sq_nonneg (G / 2)]
    have hterm_nonneg : 0 ≤ lorentzianCombTerm D G w n := by
      unfold lorentzianCombTerm
      positivity
    rw [Real.norm_of_nonneg hterm_nonneg]
    unfold lorentzianCombTerm
    have hnum_pos : 0 < (D / Real.pi) * (G / 2) := by positivity
    have hden_lo_pos : 0 < (1 / 4) * D ^ 2 * |(n : ℝ)| ^ 2 := by positivity
    have hdiv_le : (D / Real.pi) * (G / 2) / ((w - (n : ℝ) * D) ^ 2 + (G / 2) ^ 2) ≤
        (D / Real.pi) * (G / 2) / ((1 / 4) * D ^ 2 * |(n : ℝ)| ^ 2) :=
      div_le_div_of_nonneg_left hnum_pos.le hden_lo_pos hden_ge
    have hrhs_eq : (D / Real.pi) * (G / 2) / ((1 / 4) * D ^ 2 * |(n : ℝ)| ^ 2) =
        C * |(n : ℝ)| ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (abs_nonneg (n : ℝ)), Real.rpow_two]
      simp only [C]
      field_simp [hD.ne', hpi.ne', hn_pos.ne']
      ring
    linarith
  have hFf : Summable (fun n : ℤ => FourierTransform.fourier g (n : ℝ)) := by
    have h1 : Summable (fun n : ℤ => ((lorentzianCombTerm D G w n : ℝ) : ℂ)) :=
      (Complex.ofRealCLM.hasSum hL_summable.hasSum).summable
    exact h1.congr fun n => (hFg n).symm
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc one_lt_two hf hFf 0
  have hlhs_eq : (∑' k : ℤ, g (0 + (k : ℝ))) =
      (((Real.sinh (Real.pi * G / D) /
        (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D)) : ℝ) : ℂ)) := by
    simp only [zero_add]
    exact (complex_echo_hasSum hα θ _ (div_mul_cancel₀ _ hdenom.ne')).tsum_eq
  have hrhs_eq : (∑' n : ℤ, FourierTransform.fourier g (n : ℝ) * AddCircle.fourier n ((0 : ℝ) : UnitAddCircle)) =
      (((∑' n : ℤ, lorentzianCombTerm D G w n : ℝ) : ℂ)) := by
    rw [Complex.ofReal_tsum]
    congr 1
    ext n
    rw [hFg n, AddCircle.fourier_coe_apply]
    simp
  have htsum_eq : (∑' n : ℤ, lorentzianCombTerm D G w n) =
      Real.sinh (Real.pi * G / D) /
        (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D)) := by
    apply Complex.ofReal_injective
    rw [← hrhs_eq, ← hpois, hlhs_eq]
  refine ⟨hdenom, hkernel_pos, ?_⟩
  have hhas := hL_summable.hasSum
  rw [htsum_eq] at hhas
  exact hhas

theorem echo_cosine_series_hasSum_poisson_kernel {D G : ℝ} (hD : 0 < D) (hG : 0 < G) (w : ℝ) :
    0 < Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D) ∧
    HasSum
      (fun k : ℤ =>
        Real.exp (-(Real.pi * G / D)) ^ Int.natAbs k * Real.cos (2 * Real.pi * (k : ℝ) * w / D))
      (Real.sinh (Real.pi * G / D) /
        (Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D))) := by
  have hdenom : 0 < Real.cosh (Real.pi * G / D) - Real.cos (2 * Real.pi * w / D) :=
    poisson_kernel_denom_pos hD.ne' hG.ne' w
  have hα : 0 < Real.pi * G / D := by
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hcsum := complex_echo_hasSum hα (2 * Real.pi * w / D) _ (div_mul_cancel₀ _ hdenom.ne')
  have hre := Complex.hasSum_re hcsum
  refine ⟨hdenom, ?_⟩
  rw [Complex.ofReal_re] at hre
  refine hre.congr_fun fun k => ?_
  rw [← Complex.ofReal_exp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  congr 1
  · rw [← Real.exp_natCast_mul]
    congr 1
    have habs : |(k : ℝ)| = (Int.natAbs k : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    rw [habs]
    ring
  · congr 1
    ring

theorem lorentzian_comb_tsum_eq_echo_cosine_tsum {D G : ℝ} (hD : 0 < D) (hG : 0 < G) (w : ℝ) :
    Summable (lorentzianCombTerm D G w) ∧
    Summable (echoCosineTerm D G w) ∧
    (∑' n : ℤ, lorentzianCombTerm D G w n) = (∑' k : ℤ, echoCosineTerm D G w k) := by
  have hL : HasSum (lorentzianCombTerm D G w) (poissonKernelClosed D G w) :=
    (lorentzian_comb_hasSum_poisson_kernel hD hG w).2.2
  have hE : HasSum (echoCosineTerm D G w) (poissonKernelClosed D G w) :=
    (echo_cosine_series_hasSum_poisson_kernel hD hG w).2
  exact ⟨hL.summable, hE.summable, by rw [hL.tsum_eq, hE.tsum_eq]⟩

theorem echo_amplitude_le_iff_width_ge {D G r : ℝ} (hD : 0 < D) (hr0 : 0 < r) :
    (Real.exp (-(Real.pi * G / D)) ≤ r ↔ (D / Real.pi) * Real.log (1 / r) ≤ G) ∧
    (Real.exp (-(Real.pi * G / D)) = r ↔ (D / Real.pi) * Real.log (1 / r) = G) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hDpi : 0 < D / Real.pi := div_pos hD hpi
  have hlog_inv : Real.log (1 / r) = -Real.log r := by
    rw [one_div, Real.log_inv]
  constructor
  · rw [← Real.log_le_log_iff (Real.exp_pos _) hr0, Real.log_exp, hlog_inv]
    constructor
    · intro h
      have h1 : -Real.log r ≤ Real.pi * G / D := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hDpi.le
      have h3 : D / Real.pi * (Real.pi * G / D) = G := by
        field_simp [hD.ne', hpi.ne']
      linarith
    · intro h
      have h1 : Real.pi / D * ((D / Real.pi) * (-Real.log r)) ≤ Real.pi / D * G :=
        mul_le_mul_of_nonneg_left h (div_pos hpi hD).le
      have h2 : Real.pi / D * (D / Real.pi * -Real.log r) = -Real.log r := by
        field_simp [hD.ne', hpi.ne']
      have h3 : Real.pi / D * G = Real.pi * G / D := by ring
      linarith
  · constructor
    · intro h
      have hlog : -(Real.pi * G / D) = Real.log r := by
        have := congrArg Real.log h
        simpa [Real.log_exp] using this
      rw [hlog_inv, ← hlog]
      field_simp [hD.ne', hpi.ne']
    · intro h
      rw [hlog_inv] at h
      have harg : -(Real.pi * G / D) = Real.log r := by
        rw [← h]
        field_simp [hD.ne', hpi.ne']
      rw [harg, Real.exp_log hr0]

theorem echo_upper_limit_forces_positive_width {D G r : ℝ}
    (hD : 0 < D) (hr1 : r < 1)
    (hamp : Real.exp (-(Real.pi * G / D)) ≤ r) :
    0 < (D / Real.pi) * Real.log (1 / r) ∧
    (D / Real.pi) * Real.log (1 / r) ≤ G ∧
    0 < G := by
  have hr0 : 0 < r := lt_of_lt_of_le (Real.exp_pos _) hamp
  have h1r : 1 < 1 / r := (one_lt_div hr0).mpr hr1
  have hlog : 0 < Real.log (1 / r) := Real.log_pos h1r
  have hDpi : 0 < D / Real.pi := div_pos hD Real.pi_pos
  have hpos : 0 < (D / Real.pi) * Real.log (1 / r) := mul_pos hDpi hlog
  have hle : (D / Real.pi) * Real.log (1 / r) ≤ G :=
    (echo_amplitude_le_iff_width_ge hD hr0).1.mp hamp
  exact ⟨hpos, hle, lt_of_lt_of_le hpos hle⟩

theorem poisson_kernel_sharp_bounds_and_peak {D G : ℝ} (hD : 0 < D) (hG : 0 < G) (w : ℝ) :
    0 < Real.sinh (Real.pi * G / (2 * D)) ∧
    Real.sinh (Real.pi * G / (2 * D)) / Real.cosh (Real.pi * G / (2 * D)) ≤
      poissonKernelClosed D G w ∧
    poissonKernelClosed D G w ≤
      Real.cosh (Real.pi * G / (2 * D)) / Real.sinh (Real.pi * G / (2 * D)) ∧
    poissonKernelClosed D G 0 =
      Real.cosh (Real.pi * G / (2 * D)) / Real.sinh (Real.pi * G / (2 * D)) ∧
    poissonKernelClosed D G (D / 2) =
      Real.sinh (Real.pi * G / (2 * D)) / Real.cosh (Real.pi * G / (2 * D)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let x : ℝ := Real.pi * G / (2 * D)
  have hx : 0 < x := by positivity
  have h2x : Real.pi * G / D = 2 * x := by
    simp only [x]
    field_simp [hD.ne']
  have hsinh_pos : 0 < Real.sinh x := Real.sinh_pos_iff.mpr hx
  have hcosh_pos : 0 < Real.cosh x := Real.cosh_pos x
  have hids := sinh_two_mul_and_cosh_identities x
  have hsinh2_pos : 0 < Real.sinh (2 * x) := Real.sinh_pos_iff.mpr (by linarith)
  have hlo_den_pos : 0 < Real.cosh (2 * x) - 1 := by linarith [sq_pos_of_pos hsinh_pos]
  have hhi_den_pos : 0 < Real.cosh (2 * x) + 1 := by linarith [sq_pos_of_pos hcosh_pos]
  have hcos_le : Real.cos (2 * Real.pi * w / D) ≤ 1 := Real.cos_le_one _
  have hcos_ge : -1 ≤ Real.cos (2 * Real.pi * w / D) := Real.neg_one_le_cos _
  have hden_ge : Real.cosh (2 * x) - 1 ≤ Real.cosh (2 * x) - Real.cos (2 * Real.pi * w / D) := by
    linarith
  have hden_le : Real.cosh (2 * x) - Real.cos (2 * Real.pi * w / D) ≤ Real.cosh (2 * x) + 1 := by
    linarith
  have hden_pos : 0 < Real.cosh (2 * x) - Real.cos (2 * Real.pi * w / D) := by linarith
  have hmin_eq : Real.sinh (2 * x) / (Real.cosh (2 * x) + 1) = Real.sinh x / Real.cosh x := by
    rw [hids.1, hids.2.2]
    field_simp [hcosh_pos.ne']
  have hmax_eq : Real.sinh (2 * x) / (Real.cosh (2 * x) - 1) = Real.cosh x / Real.sinh x := by
    rw [hids.1, hids.2.1]
    field_simp [hsinh_pos.ne']
  refine ⟨hsinh_pos, ?_, ?_, ?_, ?_⟩
  · unfold poissonKernelClosed
    rw [h2x, ← hmin_eq]
    exact div_le_div_of_nonneg_left hsinh2_pos.le hden_pos hden_le
  · unfold poissonKernelClosed
    rw [h2x, ← hmax_eq]
    exact div_le_div_of_nonneg_left hsinh2_pos.le hlo_den_pos hden_ge
  · unfold poissonKernelClosed
    rw [h2x]
    have h0 : 2 * Real.pi * 0 / D = 0 := by ring
    rw [h0, Real.cos_zero, hmax_eq]
  · unfold poissonKernelClosed
    rw [h2x]
    have hhalf : 2 * Real.pi * (D / 2) / D = Real.pi := by
      field_simp [hD.ne']
    rw [hhalf, Real.cos_pi, sub_neg_eq_add, hmin_eq]

theorem echo_line_width_witness_and_divergence_controls :
    0 < Real.sinh (Real.pi / 2) ∧
    HasSum (lorentzianCombTerm 1 1 0) (Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2)) ∧
    HasSum (echoCosineTerm 1 1 0) (Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2)) ∧
    (let G : ℝ := (2 / Real.pi) * Real.log 2
     0 < G ∧ Real.exp (-(Real.pi * G / 2)) = 1 / 2) ∧
    ¬ Summable (echoCosineTerm 1 0 0) ∧
    ¬ Summable (echoCosineTerm 1 (-1) 0) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpeak := poisson_kernel_sharp_bounds_and_peak (D := 1) (G := 1) one_pos one_pos 0
  have harg : Real.pi * 1 / (2 * 1) = Real.pi / 2 := by ring
  have hpeak0 : poissonKernelClosed 1 1 0 = Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2) := by
    simpa [harg] using hpeak.2.2.2.1
  have hL : HasSum (lorentzianCombTerm 1 1 0) (Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2)) := by
    rw [← hpeak0]
    exact (lorentzian_comb_hasSum_poisson_kernel one_pos one_pos 0).2.2
  have hE : HasSum (echoCosineTerm 1 1 0) (Real.cosh (Real.pi / 2) / Real.sinh (Real.pi / 2)) := by
    rw [← hpeak0]
    exact (echo_cosine_series_hasSum_poisson_kernel one_pos one_pos 0).2
  refine ⟨Real.sinh_pos_iff.mpr (by positivity), hL, hE, ?_, ?_, ?_⟩
  · dsimp only
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨by positivity, ?_⟩
    have hexp_arg : -(Real.pi * ((2 / Real.pi) * Real.log 2) / 2) = -Real.log 2 := by
      field_simp [hpi.ne']
    rw [hexp_arg, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    norm_num
  · intro hs
    have hnat : Summable (fun n : ℕ => echoCosineTerm 1 0 0 (n : ℤ)) :=
      hs.comp_injective Nat.cast_injective
    have hconst : (fun n : ℕ => echoCosineTerm 1 0 0 (n : ℤ)) = fun _ => (1 : ℝ) := by
      ext n
      unfold echoCosineTerm
      simp
    rw [hconst] at hnat
    have ht0 : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 0) :=
      hnat.tendsto_atTop_zero
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds ht0
    norm_num at h10
  · intro hs
    have hnat : Summable (fun n : ℕ => echoCosineTerm 1 (-1) 0 (n : ℤ)) :=
      hs.comp_injective Nat.cast_injective
    have ht0 : Filter.Tendsto (fun n : ℕ => echoCosineTerm 1 (-1) 0 (n : ℤ)) Filter.atTop (nhds 0) :=
      hnat.tendsto_atTop_zero
    have hge1 : ∀ n : ℕ, (1 : ℝ) ≤ echoCosineTerm 1 (-1) 0 (n : ℤ) := by
      intro n
      unfold echoCosineTerm
      have harg0 : 2 * Real.pi * ((n : ℤ) : ℝ) * 0 / 1 = 0 := by ring
      have harg1 : -(Real.pi * (-1) / 1) = Real.pi := by ring
      rw [harg0, Real.cos_zero, mul_one, harg1]
      exact one_le_pow₀ (Real.one_le_exp hpi.le)
    have hle : (1 : ℝ) ≤ 0 := ge_of_tendsto' ht0 hge1
    linarith

assert_pure_kernel poisson_kernel_denom_pos
assert_pure_kernel lorentzian_comb_hasSum_poisson_kernel
assert_pure_kernel echo_cosine_series_hasSum_poisson_kernel
assert_pure_kernel lorentzian_comb_tsum_eq_echo_cosine_tsum
assert_pure_kernel echo_amplitude_le_iff_width_ge
assert_pure_kernel echo_upper_limit_forces_positive_width
assert_pure_kernel poisson_kernel_sharp_bounds_and_peak
assert_pure_kernel echo_line_width_witness_and_divergence_controls

assert_no_sorry poisson_kernel_denom_pos
assert_no_sorry lorentzian_comb_hasSum_poisson_kernel
assert_no_sorry echo_cosine_series_hasSum_poisson_kernel
assert_no_sorry lorentzian_comb_tsum_eq_echo_cosine_tsum
assert_no_sorry echo_amplitude_le_iff_width_ge
assert_no_sorry echo_upper_limit_forces_positive_width
assert_no_sorry poisson_kernel_sharp_bounds_and_peak
assert_no_sorry echo_line_width_witness_and_divergence_controls

assert_statement_coupled lorentzian_comb_hasSum_poisson_kernel
  [HasSum, Real.sinh, Real.cosh, Real.cos]
assert_statement_coupled echo_cosine_series_hasSum_poisson_kernel
  [HasSum, Real.exp, Real.cos, Real.sinh, Real.cosh]
assert_statement_coupled lorentzian_comb_tsum_eq_echo_cosine_tsum
  [lorentzianCombTerm, echoCosineTerm]
assert_statement_coupled echo_amplitude_le_iff_width_ge
  [Real.exp, Real.log]
assert_statement_coupled echo_upper_limit_forces_positive_width
  [Real.exp, Real.log]
assert_statement_coupled poisson_kernel_sharp_bounds_and_peak
  [poissonKernelClosed, Real.sinh, Real.cosh]

end EchoLineWidthBound
end Holography
end PhysProof
