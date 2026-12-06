import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.Measure.GaussianCylindricalMoments
import PhysProof.Analysis.Measure.RapidDecreaseDiagonalGaussian
import PhysProof.Util.AssertPureKernel

/-! The Isserlis (Wick) four-point formula for Minlos Gaussians on a weak dual — Formalizes `hasDerivAt_exp_mul_sq`, `deriv_exp_mul_sq`, `asymmForm_apply`. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace PhysProof

namespace GaussianCylindricalIsserlis

open CylindricalMeasure

theorem hasDerivAt_exp_mul_sq (a t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (a * t ^ 2)) (2 * a * t * Real.exp (a * t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => a * t ^ 2) (a * (2 * t)) t := by
    simpa using (hasDerivAt_pow 2 t).const_mul a
  convert h1.exp using 1
  ring

theorem deriv_exp_mul_sq (a : ℝ) :
    deriv (fun t : ℝ => Real.exp (a * t ^ 2)) = fun t => 2 * a * t * Real.exp (a * t ^ 2) := by
  ext t
  exact (hasDerivAt_exp_mul_sq a t).deriv

theorem deriv_two_exp_mul_sq (a : ℝ) :
    deriv (fun t : ℝ => 2 * a * t * Real.exp (a * t ^ 2)) =
      fun t => (2 * a + 4 * a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2) := by
  ext t
  have hL : HasDerivAt (fun t : ℝ => 2 * a * t) (2 * a) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * a)
  refine (hL.mul (hasDerivAt_exp_mul_sq a t)).deriv.trans ?_
  ring

theorem deriv_three_exp_mul_sq (a : ℝ) :
    deriv (fun t : ℝ => (2 * a + 4 * a ^ 2 * t ^ 2) * Real.exp (a * t ^ 2)) =
      fun t => (12 * a ^ 2 * t + 8 * a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2) := by
  ext t
  have hP : HasDerivAt (fun t : ℝ => 2 * a + 4 * a ^ 2 * t ^ 2) (4 * a ^ 2 * (2 * t)) t := by
    simpa using ((hasDerivAt_pow 2 t).const_mul (4 * a ^ 2)).const_add (2 * a)
  refine (hP.mul (hasDerivAt_exp_mul_sq a t)).deriv.trans ?_
  ring

theorem deriv_four_exp_mul_sq_zero (a : ℝ) :
    deriv (fun t : ℝ => (12 * a ^ 2 * t + 8 * a ^ 3 * t ^ 3) * Real.exp (a * t ^ 2)) 0 =
      12 * a ^ 2 := by
  have h1 : HasDerivAt (fun t : ℝ => 12 * a ^ 2 * t) (12 * a ^ 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (12 * a ^ 2)
  have h2 : HasDerivAt (fun t : ℝ => 8 * a ^ 3 * t ^ 3) (8 * a ^ 3 * (3 * 0 ^ 2)) 0 := by
    simpa using (hasDerivAt_pow 3 (0 : ℝ)).const_mul (8 * a ^ 3)
  have hP : HasDerivAt (fun t : ℝ => 12 * a ^ 2 * t + 8 * a ^ 3 * t ^ 3)
      (12 * a ^ 2 + 8 * a ^ 3 * (3 * 0 ^ 2)) 0 := h1.add h2
  refine (hP.mul (hasDerivAt_exp_mul_sq a 0)).deriv.trans ?_
  simp

theorem mgf_id_gaussianReal_zero (v : ℝ≥0) :
    mgf id (gaussianReal 0 v) = fun t => Real.exp (((v : ℝ) / 2) * t ^ 2) := by
  rw [mgf_id_gaussianReal]
  ext t
  ring_nf

theorem integral_id_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 4 ∂(gaussianReal 0 v) = 3 * (v : ℝ) ^ 2 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 4
  rw [mgf_id_gaussianReal_zero, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, deriv_exp_mul_sq, deriv_two_exp_mul_sq, deriv_three_exp_mul_sq,
    deriv_four_exp_mul_sq_zero] at h
  have hint : ∫ x, x ^ 4 ∂(gaussianReal 0 v) = (gaussianReal 0 v)[id ^ 4] := by
    simp [Pi.pow_apply]
  rw [hint, ← h]
  ring

theorem integral_id_pow_three_gaussianReal (v : ℝ≥0) :
    ∫ x, x ^ 3 ∂(gaussianReal 0 v) = 0 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 3
  rw [mgf_id_gaussianReal_zero, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, deriv_exp_mul_sq, deriv_two_exp_mul_sq, deriv_three_exp_mul_sq] at h
  have hint : ∫ x, x ^ 3 ∂(gaussianReal 0 v) = (gaussianReal 0 v)[id ^ 3] := by
    simp [Pi.pow_apply]
  rw [hint, ← h]
  simp

theorem integrable_pow_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 4) (gaussianReal m v) := by
  have h := (memLp_id_gaussianReal (μ := m) (v := v) 4).integrable_norm_pow (by norm_num)
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only [id, Real.norm_eq_abs]
  exact (by decide : Even 4).pow_abs x

theorem integrable_pow_three_gaussianReal (m : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ => x ^ 3) (gaussianReal m v) := by
  have h := (memLp_id_gaussianReal (μ := m) (v := v) 3).integrable_norm_pow (by norm_num)
  refine (integrable_norm_iff (by fun_prop)).1 (h.congr (ae_of_all _ fun x => ?_))
  simp only [id, Real.norm_eq_abs, abs_pow]

def subsetSign (e : Bool × Bool × Bool × Bool) : ℝ :=
  (if e.1 then 1 else -1) * (if e.2.1 then 1 else -1) * (if e.2.2.1 then 1 else -1) *
    (if e.2.2.2 then 1 else -1)

def subsetSum {E : Type*} [AddCommGroup E] (e : Bool × Bool × Bool × Bool) (f₁ f₂ f₃ f₄ : E) :
    E :=
  (if e.1 then f₁ else 0) + (if e.2.1 then f₂ else 0) + (if e.2.2.1 then f₃ else 0) +
    (if e.2.2.2 then f₄ else 0)

def subsetSign₃ (e : Bool × Bool × Bool) : ℝ :=
  (if e.1 then 1 else -1) * (if e.2.1 then 1 else -1) * (if e.2.2 then 1 else -1)

def subsetSum₃ {E : Type*} [AddCommGroup E] (e : Bool × Bool × Bool) (f₁ f₂ f₃ : E) : E :=
  (if e.1 then f₁ else 0) + (if e.2.1 then f₂ else 0) + (if e.2.2 then f₃ else 0)

section Polarization

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem mul_four_eq_sum_pow_four (ω : WeakDual ℝ E) (f₁ f₂ f₃ f₄ : E) :
    24 * (ω f₁ * ω f₂ * ω f₃ * ω f₄) =
      ∑ e : Bool × Bool × Bool × Bool, subsetSign e * (ω (subsetSum e f₁ f₂ f₃ f₄)) ^ 4 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, subsetSign, subsetSum, ite_true,
    Bool.false_eq_true, ite_false, map_add, map_zero]
  ring

theorem mul_three_eq_sum_pow_three (ω : WeakDual ℝ E) (f₁ f₂ f₃ : E) :
    6 * (ω f₁ * ω f₂ * ω f₃) =
      ∑ e : Bool × Bool × Bool, subsetSign₃ e * (ω (subsetSum₃ e f₁ f₂ f₃)) ^ 3 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, subsetSign₃, subsetSum₃, ite_true,
    Bool.false_eq_true, ite_false, map_add, map_zero]
  ring

omit [TopologicalSpace E] in
theorem sum_sign_mul_three_mul_sq (B : LinearMap.BilinForm ℝ E)
    (hsymm : ∀ f g, B f g = B g f) (f₁ f₂ f₃ f₄ : E) :
    ∑ e : Bool × Bool × Bool × Bool,
        subsetSign e * (3 * (B (subsetSum e f₁ f₂ f₃ f₄) (subsetSum e f₁ f₂ f₃ f₄)) ^ 2) =
      24 * (B f₁ f₂ * B f₃ f₄ + B f₁ f₃ * B f₂ f₄ + B f₁ f₄ * B f₂ f₃) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, subsetSign, subsetSum, ite_true,
    Bool.false_eq_true, ite_false, map_add, map_zero, LinearMap.add_apply, LinearMap.zero_apply,
    add_zero, zero_add]
  simp only [hsymm f₂ f₁, hsymm f₃ f₁, hsymm f₄ f₁, hsymm f₃ f₂, hsymm f₄ f₂, hsymm f₄ f₃]
  ring

end Polarization

section Gaussian

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f) (hpos : ∀ f, 0 ≤ B f f)

theorem integrable_eval_pow_four_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    Integrable (fun ω : WeakDual ℝ E => (ω f) ^ 4) ν := by
  have h := integrable_pow_four_gaussianReal 0 (B f f).toNNReal
  rw [← map_eval_of_extends_gaussian B hsymm hpos hν f] at h
  exact (integrable_map_measure (by fun_prop)
    (WeakDual.measurable_eval f).aemeasurable).1 h

theorem integrable_eval_pow_three_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    Integrable (fun ω : WeakDual ℝ E => (ω f) ^ 3) ν := by
  have h := integrable_pow_three_gaussianReal 0 (B f f).toNNReal
  rw [← map_eval_of_extends_gaussian B hsymm hpos hν f] at h
  exact (integrable_map_measure (by fun_prop)
    (WeakDual.measurable_eval f).aemeasurable).1 h

theorem integral_eval_pow_four_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    ∫ ω, (ω f) ^ 4 ∂ν = 3 * (B f f) ^ 2 := by
  have h := integral_map (μ := ν) (WeakDual.measurable_eval f).aemeasurable
    (f := fun x : ℝ => x ^ 4) (by fun_prop)
  rw [map_eval_of_extends_gaussian B hsymm hpos hν f, integral_id_pow_four_gaussianReal,
    Real.coe_toNNReal _ (hpos f)] at h
  exact h.symm

theorem integral_eval_pow_three_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    ∫ ω, (ω f) ^ 3 ∂ν = 0 := by
  have h := integral_map (μ := ν) (WeakDual.measurable_eval f).aemeasurable
    (f := fun x : ℝ => x ^ 3) (by fun_prop)
  rw [map_eval_of_extends_gaussian B hsymm hpos hν f, integral_id_pow_three_gaussianReal] at h
  exact h.symm

theorem integral_eval_mul_four_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f₁ f₂ f₃ f₄ : E) :
    ∫ ω, ω f₁ * ω f₂ * ω f₃ * ω f₄ ∂ν =
      B f₁ f₂ * B f₃ f₄ + B f₁ f₃ * B f₂ f₄ + B f₁ f₄ * B f₂ f₃ := by
  have h24 : 24 * ∫ ω, ω f₁ * ω f₂ * ω f₃ * ω f₄ ∂ν =
      24 * (B f₁ f₂ * B f₃ f₄ + B f₁ f₃ * B f₂ f₄ + B f₁ f₄ * B f₂ f₃) := by
    rw [← integral_const_mul]
    have hfun : (fun ω : WeakDual ℝ E => 24 * (ω f₁ * ω f₂ * ω f₃ * ω f₄)) =
        fun ω => ∑ e : Bool × Bool × Bool × Bool,
          subsetSign e * (ω (subsetSum e f₁ f₂ f₃ f₄)) ^ 4 :=
      funext fun ω => mul_four_eq_sum_pow_four ω f₁ f₂ f₃ f₄
    rw [hfun, integral_finsetSum _ (fun e _ =>
      (integrable_eval_pow_four_of_extends_gaussian B hsymm hpos hν _).const_mul _)]
    simp only [integral_const_mul, integral_eval_pow_four_of_extends_gaussian B hsymm hpos hν]
    exact sum_sign_mul_three_mul_sq B hsymm f₁ f₂ f₃ f₄
  linarith

theorem integral_eval_mul_four_eq_pairings_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f₁ f₂ f₃ f₄ : E) :
    ∫ ω, ω f₁ * ω f₂ * ω f₃ * ω f₄ ∂ν =
      (∫ ω, ω f₁ * ω f₂ ∂ν) * (∫ ω, ω f₃ * ω f₄ ∂ν) +
        (∫ ω, ω f₁ * ω f₃ ∂ν) * (∫ ω, ω f₂ * ω f₄ ∂ν) +
          (∫ ω, ω f₁ * ω f₄ ∂ν) * (∫ ω, ω f₂ * ω f₃ ∂ν) := by
  simp only [integral_eval_mul_eval_of_extends_gaussian B hsymm hpos hν]
  exact integral_eval_mul_four_of_extends_gaussian B hsymm hpos hν f₁ f₂ f₃ f₄

theorem integral_eval_mul_three_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f₁ f₂ f₃ : E) :
    ∫ ω, ω f₁ * ω f₂ * ω f₃ ∂ν = 0 := by
  have h6 : 6 * ∫ ω, ω f₁ * ω f₂ * ω f₃ ∂ν = 0 := by
    rw [← integral_const_mul]
    have hfun : (fun ω : WeakDual ℝ E => 6 * (ω f₁ * ω f₂ * ω f₃)) =
        fun ω => ∑ e : Bool × Bool × Bool, subsetSign₃ e * (ω (subsetSum₃ e f₁ f₂ f₃)) ^ 3 :=
      funext fun ω => mul_three_eq_sum_pow_three ω f₁ f₂ f₃
    rw [hfun, integral_finsetSum _ (fun e _ =>
      (integrable_eval_pow_three_of_extends_gaussian B hsymm hpos hν _).const_mul _)]
    simp only [integral_const_mul, integral_eval_pow_three_of_extends_gaussian B hsymm hpos hν,
      mul_zero, Finset.sum_const_zero]
  linarith

theorem integral_eval_sq_mul_sq_of_orthogonal {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) {f g : E} (hfg : B f g = 0) :
    ∫ ω, ω f * ω f * ω g * ω g ∂ν = (∫ ω, ω f * ω f ∂ν) * ∫ ω, ω g * ω g ∂ν := by
  rw [integral_eval_mul_four_of_extends_gaussian B hsymm hpos hν,
    integral_eval_mul_eval_of_extends_gaussian B hsymm hpos hν,
    integral_eval_mul_eval_of_extends_gaussian B hsymm hpos hν, hfg]
  ring

end Gaussian

section WhiteNoise

open RapidDecrease

variable {ν : Measure (WeakDual ℝ RapidDecrease)}
  (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg))
include hν

theorem integral_eval_mul_four_whiteNoise (f₁ f₂ f₃ f₄ : RapidDecrease) :
    ∫ ω, ω f₁ * ω f₂ * ω f₃ * ω f₄ ∂ν =
      ell2Cov f₁ f₂ * ell2Cov f₃ f₄ + ell2Cov f₁ f₃ * ell2Cov f₂ f₄ +
        ell2Cov f₁ f₄ * ell2Cov f₂ f₃ :=
  integral_eval_mul_four_of_extends_gaussian _ _ _ hν f₁ f₂ f₃ f₄

theorem integral_eval_unitSeq_pow_four_whiteNoise (n : ℕ) :
    ∫ ω, (ω (unitSeq n)) ^ 4 ∂ν = 3 := by
  rw [integral_eval_pow_four_of_extends_gaussian _ _ _ hν, ell2Cov_unitSeq]
  norm_num

theorem integral_eval_unitSeq_sq_mul_sq_whiteNoise {m n : ℕ} (hmn : m ≠ n) :
    ∫ ω, ω (unitSeq m) * ω (unitSeq m) * ω (unitSeq n) * ω (unitSeq n) ∂ν = 1 := by
  rw [integral_eval_mul_four_whiteNoise hν]
  simp [ell2Cov_unitSeq, hmn]

omit hν in
theorem exists_whiteNoise_four_point :
    ∃ ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg) ∧
      (∀ n, ∫ ω, (ω (unitSeq n)) ^ 4 ∂ν = 3) ∧
      ∀ m n, m ≠ n →
        ∫ ω, ω (unitSeq m) * ω (unitSeq m) * ω (unitSeq n) * ω (unitSeq n) ∂ν = 1 := by
  obtain ⟨ν, hprob, hν, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  exact ⟨ν, hprob, hν, integral_eval_unitSeq_pow_four_whiteNoise hν,
    fun _ _ hmn => integral_eval_unitSeq_sq_mul_sq_whiteNoise hν hmn⟩

end WhiteNoise

section DiagonalGaussian

open RapidDecrease RapidDecreaseDiagonalGaussian

variable {c : ℕ → ℝ} (hc : Tempered c) (hnn : ∀ n, 0 ≤ c n)
  {ν : Measure (WeakDual ℝ RapidDecrease)} (hν : Extends ν (diagGaussian hc hnn))
include hν

theorem integral_eval_mul_four_diagGaussian (f₁ f₂ f₃ f₄ : RapidDecrease) :
    ∫ ω, ω f₁ * ω f₂ * ω f₃ * ω f₄ ∂ν =
      diagCov c hc f₁ f₂ * diagCov c hc f₃ f₄ + diagCov c hc f₁ f₃ * diagCov c hc f₂ f₄ +
        diagCov c hc f₁ f₄ * diagCov c hc f₂ f₃ :=
  integral_eval_mul_four_of_extends_gaussian _ _ _ hν f₁ f₂ f₃ f₄

theorem integral_eval_unitSeq_pow_four_diagGaussian (n : ℕ) :
    ∫ ω, (ω (unitSeq n)) ^ 4 ∂ν = 3 * c n ^ 2 := by
  rw [integral_eval_pow_four_of_extends_gaussian _ _ _ hν, diagCov_unitSeq_self]

theorem integral_eval_unitSeq_sq_mul_sq_diagGaussian {m n : ℕ} (hmn : m ≠ n) :
    ∫ ω, ω (unitSeq m) * ω (unitSeq m) * ω (unitSeq n) * ω (unitSeq n) ∂ν = c m * c n := by
  rw [integral_eval_mul_four_diagGaussian hc hnn hν]
  simp [diagCov_unitSeq, hmn]

end DiagonalGaussian

section Controls

def idDual : WeakDual ℝ ℝ := StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)

def rademacherDual : Measure (WeakDual ℝ ℝ) :=
  (2⁻¹ : ℝ≥0∞) • (Measure.dirac (-idDual) + Measure.dirac idDual)

theorem isProbabilityMeasure_rademacherDual : IsProbabilityMeasure rademacherDual := by
  constructor
  rw [rademacherDual, Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ,
    one_add_one_eq_two, smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

theorem integral_rademacherDual (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ ω, g (ω 1) ∂rademacherDual = 2⁻¹ * (g (-1) + g 1) := by
  have hm : StronglyMeasurable (fun ω : WeakDual ℝ ℝ => g (ω 1)) :=
    (hg.measurable.comp (WeakDual.measurable_eval (1 : ℝ))).stronglyMeasurable
  rw [rademacherDual, integral_smul_measure,
    integral_add_measure (integrable_dirac' hm (by simp)) (integrable_dirac' hm (by simp)),
    integral_dirac' _ _ hm, integral_dirac' _ _ hm]
  have h1 : (idDual : WeakDual ℝ ℝ) 1 = 1 := rfl
  have h2 : (-idDual : WeakDual ℝ ℝ) 1 = -1 := rfl
  rw [h1, h2, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]

theorem integral_eval_one_sq_rademacherDual :
    ∫ ω, ω 1 * ω 1 ∂rademacherDual = scaledMul 1 1 1 := by
  rw [integral_rademacherDual (fun x => x * x) (by fun_prop), scaledMul_apply]
  norm_num

theorem integral_eval_one_pow_four_rademacherDual :
    ∫ ω, (ω 1) ^ 4 ∂rademacherDual = 1 ∧
      ∫ ω, (ω 1) ^ 4 ∂rademacherDual ≠ 3 * (scaledMul 1 1 1) ^ 2 := by
  have h : ∫ ω, (ω 1) ^ 4 ∂rademacherDual = 1 := by
    rw [integral_rademacherDual (fun x => x ^ 4) (by fun_prop)]
    norm_num
  refine ⟨h, ?_⟩
  rw [h, scaledMul_apply]
  norm_num

theorem integral_eval_mul_four_ne_pairings_rademacherDual :
    ∫ ω, ω 1 * ω 1 * ω 1 * ω 1 ∂rademacherDual = 1 ∧
      (∫ ω, ω 1 * ω 1 ∂rademacherDual) * (∫ ω, ω 1 * ω 1 ∂rademacherDual) +
        (∫ ω, ω 1 * ω 1 ∂rademacherDual) * (∫ ω, ω 1 * ω 1 ∂rademacherDual) +
          (∫ ω, ω 1 * ω 1 ∂rademacherDual) * (∫ ω, ω 1 * ω 1 ∂rademacherDual) = 3 := by
  constructor
  · rw [integral_rademacherDual (fun x => x * x * x * x) (by fun_prop)]
    norm_num
  · rw [integral_eval_one_sq_rademacherDual, scaledMul_apply]
    norm_num

theorem not_extends_gaussian_rademacherDual :
    ¬ Extends rademacherDual
      (gaussian (scaledMul 1) (scaledMul_symm 1) (scaledMul_nonneg zero_le_one)) := by
  intro h
  have h4 := integral_eval_pow_four_of_extends_gaussian _ _ _ h 1
  exact (integral_eval_one_pow_four_rademacherDual).2 h4

theorem not_forall_integral_eval_pow_four_of_second_moment :
    ¬ ∀ (μ : Measure (WeakDual ℝ ℝ)) [IsProbabilityMeasure μ],
      ∫ ω, ω 1 * ω 1 ∂μ = scaledMul 1 1 1 →
        ∫ ω, (ω 1) ^ 4 ∂μ = 3 * (scaledMul 1 1 1) ^ 2 := by
  intro h
  have := isProbabilityMeasure_rademacherDual
  exact (integral_eval_one_pow_four_rademacherDual).2
    (h rademacherDual integral_eval_one_sq_rademacherDual)

theorem integral_id_pow_four_gaussianReal_one_ne_one :
    ∫ x, x ^ 4 ∂(gaussianReal 0 1) = 3 ∧ ∫ x, x ^ 4 ∂(gaussianReal 0 1) ≠ 1 := by
  rw [integral_id_pow_four_gaussianReal]
  norm_num

theorem not_forall_integral_id_pow_four_eq_sq :
    ¬ ∀ v : ℝ≥0, ∫ x, x ^ 4 ∂(gaussianReal 0 v) = (v : ℝ) ^ 2 := by
  intro h
  have h1 := h 1
  rw [integral_id_pow_four_gaussianReal] at h1
  norm_num at h1

open RapidDecrease in
theorem not_forall_integral_eval_pow_four_eq_sq_whiteNoise :
    ¬ ∀ (ν : Measure (WeakDual ℝ RapidDecrease))
      (_ : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)),
      ∫ ω, (ω (unitSeq 0)) ^ 4 ∂ν = (ell2Cov (unitSeq 0) (unitSeq 0)) ^ 2 := by
  intro h
  obtain ⟨ν, -, hν, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  have h1 := h ν hν
  rw [integral_eval_unitSeq_pow_four_whiteNoise hν, ell2Cov_unitSeq] at h1
  norm_num at h1

open RapidDecrease in
theorem not_forall_two_pairings_whiteNoise :
    ¬ ∀ (ν : Measure (WeakDual ℝ RapidDecrease))
      (_ : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg))
      (f₁ f₂ f₃ f₄ : RapidDecrease),
      ∫ ω, ω f₁ * ω f₂ * ω f₃ * ω f₄ ∂ν =
        ell2Cov f₁ f₂ * ell2Cov f₃ f₄ + ell2Cov f₁ f₃ * ell2Cov f₂ f₄ := by
  intro h
  obtain ⟨ν, -, hν, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  have h1 := h ν hν (unitSeq 0) (unitSeq 0) (unitSeq 0) (unitSeq 0)
  rw [integral_eval_mul_four_whiteNoise hν, ell2Cov_unitSeq] at h1
  norm_num at h1

def asymmForm : LinearMap.BilinForm ℝ (ℝ × ℝ) :=
  (LinearMap.mul ℝ ℝ).compl₁₂ (LinearMap.fst ℝ ℝ ℝ) (LinearMap.snd ℝ ℝ ℝ)

theorem asymmForm_apply (x y : ℝ × ℝ) : asymmForm x y = x.1 * y.2 := rfl

theorem sum_sign_mul_three_mul_sq_asymmForm :
    ∑ e : Bool × Bool × Bool × Bool, subsetSign e *
        (3 * (asymmForm (subsetSum e ((1 : ℝ), (0 : ℝ)) (1, 0) (0, 1) (0, 1))
          (subsetSum e ((1 : ℝ), (0 : ℝ)) (1, 0) (0, 1) (0, 1))) ^ 2) = 12 ∧
      24 * (asymmForm (1, 0) (1, 0) * asymmForm (0, 1) (0, 1) +
        asymmForm (1, 0) (0, 1) * asymmForm (1, 0) (0, 1) +
        asymmForm (1, 0) (0, 1) * asymmForm (1, 0) (0, 1)) = 48 := by
  constructor
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, subsetSign, subsetSum, ite_true,
      Bool.false_eq_true, ite_false, asymmForm_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero,
      Prod.snd_zero]
    norm_num
  · simp only [asymmForm_apply]
    norm_num

end Controls

end GaussianCylindricalIsserlis

example : ∫ x, x ^ 4 ∂(gaussianReal 0 2) = 12 := by
  rw [GaussianCylindricalIsserlis.integral_id_pow_four_gaussianReal]
  norm_num

example {ν : Measure (WeakDual ℝ ℝ)}
    (hν : CylindricalMeasure.Extends ν (CylindricalMeasure.gaussian
      (CylindricalMeasure.scaledMul 2) (CylindricalMeasure.scaledMul_symm 2)
      (CylindricalMeasure.scaledMul_nonneg (by norm_num)))) :
    ∫ ω, ω 1 * ω 1 * ω 3 * ω 3 ∂ν = 108 := by
  rw [GaussianCylindricalIsserlis.integral_eval_mul_four_of_extends_gaussian _ _ _ hν]
  simp only [CylindricalMeasure.scaledMul_apply]
  norm_num

example {ν : Measure (WeakDual ℝ RapidDecrease)}
    (hν : CylindricalMeasure.Extends ν
      (CylindricalMeasure.gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ∫ ω, ω (RapidDecrease.unitSeq 0) * ω (RapidDecrease.unitSeq 0) *
      ω (RapidDecrease.unitSeq 0) * ω (RapidDecrease.unitSeq 1) ∂ν = 0 := by
  rw [GaussianCylindricalIsserlis.integral_eval_mul_four_whiteNoise hν]
  simp [CylindricalMeasure.ell2Cov_unitSeq]

example {ν : Measure (WeakDual ℝ RapidDecrease)}
    (hν : CylindricalMeasure.Extends ν (RapidDecreaseDiagonalGaussian.diagGaussian
      (RapidDecreaseDiagonalGaussian.tempered_weight_sq 1)
      (RapidDecreaseDiagonalGaussian.weight_sq_nonneg 1))) :
    ∫ ω, (ω (RapidDecrease.unitSeq 1)) ^ 4 ∂ν = 48 := by
  rw [GaussianCylindricalIsserlis.integral_eval_unitSeq_pow_four_diagGaussian _ _ hν]
  norm_num [rapidWeight]

assert_no_sorry GaussianCylindricalIsserlis.integral_id_pow_four_gaussianReal
assert_no_sorry GaussianCylindricalIsserlis.integral_eval_mul_four_of_extends_gaussian

assert_pure_kernel GaussianCylindricalIsserlis.hasDerivAt_exp_mul_sq
assert_pure_kernel GaussianCylindricalIsserlis.deriv_exp_mul_sq
assert_pure_kernel GaussianCylindricalIsserlis.deriv_two_exp_mul_sq
assert_pure_kernel GaussianCylindricalIsserlis.deriv_three_exp_mul_sq
assert_pure_kernel GaussianCylindricalIsserlis.deriv_four_exp_mul_sq_zero
assert_pure_kernel GaussianCylindricalIsserlis.mgf_id_gaussianReal_zero
assert_pure_kernel GaussianCylindricalIsserlis.integral_id_pow_four_gaussianReal
assert_pure_kernel GaussianCylindricalIsserlis.integral_id_pow_three_gaussianReal
assert_pure_kernel GaussianCylindricalIsserlis.integrable_pow_four_gaussianReal
assert_pure_kernel GaussianCylindricalIsserlis.integrable_pow_three_gaussianReal
assert_pure_kernel GaussianCylindricalIsserlis.subsetSign
assert_pure_kernel GaussianCylindricalIsserlis.subsetSum
assert_pure_kernel GaussianCylindricalIsserlis.subsetSign₃
assert_pure_kernel GaussianCylindricalIsserlis.subsetSum₃
assert_pure_kernel GaussianCylindricalIsserlis.mul_four_eq_sum_pow_four
assert_pure_kernel GaussianCylindricalIsserlis.mul_three_eq_sum_pow_three
assert_pure_kernel GaussianCylindricalIsserlis.sum_sign_mul_three_mul_sq
assert_pure_kernel GaussianCylindricalIsserlis.integrable_eval_pow_four_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.integrable_eval_pow_three_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_pow_four_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_pow_three_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_mul_four_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_mul_three_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_mul_four_whiteNoise
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_unitSeq_pow_four_whiteNoise
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_unitSeq_sq_mul_sq_whiteNoise
assert_pure_kernel GaussianCylindricalIsserlis.exists_whiteNoise_four_point
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_mul_four_diagGaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_unitSeq_pow_four_diagGaussian
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_unitSeq_sq_mul_sq_diagGaussian
assert_pure_kernel GaussianCylindricalIsserlis.idDual
assert_pure_kernel GaussianCylindricalIsserlis.rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.isProbabilityMeasure_rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.integral_rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_one_sq_rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_one_pow_four_rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.not_extends_gaussian_rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_mul_four_ne_pairings_rademacherDual
assert_pure_kernel GaussianCylindricalIsserlis.not_forall_integral_eval_pow_four_of_second_moment
assert_pure_kernel GaussianCylindricalIsserlis.integral_id_pow_four_gaussianReal_one_ne_one
assert_pure_kernel GaussianCylindricalIsserlis.not_forall_integral_id_pow_four_eq_sq
assert_pure_kernel GaussianCylindricalIsserlis.not_forall_integral_eval_pow_four_eq_sq_whiteNoise
assert_pure_kernel GaussianCylindricalIsserlis.not_forall_two_pairings_whiteNoise
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_sq_mul_sq_of_orthogonal
assert_pure_kernel GaussianCylindricalIsserlis.integral_eval_mul_four_eq_pairings_of_extends_gaussian
assert_pure_kernel GaussianCylindricalIsserlis.asymmForm
assert_pure_kernel GaussianCylindricalIsserlis.asymmForm_apply
assert_pure_kernel GaussianCylindricalIsserlis.sum_sign_mul_three_mul_sq_asymmForm

end PhysProof
