import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.Measure.Minlos
import PhysProof.Util.AssertPureKernel

/-! Gaussian cylindrical measures from a positive semidefinite bilinear form — Formalizes `continuous_cexp_dotProduct`, `charFun_map_toLp`, `scaledMul_nonneg`, `minlos_gaussian_real`. -/

noncomputable section

open MeasureTheory Complex ProbabilityTheory Matrix
open scoped BigOperators

namespace PhysProof

namespace GaussianCylindrical

theorem continuous_cexp_dotProduct {n : ℕ} (t : Fin n → ℝ) :
    Continuous fun v : Fin n → ℝ => exp (I * ((t ⬝ᵥ v : ℝ) : ℂ)) :=
  Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_const.dotProduct continuous_id)))

theorem charFun_map_toLp {n : ℕ} (ρ : Measure (Fin n → ℝ)) (t : EuclideanSpace ℝ (Fin n)) :
    charFun (ρ.map (WithLp.toLp 2)) t =
      ∫ v, exp (I * ((WithLp.ofLp t ⬝ᵥ v : ℝ) : ℂ)) ∂ρ := by
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  congr 1
  funext v
  congr 1
  rw [mul_comm]
  congr 2

theorem measure_ext_of_dotProduct {n : ℕ} (ρ₁ ρ₂ : Measure (Fin n → ℝ))
    [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂]
    (h : ∀ t : Fin n → ℝ, ∫ v, exp (I * ((t ⬝ᵥ v : ℝ) : ℂ)) ∂ρ₁ =
      ∫ v, exp (I * ((t ⬝ᵥ v : ℝ) : ℂ)) ∂ρ₂) : ρ₁ = ρ₂ := by
  have hmap : ρ₁.map (WithLp.toLp 2) = ρ₂.map (WithLp.toLp 2) :=
    Measure.ext_of_charFun (funext fun t => by rw [charFun_map_toLp, charFun_map_toLp, h])
  have h2 := congrArg (fun ρ : Measure (EuclideanSpace ℝ (Fin n)) => ρ.map WithLp.ofLp) hmap
  simp only at h2
  rwa [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
    show (WithLp.ofLp ∘ WithLp.toLp 2 : (Fin n → ℝ) → (Fin n → ℝ)) = id from rfl,
    Measure.map_id, Measure.map_id] at h2

theorem integral_map_mulVec {m n : ℕ} (ρ : Measure (Fin n → ℝ))
    (M : Matrix (Fin m) (Fin n) ℝ) (t : Fin m → ℝ) :
    ∫ w, exp (I * ((t ⬝ᵥ w : ℝ) : ℂ)) ∂(ρ.map fun v => M *ᵥ v) =
      ∫ v, exp (I * (((Mᵀ *ᵥ t) ⬝ᵥ v : ℝ) : ℂ)) ∂ρ := by
  rw [integral_map (measurable_mulVec M).aemeasurable
    (continuous_cexp_dotProduct t).aestronglyMeasurable]
  congr 1
  funext v
  rw [dotProduct_mulVec, mulVec_transpose]

def gaussianVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) : Measure (Fin n → ℝ) :=
  (multivariateGaussian 0 S).map WithLp.ofLp

instance isProbabilityMeasure_gaussianVec {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    IsProbabilityMeasure (gaussianVec S) := by
  unfold gaussianVec; infer_instance

theorem integral_gaussianVec {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    (t : Fin n → ℝ) :
    ∫ v, exp (I * ((t ⬝ᵥ v : ℝ) : ℂ)) ∂(gaussianVec S) =
      exp (-((t ⬝ᵥ (S *ᵥ t) : ℝ) : ℂ) / 2) := by
  have h := charFun_map_toLp (gaussianVec S) (WithLp.toLp 2 t)
  rw [gaussianVec, Measure.map_map (by fun_prop) (by fun_prop)] at h
  rw [gaussianVec, ← h]
  rw [show (WithLp.toLp 2 ∘ WithLp.ofLp : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    = id from rfl, Measure.map_id, charFun_multivariateGaussian hS]
  simp [neg_div]

theorem integral_eval_multivariateGaussian_zero {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (i : Fin n) :
    ∫ x, x i ∂(multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S) = 0 := by
  have h := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) hS (i := i)
  have h2 := integral_map (μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) S)
    h.measurable.aemeasurable (f := fun y : ℝ => y) aestronglyMeasurable_id
  rw [h.map_eq] at h2
  rw [← h2]
  simp

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def bilinGram (B : LinearMap.BilinForm ℝ E) {n : ℕ} (f : Fin n → E) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => B (f i) (f j)

theorem dotProduct_gram_mulVec (B : LinearMap.BilinForm ℝ E) {n : ℕ} (f : Fin n → E)
    (t : Fin n → ℝ) :
    t ⬝ᵥ (bilinGram B f *ᵥ t) = B (∑ i, t i • f i) (∑ i, t i • f i) := by
  have hR : B (∑ i, t i • f i) (∑ j, t j • f j) = ∑ i, ∑ j, t i * (t j * B (f i) (f j)) := by
    rw [map_sum B, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
  rw [hR]
  simp only [bilinGram, dotProduct, mulVec, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem posSemidef_gram (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) {n : ℕ} (f : Fin n → E) : (bilinGram B f).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    simp [bilinGram, hsymm]
  · rw [star_trivial, dotProduct_gram_mulVec]
    exact hpos _

theorem sum_smul_sum_smul {m n : ℕ} (f : Fin n → E) (M : Matrix (Fin m) (Fin n) ℝ)
    (t : Fin m → ℝ) :
    ∑ j, t j • ∑ i, M j i • f i = ∑ i, (Mᵀ *ᵥ t) i • f i := by
  simp only [Finset.smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem cexp_neg_half_eq_one_iff (x : ℝ) : exp (-(x : ℂ) / 2) = 1 ↔ x = 0 := by
  constructor
  · intro h
    have h' : Real.exp (-x / 2) = 1 := by
      have := congrArg Complex.re h
      rw [show (-(x : ℂ) / 2) = ((-x / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
        Complex.ofReal_re, Complex.one_re] at this
      exact this
    rw [Real.exp_eq_one_iff] at h'
    linarith
  · rintro rfl
    simp

end GaussianCylindrical

open GaussianCylindrical

namespace CylindricalMeasure

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def gaussian (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) : CylindricalMeasure E where
  marginal _ f := gaussianVec (bilinGram B f)
  isProbabilityMeasure _ _ := inferInstance
  consistent f M := by
    refine measure_ext_of_dotProduct _ _ fun t => ?_
    rw [integral_map_mulVec, integral_gaussianVec (posSemidef_gram B hsymm hpos _),
      integral_gaussianVec (posSemidef_gram B hsymm hpos _), dotProduct_gram_mulVec,
      dotProduct_gram_mulVec, sum_smul_sum_smul]

theorem gaussian_marginal (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) (n : ℕ) (f : Fin n → E) :
    (gaussian B hsymm hpos).marginal n f =
      (multivariateGaussian 0 (bilinGram B f)).map WithLp.ofLp :=
  rfl

theorem gaussian_charFn (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) (f : E) :
    (gaussian B hsymm hpos).charFn f = exp (-((B f f : ℝ) : ℂ) / 2) := by
  have h := integral_gaussianVec (posSemidef_gram B hsymm hpos (fun _ : Fin 1 => f))
    (fun _ => 1)
  rw [dotProduct_gram_mulVec] at h
  have hdot : ∀ v : Fin 1 → ℝ, (fun _ : Fin 1 => (1 : ℝ)) ⬝ᵥ v = v 0 := fun v => by
    simp [dotProduct]
  simp only [hdot, Finset.univ_unique, Finset.sum_singleton, one_smul] at h
  exact h

theorem gaussian_marginal_one (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) (f : E) :
    (gaussian B hsymm hpos).marginal 1 (fun _ => f) =
      (gaussianReal 0 (B f f).toNNReal).map (fun x (_ : Fin 1) => x) := by
  refine measure_ext_of_dotProduct _ _ fun t => ?_
  change ∫ v, _ ∂(gaussianVec (bilinGram B fun _ : Fin 1 => f)) = _
  rw [integral_gaussianVec (posSemidef_gram B hsymm hpos _), dotProduct_gram_mulVec,
    integral_map (by fun_prop) (continuous_cexp_dotProduct t).aestronglyMeasurable]
  have hlin : ∀ x : ℝ, t ⬝ᵥ (fun _ : Fin 1 => x) = t 0 * x := by
    intro x
    simp [dotProduct]
  simp_rw [hlin]
  have h2 : (fun x : ℝ => exp (I * ((t 0 * x : ℝ) : ℂ))) =
      fun x : ℝ => exp (((t 0 : ℝ) : ℂ) * (x : ℂ) * I) := by
    funext x
    push_cast
    ring_nf
  rw [h2, ← charFun_apply_real, charFun_gaussianReal]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, map_smul,
    LinearMap.smul_apply, smul_eq_mul, Real.coe_toNNReal _ (hpos f)]
  push_cast
  ring_nf

def twoPoint (μ : CylindricalMeasure E) (f g : E) : ℝ :=
  ∫ v, v 0 * v 1 ∂(μ.marginal 2 ![f, g])

theorem twoPoint_comm (μ : CylindricalMeasure E) (f g : E) :
    μ.twoPoint f g = μ.twoPoint g f := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]
  have hfam : (fun j => ∑ i, M j i • ![f, g] i) = ![g, f] := by
    funext j
    fin_cases j <;> simp [M, Fin.sum_univ_two]
  have h := μ.consistent ![f, g] M
  rw [hfam] at h
  unfold twoPoint
  rw [h, integral_map (f := fun v : Fin 2 → ℝ => v 0 * v 1) (measurable_mulVec M).aemeasurable
    (by fun_prop)]
  congr 1
  funext v
  simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

theorem twoPoint_symm_of_eq (μ : CylindricalMeasure E) (B : LinearMap.BilinForm ℝ E)
    (h : ∀ f g, μ.twoPoint f g = B f g) (f g : E) : B f g = B g f := by
  rw [← h, ← h, twoPoint_comm]

theorem gaussian_twoPoint (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) (f g : E) :
    (gaussian B hsymm hpos).twoPoint f g = B f g := by
  have hS := posSemidef_gram B hsymm hpos ![f, g]
  have hcov := covariance_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2))) hS 0 1
  unfold covariance at hcov
  rw [integral_eval_multivariateGaussian_zero hS 0,
    integral_eval_multivariateGaussian_zero hS 1] at hcov
  simp only [sub_zero] at hcov
  unfold twoPoint
  rw [gaussian_marginal, integral_map (by fun_prop)
    ((continuous_apply 0).mul (continuous_apply 1)).aestronglyMeasurable]
  rw [hcov]
  simp [bilinGram]

theorem continuous_gaussian_charFn [TopologicalSpace E] (B : LinearMap.BilinForm ℝ E)
    (hsymm : ∀ f g, B f g = B g f) (hpos : ∀ f, 0 ≤ B f f)
    (hcont : Continuous fun f => B f f) : Continuous (gaussian B hsymm hpos).charFn := by
  rw [show (gaussian B hsymm hpos).charFn = fun f => exp (-((B f f : ℝ) : ℂ) / 2) from
    funext (gaussian_charFn B hsymm hpos)]
  exact Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp hcont).neg.div_const 2)

theorem continuous_gaussian_charFn_iff [TopologicalSpace E] (B : LinearMap.BilinForm ℝ E)
    (hsymm : ∀ f g, B f g = B g f) (hpos : ∀ f, 0 ≤ B f f) :
    Continuous (gaussian B hsymm hpos).charFn ↔ Continuous fun f => B f f := by
  refine ⟨fun hc => ?_, continuous_gaussian_charFn B hsymm hpos⟩
  have hre : ∀ f, ((gaussian B hsymm hpos).charFn f).re = Real.exp (-(B f f) / 2) := by
    intro f
    rw [gaussian_charFn, show (-((B f f : ℝ) : ℂ) / 2) = ((-(B f f) / 2 : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hQ : (fun f => B f f) = fun f => -2 * Real.log ((gaussian B hsymm hpos).charFn f).re := by
    funext f
    rw [hre, Real.log_exp]
    ring
  rw [hQ]
  refine continuous_const.mul ((Complex.continuous_re.comp hc).log fun f => ?_)
  simp only [Function.comp, hre]
  exact (Real.exp_pos _).ne'

theorem gaussian_eq_diracZero_iff (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) :
    gaussian B hsymm hpos = diracZero ↔ ∀ f, B f f = 0 := by
  constructor
  · intro h f
    have h1 := gaussian_charFn B hsymm hpos f
    rw [h, diracZero_charFn] at h1
    exact (cexp_neg_half_eq_one_iff _).1 h1.symm
  · intro h
    refine CylindricalMeasure.ext (funext fun n => funext fun f => ?_)
    refine measure_ext_of_dotProduct _ _ fun t => ?_
    change ∫ v, _ ∂(gaussianVec (bilinGram B f)) = ∫ v, _ ∂(Measure.dirac 0)
    rw [integral_gaussianVec (posSemidef_gram B hsymm hpos f), dotProduct_gram_mulVec, h,
      integral_dirac]
    simp

theorem gaussian_zero :
    gaussian (0 : LinearMap.BilinForm ℝ E) (fun _ _ => by simp) (fun _ => by simp) =
      diracZero :=
  (gaussian_eq_diracZero_iff _ _ _).2 fun _ => by simp

theorem mul_bilin_symm (x y : ℝ) : LinearMap.mul ℝ ℝ x y = LinearMap.mul ℝ ℝ y x := by
  rw [LinearMap.mul_apply', LinearMap.mul_apply', mul_comm]

theorem mul_bilin_nonneg (x : ℝ) : 0 ≤ LinearMap.mul ℝ ℝ x x := by
  rw [LinearMap.mul_apply']
  exact mul_self_nonneg x

theorem gaussian_mul_eq_gaussianLine :
    gaussian (LinearMap.mul ℝ ℝ) mul_bilin_symm mul_bilin_nonneg = gaussianLine := by
  refine CylindricalMeasure.ext (funext fun n => funext fun f => ?_)
  refine measure_ext_of_dotProduct _ _ fun t => ?_
  change ∫ v, _ ∂(gaussianVec (bilinGram _ f)) =
    ∫ v, _ ∂((ProbabilityTheory.gaussianReal 0 1).map (fun x i => f i * x))
  rw [integral_gaussianVec (posSemidef_gram _ mul_bilin_symm mul_bilin_nonneg f),
    dotProduct_gram_mulVec,
    integral_map (measurable_gaussianLineCoords f).aemeasurable
      (continuous_cexp_dotProduct t).aestronglyMeasurable]
  have hlin : ∀ x : ℝ, t ⬝ᵥ (fun i => f i * x) = (t ⬝ᵥ f) * x := by
    intro x
    simp [dotProduct, Finset.sum_mul, mul_assoc]
  simp_rw [hlin]
  have h2 : (fun x : ℝ => exp (I * (((t ⬝ᵥ f) * x : ℝ) : ℂ))) =
      fun x : ℝ => exp (((t ⬝ᵥ f : ℝ) : ℂ) * (x : ℂ) * I) := by
    funext x
    push_cast
    ring_nf
  rw [h2, ← charFun_apply_real, charFun_gaussianReal]
  have hQ : (LinearMap.mul ℝ ℝ) (∑ i, t i • f i) (∑ i, t i • f i) = (t ⬝ᵥ f) ^ 2 := by
    rw [LinearMap.mul_apply', sq]
    simp only [smul_eq_mul, dotProduct]
  rw [hQ]
  push_cast
  ring_nf

theorem not_exists_charFn_of_neg (B : LinearMap.BilinForm ℝ E) {f : E} (hf : B f f < 0) :
    ¬ ∃ μ : CylindricalMeasure E, ∀ g, μ.charFn g = exp (-((B g g : ℝ) : ℂ) / 2) := by
  rintro ⟨μ, hμ⟩
  have h1 := norm_charFn_le_one μ f
  rw [hμ f, show (-((B f f : ℝ) : ℂ) / 2) = ((-(B f f) / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal] at h1
  have h2 : 1 < Real.exp (-(B f f) / 2) := Real.one_lt_exp_iff.2 (by linarith)
  linarith

def symmPart (B : LinearMap.BilinForm ℝ E) : LinearMap.BilinForm ℝ E :=
  (1 / 2 : ℝ) • (B + B.flip)

theorem symmPart_apply (B : LinearMap.BilinForm ℝ E) (f g : E) :
    symmPart B f g = (B f g + B g f) / 2 := by
  change (1 / 2 : ℝ) * (B f g + B g f) = (B f g + B g f) / 2
  ring

theorem symmPart_symm (B : LinearMap.BilinForm ℝ E) (f g : E) :
    symmPart B f g = symmPart B g f := by
  rw [symmPart_apply, symmPart_apply, add_comm]

theorem symmPart_self (B : LinearMap.BilinForm ℝ E) (f : E) : symmPart B f f = B f f := by
  rw [symmPart_apply]
  ring

theorem exists_charFn_iff_nonneg (B : LinearMap.BilinForm ℝ E) :
    (∃ μ : CylindricalMeasure E, ∀ f, μ.charFn f = exp (-((B f f : ℝ) : ℂ) / 2)) ↔
      ∀ f, 0 ≤ B f f := by
  constructor
  · intro hμ f
    by_contra h
    exact not_exists_charFn_of_neg B (not_le.1 h) hμ
  · intro hpos
    refine ⟨gaussian (symmPart B) (symmPart_symm B)
      (fun f => by rw [symmPart_self]; exact hpos f), fun f => ?_⟩
    rw [gaussian_charFn, symmPart_self]

abbrev upperForm : LinearMap.BilinForm ℝ (Fin 2 → ℝ) :=
  Matrix.toLinearMap₂' ℝ !![(1 : ℝ), 1; 0, 1]

theorem upperForm_apply (x y : Fin 2 → ℝ) :
    upperForm x y = x 0 * y 0 + x 0 * y 1 + x 1 * y 1 := by
  simp [upperForm, Matrix.toLinearMap₂'_apply, Fin.sum_univ_two]

theorem upperForm_separates :
    (∃ μ : CylindricalMeasure (Fin 2 → ℝ),
      ∀ f, μ.charFn f = exp (-((upperForm f f : ℝ) : ℂ) / 2)) ∧
    ¬ ∃ μ : CylindricalMeasure (Fin 2 → ℝ), ∀ f g, μ.twoPoint f g = upperForm f g := by
  refine ⟨(exists_charFn_iff_nonneg _).2 fun f => ?_, ?_⟩
  · rw [upperForm_apply]
    nlinarith [sq_nonneg (f 0 + f 1), sq_nonneg (f 0), sq_nonneg (f 1)]
  · rintro ⟨μ, hμ⟩
    have h := twoPoint_symm_of_eq μ upperForm hμ ![1, 0] ![0, 1]
    rw [upperForm_apply, upperForm_apply] at h
    norm_num at h

section MinlosCorollary

variable [TopologicalSpace E]

theorem charFunctional_dirac_zero (f : E) :
    charFunctional (Measure.dirac (0 : WeakDual ℝ E)) f = 1 := by
  have hf : StronglyMeasurable (fun ω : WeakDual ℝ E => exp (I * (ω f : ℂ))) :=
    (((Complex.measurable_ofReal.comp (WeakDual.measurable_eval f)).const_mul
      Complex.I).cexp.stronglyMeasurable)
  rw [charFunctional, integral_dirac' _ _ hf]
  change exp (I * (0 : ℂ)) = 1
  simp

theorem ne_dirac_of_extends_gaussian (B : LinearMap.BilinForm ℝ E)
    (hsymm : ∀ f g, B f g = B g f) (hpos : ∀ f, 0 ≤ B f f)
    (ν : Measure (WeakDual ℝ E)) [IsProbabilityMeasure ν]
    (hν : Extends ν (gaussian B hsymm hpos)) {f : E} (hf : B f f ≠ 0) :
    ν ≠ Measure.dirac 0 := by
  intro hzero
  have h1 := charFn_eq_charFunctional_of_extends ν _ hν f
  rw [gaussian_charFn, hzero, charFunctional_dirac_zero] at h1
  exact hf ((cexp_neg_half_eq_one_iff _).1 h1)

theorem cylinderMeasurableSpace_eq_comap_coeFn :
    (WeakDual.cylinderMeasurableSpace : MeasurableSpace (WeakDual ℝ E)) =
      MeasurableSpace.comap (fun ω : WeakDual ℝ E => (ω : E → ℝ)) MeasurableSpace.pi := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  simp_rw [MeasurableSpace.comap_comp]
  rfl

theorem eq_of_extends (μ : CylindricalMeasure E) {ν₁ ν₂ : Measure (WeakDual ℝ E)}
    (h₁ : Extends ν₁ μ) (h₂ : Extends ν₂ μ) : ν₁ = ν₂ := by
  have hmap : ν₁.map (fun ω : WeakDual ℝ E => (ω : E → ℝ)) =
      ν₂.map (fun ω : WeakDual ℝ E => (ω : E → ℝ)) :=
    extendsAlg_unique μ (extendsAlg_map_coeFn_of_extends μ ν₁ h₁)
      (extendsAlg_map_coeFn_of_extends μ ν₂ h₂)
  ext s hs
  have hs' : MeasurableSet[MeasurableSpace.comap (fun ω : WeakDual ℝ E => (ω : E → ℝ))
      MeasurableSpace.pi] s := by
    rw [← cylinderMeasurableSpace_eq_comap_coeFn]
    exact hs
  obtain ⟨S, hS, rfl⟩ := hs'
  rw [← Measure.map_apply PhysProof.WeakDual.measurable_coeFn hS,
    ← Measure.map_apply PhysProof.WeakDual.measurable_coeFn hS, hmap]

variable [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [IsHilbertNuclear E]
  [TopologicalSpace.SeparableSpace E]

theorem minlos_gaussian (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) (hcont : Continuous fun f => B f f) :
    ∃ ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧
      Extends ν (gaussian B hsymm hpos) ∧
      ∀ f, charFunctional ν f = exp (-((B f f : ℝ) : ℂ) / 2) := by
  obtain ⟨ν, hprob, hν⟩ := minlos_extension (gaussian B hsymm hpos)
    (continuous_gaussian_charFn B hsymm hpos hcont)
  exact ⟨ν, hprob, hν, fun f => by
    rw [← charFn_eq_charFunctional_of_extends ν _ hν, gaussian_charFn]⟩

theorem minlos_gaussian_unique (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f)
    (hpos : ∀ f, 0 ≤ B f f) (hcont : Continuous fun f => B f f) :
    ∃! ν : Measure (WeakDual ℝ E), IsProbabilityMeasure ν ∧
      Extends ν (gaussian B hsymm hpos) := by
  obtain ⟨ν, hprob, hν, -⟩ := minlos_gaussian B hsymm hpos hcont
  exact ⟨ν, ⟨hprob, hν⟩, fun ν' hν' => eq_of_extends _ hν'.2 hν⟩

end MinlosCorollary

section RealLine

def scaledMul (c : ℝ) : LinearMap.BilinForm ℝ ℝ := c • LinearMap.mul ℝ ℝ

theorem scaledMul_apply (c x y : ℝ) : scaledMul c x y = c * (x * y) := by
  simp [scaledMul]

theorem scaledMul_symm (c : ℝ) (x y : ℝ) : scaledMul c x y = scaledMul c y x := by
  rw [scaledMul_apply, scaledMul_apply, mul_comm x]

theorem scaledMul_nonneg {c : ℝ} (hc : 0 ≤ c) (x : ℝ) : 0 ≤ scaledMul c x x := by
  rw [scaledMul_apply]
  exact mul_nonneg hc (mul_self_nonneg x)

theorem minlos_gaussian_real {c : ℝ} (hc : 0 < c) :
    ∃ ν : Measure (WeakDual ℝ ℝ), IsProbabilityMeasure ν ∧
      Extends ν (gaussian (scaledMul c) (scaledMul_symm c) (scaledMul_nonneg hc.le)) ∧
      (∀ x : ℝ, charFunctional ν x = exp (-((c * x ^ 2 : ℝ) : ℂ) / 2)) ∧
      ν ≠ Measure.dirac 0 := by
  have : IsHilbertNuclear ℝ := isHilbertNuclear_real
  obtain ⟨ν, hprob, hν, hchar⟩ := minlos_gaussian (scaledMul c) (scaledMul_symm c)
    (scaledMul_nonneg hc.le) (by simp only [scaledMul_apply]; fun_prop)
  refine ⟨ν, hprob, hν, fun x => by rw [hchar, scaledMul_apply, sq], ?_⟩
  exact ne_dirac_of_extends_gaussian _ _ _ ν hν (f := 1) (by rw [scaledMul_apply]; simp [hc.ne'])

end RealLine

end CylindricalMeasure

example : (CylindricalMeasure.gaussian (CylindricalMeasure.scaledMul 2)
    (CylindricalMeasure.scaledMul_symm 2)
    (CylindricalMeasure.scaledMul_nonneg (by norm_num))).twoPoint 1 3 = 6 := by
  rw [CylindricalMeasure.gaussian_twoPoint, CylindricalMeasure.scaledMul_apply]
  norm_num

example : CylindricalMeasure.gaussianLine.charFn 1 = exp (-1 / 2) := by
  rw [← CylindricalMeasure.gaussian_mul_eq_gaussianLine, CylindricalMeasure.gaussian_charFn,
    LinearMap.mul_apply']
  norm_num

example : ¬ ∃ μ : CylindricalMeasure ℝ,
    ∀ x : ℝ, μ.charFn x = exp (-((CylindricalMeasure.scaledMul (-1) x x : ℝ) : ℂ) / 2) :=
  CylindricalMeasure.not_exists_charFn_of_neg (CylindricalMeasure.scaledMul (-1)) (f := 1)
    (by rw [CylindricalMeasure.scaledMul_apply]; norm_num)

example : (CylindricalMeasure.gaussian (LinearMap.mul ℝ ℝ) CylindricalMeasure.mul_bilin_symm
    CylindricalMeasure.mul_bilin_nonneg).charFn 1 ≠ exp (-1) := by
  rw [CylindricalMeasure.gaussian_charFn, LinearMap.mul_apply']
  intro h
  have := congrArg Complex.re h
  rw [show (-(((1 : ℝ) * 1 : ℝ) : ℂ) / 2) = ((-1 / 2 : ℝ) : ℂ) by push_cast; ring,
    show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    Complex.ofReal_re, Complex.ofReal_re] at this
  have := Real.exp_injective this
  norm_num at this

example : ¬ (GaussianCylindrical.bilinGram (CylindricalMeasure.scaledMul (-1))
    (fun _ : Fin 1 => (1 : ℝ))).PosSemidef := by
  intro h
  have := h.diag_nonneg (i := 0)
  simp [GaussianCylindrical.bilinGram, CylindricalMeasure.scaledMul_apply] at this
  linarith

assert_no_sorry CylindricalMeasure.gaussian
assert_no_sorry CylindricalMeasure.gaussian_charFn
assert_no_sorry CylindricalMeasure.minlos_gaussian

assert_pure_kernel GaussianCylindrical.measure_ext_of_dotProduct
assert_pure_kernel GaussianCylindrical.integral_map_mulVec
assert_pure_kernel GaussianCylindrical.isProbabilityMeasure_gaussianVec
assert_pure_kernel GaussianCylindrical.integral_gaussianVec
assert_pure_kernel GaussianCylindrical.integral_eval_multivariateGaussian_zero
assert_pure_kernel GaussianCylindrical.dotProduct_gram_mulVec
assert_pure_kernel GaussianCylindrical.posSemidef_gram
assert_pure_kernel GaussianCylindrical.sum_smul_sum_smul
assert_pure_kernel GaussianCylindrical.cexp_neg_half_eq_one_iff
assert_pure_kernel CylindricalMeasure.gaussian
assert_pure_kernel CylindricalMeasure.gaussian_marginal
assert_pure_kernel CylindricalMeasure.gaussian_charFn
assert_pure_kernel CylindricalMeasure.gaussian_marginal_one
assert_pure_kernel CylindricalMeasure.twoPoint_comm
assert_pure_kernel CylindricalMeasure.twoPoint_symm_of_eq
assert_pure_kernel CylindricalMeasure.gaussian_twoPoint
assert_pure_kernel CylindricalMeasure.continuous_gaussian_charFn
assert_pure_kernel CylindricalMeasure.continuous_gaussian_charFn_iff
assert_pure_kernel CylindricalMeasure.gaussian_eq_diracZero_iff
assert_pure_kernel CylindricalMeasure.gaussian_zero
assert_pure_kernel CylindricalMeasure.gaussian_mul_eq_gaussianLine
assert_pure_kernel CylindricalMeasure.not_exists_charFn_of_neg
assert_pure_kernel CylindricalMeasure.charFunctional_dirac_zero
assert_pure_kernel CylindricalMeasure.ne_dirac_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.cylinderMeasurableSpace_eq_comap_coeFn
assert_pure_kernel CylindricalMeasure.eq_of_extends
assert_pure_kernel CylindricalMeasure.minlos_gaussian
assert_pure_kernel CylindricalMeasure.minlos_gaussian_unique
assert_pure_kernel CylindricalMeasure.minlos_gaussian_real
assert_pure_kernel GaussianCylindrical.continuous_cexp_dotProduct
assert_pure_kernel GaussianCylindrical.charFun_map_toLp
assert_pure_kernel GaussianCylindrical.gaussianVec
assert_pure_kernel GaussianCylindrical.bilinGram
assert_pure_kernel CylindricalMeasure.twoPoint
assert_pure_kernel CylindricalMeasure.mul_bilin_symm
assert_pure_kernel CylindricalMeasure.mul_bilin_nonneg
assert_pure_kernel CylindricalMeasure.scaledMul
assert_pure_kernel CylindricalMeasure.scaledMul_apply
assert_pure_kernel CylindricalMeasure.scaledMul_symm
assert_pure_kernel CylindricalMeasure.scaledMul_nonneg
assert_pure_kernel CylindricalMeasure.symmPart
assert_pure_kernel CylindricalMeasure.symmPart_apply
assert_pure_kernel CylindricalMeasure.symmPart_symm
assert_pure_kernel CylindricalMeasure.symmPart_self
assert_pure_kernel CylindricalMeasure.exists_charFn_iff_nonneg
assert_pure_kernel CylindricalMeasure.upperForm
assert_pure_kernel CylindricalMeasure.upperForm_apply
assert_pure_kernel CylindricalMeasure.upperForm_separates

end PhysProof
