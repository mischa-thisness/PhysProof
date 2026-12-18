import Mathlib.NumberTheory.ZetaValues
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.FunctionalIntegral.EllTwoGaussian
import PhysProof.Analysis.Measure.RapidDecreaseWhiteNoise
import PhysProof.Util.AssertPureKernel

/-! Discrete white noise in coordinates: independent standard normals — `RapidDecreaseWhiteNoise.lean` builds discrete white noise: a probability measure `ν`. -/

noncomputable section

namespace PhysProof.RapidDecreaseWhiteNoise

open MeasureTheory ProbabilityTheory CylindricalMeasure GaussianCylindrical Filter
open scoped ENNReal NNReal

open RapidDecrease (unitSeq)

theorem ell2Cov_unitSeq (m n : ℕ) :
    ell2Cov (unitSeq m) (unitSeq n) = if m = n then 1 else 0 := by
  rw [ell2Cov_apply, RapidDecrease.weightLp_unitSeq, RapidDecrease.weightLp_unitSeq,
    real_inner_smul_left, real_inner_smul_right, RapidDecrease.inner_single_single]
  simp [rapidWeight]

theorem bilinGram_unitSeq {k : ℕ} {e : Fin k → ℕ} (he : Function.Injective e) :
    bilinGram ell2Cov (fun i => unitSeq (e i)) = 1 := by
  ext i j
  simp [bilinGram, ell2Cov_unitSeq, Matrix.one_apply, he.eq_iff]

theorem bilinGram_unitSeq_const_ne_one :
    bilinGram ell2Cov (fun _ : Fin 2 => unitSeq 0) ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [bilinGram, ell2Cov_unitSeq] at h01

theorem gaussianVec_one_eq_pi (k : ℕ) :
    gaussianVec (1 : Matrix (Fin k) (Fin k) ℝ) =
      Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
  rw [gaussianVec, multivariateGaussian_zero_one, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.map_id

theorem isProbabilityMeasure_of_extends {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {ν : Measure (WeakDual ℝ E)} {μ : CylindricalMeasure E}
    (h : Extends ν μ) : IsProbabilityMeasure ν := by
  have h1 : ν.map (WeakDual.evalAt (Fin.elim0 : Fin 0 → E)) Set.univ =
      μ.marginal 0 Fin.elim0 Set.univ := by rw [h 0 Fin.elim0]
  rw [Measure.map_apply (WeakDual.measurable_evalAt _) MeasurableSet.univ,
    Set.preimage_univ] at h1
  exact ⟨h1.trans measure_univ⟩

variable {ν : Measure (WeakDual ℝ RapidDecrease)}

theorem measurable_coords :
    Measurable (fun (ω : WeakDual ℝ RapidDecrease) (n : ℕ) => ω (unitSeq n)) :=
  measurable_pi_iff.2 fun _ => WeakDual.measurable_eval _

theorem map_evalAt_unitSeq (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg))
    {k : ℕ} {e : Fin k → ℕ} (he : Function.Injective e) :
    ν.map (fun ω (i : Fin k) => ω (unitSeq (e i))) =
      Measure.pi (fun _ : Fin k => gaussianReal 0 1) := by
  have h : ν.map (WeakDual.evalAt fun i => unitSeq (e i)) =
      gaussianVec (bilinGram ell2Cov fun i => unitSeq (e i)) := hν k _
  rw [bilinGram_unitSeq he, gaussianVec_one_eq_pi] at h
  exact h

theorem whiteNoise_coords_map_eq_infinitePi
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω (n : ℕ) => ω (unitSeq n)) =
      Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  rw [Measure.map_apply measurable_coords (MeasurableSet.pi s.countable_toSet fun i hi => ht i hi)]
  set e : Fin s.card ≃ s := s.equivFin.symm
  have he : Function.Injective (fun i : Fin s.card => (e i : ℕ)) :=
    Subtype.val_injective.comp e.injective
  have hpre : (fun (ω : WeakDual ℝ RapidDecrease) (n : ℕ) => ω (unitSeq n)) ⁻¹'
      (s : Set ℕ).pi t =
      (fun ω (i : Fin s.card) => ω (unitSeq (e i))) ⁻¹' Set.univ.pi (fun i => t (e i)) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_univ, true_implies]
    constructor
    · intro h i
      exact h _ (e i).2
    · intro h n hn
      simpa using h (e.symm ⟨n, hn⟩)
  rw [hpre, ← Measure.map_apply (measurable_pi_iff.2 fun i => WeakDual.measurable_eval _)
    (MeasurableSet.univ_pi fun i => ht _ (e i).2), map_evalAt_unitSeq hν he, Measure.pi_pi,
    ← Finset.prod_coe_sort s]
  exact Fintype.prod_equiv e _ _ (fun _ => rfl)

theorem whiteNoise_coord_map (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg))
    (n : ℕ) : ν.map (fun ω => ω (unitSeq n)) = gaussianReal 0 1 := by
  have h := congrArg (fun P : Measure (ℕ → ℝ) => P.map (fun x => x n))
    (whiteNoise_coords_map_eq_infinitePi hν)
  rwa [Measure.map_map (measurable_pi_apply n) measurable_coords,
    Measure.infinitePi_map_eval] at h

theorem whiteNoise_coords_iIndepFun
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    iIndepFun (fun (n : ℕ) (ω : WeakDual ℝ RapidDecrease) => ω (unitSeq n)) ν := by
  have := isProbabilityMeasure_of_extends hν
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => WeakDual.measurable_eval _)]
  simp_rw [whiteNoise_coord_map hν]
  exact whiteNoise_coords_map_eq_infinitePi hν

theorem whiteNoise_coords_exists :
    ∃ ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg) ∧
      ν.map (fun ω (n : ℕ) => ω (unitSeq n)) =
        Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) ∧
      iIndepFun (fun (n : ℕ) (ω : WeakDual ℝ RapidDecrease) => ω (unitSeq n)) ν := by
  obtain ⟨ν, hp, hν, -⟩ := whiteNoise_exists
  exact ⟨ν, hp, hν, whiteNoise_coords_map_eq_infinitePi hν, whiteNoise_coords_iIndepFun hν⟩

theorem not_summable_const_one_nnreal : ¬ Summable (fun _ : ℕ => (1 : ℝ≥0)) := by
  intro h
  have h' : Summable (fun _ : ℕ => (1 : ℝ)) := by
    have := NNReal.summable_coe.2 h
    simpa using this
  exact one_ne_zero ((summable_const_iff (1 : ℝ)).1 h')

theorem whiteNoise_coords_ae_not_memℓp
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ∀ᵐ ω ∂ν, ¬ Memℓp (fun n => ω (unitSeq n)) 2 := by
  have h := EllTwoGaussian.ae_not_memℓp_productGaussian (fun _ => 1)
    not_summable_const_one_nnreal
  have h2 : EllTwoGaussian.productGaussian (fun _ => 1) =
      ν.map (fun ω (n : ℕ) => ω (unitSeq n)) := by
    rw [whiteNoise_coords_map_eq_infinitePi hν, EllTwoGaussian.productGaussian]
  rw [h2] at h
  exact ae_of_ae_map measurable_coords.aemeasurable h

theorem whiteNoise_undamped_toEll2_eq_dirac
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω => EllTwoGaussian.toEll2 (fun n => ω (unitSeq n))) = Measure.dirac 0 := by
  have := isProbabilityMeasure_of_extends hν
  have h : (fun ω : WeakDual ℝ RapidDecrease => EllTwoGaussian.toEll2 (fun n => ω (unitSeq n)))
      =ᵐ[ν] fun _ => (0 : EllTwoGaussian.Ell2) := by
    filter_upwards [whiteNoise_coords_ae_not_memℓp hν] with ω hω
    simp [EllTwoGaussian.toEll2, hω]
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

def scaledVar (c : ℕ → ℝ) (n : ℕ) : ℝ≥0 := ⟨c n ^ 2, sq_nonneg _⟩

@[simp] theorem coe_scaledVar (c : ℕ → ℝ) (n : ℕ) : (scaledVar c n : ℝ) = c n ^ 2 := rfl

theorem summable_scaledVar_iff (c : ℕ → ℝ) :
    Summable (scaledVar c) ↔ Summable (fun n => c n ^ 2) := by
  rw [← NNReal.summable_coe]
  rfl

theorem measurable_scaledCoords (c : ℕ → ℝ) :
    Measurable (fun (ω : WeakDual ℝ RapidDecrease) (n : ℕ) => c n * ω (unitSeq n)) :=
  measurable_pi_iff.2 fun _ => (WeakDual.measurable_eval _).const_mul _

theorem whiteNoise_scaled_coords_map
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ) :
    ν.map (fun ω (n : ℕ) => c n * ω (unitSeq n)) =
      EllTwoGaussian.productGaussian (scaledVar c) := by
  have hD : Measurable (fun (y : ℕ → ℝ) (n : ℕ) => c n * y n) := by fun_prop
  have hcomp : (fun ω (n : ℕ) => c n * ω (unitSeq n)) =
      (fun (y : ℕ → ℝ) (n : ℕ) => c n * y n) ∘
        (fun (ω : WeakDual ℝ RapidDecrease) (n : ℕ) => ω (unitSeq n)) := rfl
  rw [hcomp, ← Measure.map_map hD measurable_coords, whiteNoise_coords_map_eq_infinitePi hν,
    Measure.infinitePi_map_pi _ (f := fun (n : ℕ) (x : ℝ) => c n * x)
      (fun n => measurable_const_mul _), EllTwoGaussian.productGaussian]
  congr 1
  funext n
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  rfl

theorem whiteNoise_scaled_ae_memℓp
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ)
    (hc : Summable (fun n => c n ^ 2)) :
    ∀ᵐ ω ∂ν, Memℓp (fun n : ℕ => c n * ω (unitSeq n)) 2 := by
  have h1 : ∀ᵐ y ∂(ν.map (fun ω (n : ℕ) => c n * ω (unitSeq n))), Memℓp y 2 := by
    rw [whiteNoise_scaled_coords_map hν c]
    exact EllTwoGaussian.ae_memℓp_productGaussian _ ((summable_scaledVar_iff c).2 hc)
  exact ae_of_ae_map (measurable_scaledCoords c).aemeasurable h1

theorem whiteNoise_scaled_ae_not_memℓp
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ)
    (hc : ¬ Summable (fun n => c n ^ 2)) :
    ∀ᵐ ω ∂ν, ¬ Memℓp (fun n : ℕ => c n * ω (unitSeq n)) 2 := by
  have h1 : ∀ᵐ y ∂(ν.map (fun ω (n : ℕ) => c n * ω (unitSeq n))), ¬ Memℓp y 2 := by
    rw [whiteNoise_scaled_coords_map hν c]
    exact EllTwoGaussian.ae_not_memℓp_productGaussian _
      (fun h => hc ((summable_scaledVar_iff c).1 h))
  exact ae_of_ae_map (measurable_scaledCoords c).aemeasurable h1

theorem whiteNoise_scaled_ae_memℓp_iff
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ) :
    (∀ᵐ ω ∂ν, Memℓp (fun n : ℕ => c n * ω (unitSeq n)) 2) ↔ Summable (fun n => c n ^ 2) := by
  refine ⟨fun h => ?_, whiteNoise_scaled_ae_memℓp hν c⟩
  by_contra hs
  have hF : ∀ᵐ _ ∂ν, False := by
    filter_upwards [h, whiteNoise_scaled_ae_not_memℓp hν c hs] with ω h1 h2
    exact h2 h1
  have := isProbabilityMeasure_of_extends hν
  exact IsProbabilityMeasure.ne_zero ν (ae_eq_bot.1 (eventually_false_iff_eq_bot.1 hF))

theorem whiteNoise_scaled_law_eq_dirac
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ)
    (hc : ¬ Summable (fun n => c n ^ 2)) :
    ν.map (fun ω => EllTwoGaussian.toEll2 (fun n => c n * ω (unitSeq n))) =
      Measure.dirac 0 := by
  have := isProbabilityMeasure_of_extends hν
  have h : (fun ω : WeakDual ℝ RapidDecrease =>
      EllTwoGaussian.toEll2 (fun n => c n * ω (unitSeq n))) =ᵐ[ν]
        fun _ => (0 : EllTwoGaussian.Ell2) := by
    filter_upwards [whiteNoise_scaled_ae_not_memℓp hν c hc] with ω hω
    simp [EllTwoGaussian.toEll2, hω]
  rw [Measure.map_congr h, Measure.map_const, measure_univ, one_smul]

theorem whiteNoise_scaled_law
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ) :
    ν.map (fun ω => EllTwoGaussian.toEll2 (fun n => c n * ω (unitSeq n))) =
      EllTwoGaussian.ell2Gaussian (scaledVar c) := by
  by_cases hc : Summable (fun n => c n ^ 2)
  · have hf := (measurable_scaledCoords c).aemeasurable (μ := ν)
    have hg : AEMeasurable EllTwoGaussian.toEll2
        (ν.map (fun ω (n : ℕ) => c n * ω (unitSeq n))) := by
      rw [whiteNoise_scaled_coords_map hν c]
      exact EllTwoGaussian.aemeasurable_toEll2 _ ((summable_scaledVar_iff c).2 hc)
    rw [EllTwoGaussian.ell2Gaussian, ← whiteNoise_scaled_coords_map hν c,
      AEMeasurable.map_map_of_aemeasurable hg hf]
    rfl
  · rw [whiteNoise_scaled_law_eq_dirac hν c hc,
      EllTwoGaussian.ell2Gaussian_eq_dirac_of_not_summable _
        (fun h => hc ((summable_scaledVar_iff c).1 h))]

theorem whiteNoise_scaled_gaussianCharFunctionHolds
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (c : ℕ → ℝ)
    (hc : Summable (fun n => c n ^ 2)) :
    GaussianCharFunctionHolds (0 : EllTwoGaussian.Ell2)
      (EllTwoGaussian.diagCovariance (scaledVar c) ((summable_scaledVar_iff c).2 hc))
      (ν.map (fun ω => EllTwoGaussian.toEll2 (fun n => c n * ω (unitSeq n)))) := by
  rw [whiteNoise_scaled_law hν c]
  exact EllTwoGaussian.gaussianCharFunctionHolds_ell2 _ _

def dampedVar (n : ℕ) : ℝ≥0 := (((n : ℝ≥0) + 1) ^ 2)⁻¹

theorem coe_dampedVar (n : ℕ) : (dampedVar n : ℝ) = (((n : ℝ) + 1) ^ 2)⁻¹ := by
  simp [dampedVar]

theorem scaledVar_damped : scaledVar (fun n => ((n : ℝ) + 1)⁻¹) = dampedVar := by
  funext n
  apply NNReal.eq
  rw [coe_scaledVar, coe_dampedVar, inv_pow]

theorem summable_damped_sq : Summable (fun n : ℕ => (((n : ℝ) + 1)⁻¹) ^ 2) := by
  simp_rw [inv_pow]
  exact RapidDecrease.summable_inv_succ_sq

theorem summable_dampedVar : Summable dampedVar := by
  rw [← scaledVar_damped, summable_scaledVar_iff]
  exact summable_damped_sq

theorem whiteNoise_damped_coords_map
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω (n : ℕ) => ((n : ℝ) + 1)⁻¹ * ω (unitSeq n)) =
      EllTwoGaussian.productGaussian dampedVar := by
  rw [← scaledVar_damped]
  exact whiteNoise_scaled_coords_map hν _

theorem whiteNoise_weighted_ae_memℓp
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ∀ᵐ ω ∂ν, Memℓp (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * ω (unitSeq n)) 2 :=
  whiteNoise_scaled_ae_memℓp hν _ summable_damped_sq

theorem whiteNoise_weighted_law
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω => EllTwoGaussian.toEll2 (fun n => ((n : ℝ) + 1)⁻¹ * ω (unitSeq n))) =
      EllTwoGaussian.ell2Gaussian dampedVar := by
  rw [← scaledVar_damped]
  exact whiteNoise_scaled_law hν _

theorem hasSum_dampedVar : HasSum (fun n => (dampedVar n : ℝ)) (Real.pi ^ 2 / 6) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero] at h
  convert h using 1
  funext n
  rw [coe_dampedVar]
  push_cast
  ring

theorem whiteNoise_weighted_meanEnergy
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ∫⁻ x, ((‖x‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(ν.map
      (fun ω => EllTwoGaussian.toEll2 (fun n => ((n : ℝ) + 1)⁻¹ * ω (unitSeq n)))) =
      ENNReal.ofReal (Real.pi ^ 2 / 6) := by
  rw [whiteNoise_weighted_law hν,
    EllTwoGaussian.lintegral_nnnorm_sq_ell2Gaussian _ summable_dampedVar]
  have hc : (fun n => (dampedVar n : ℝ≥0∞)) = fun n => ENNReal.ofReal (dampedVar n : ℝ) := by
    funext n
    rw [ENNReal.ofReal_coe_nnreal]
  rw [hc, ← ENNReal.ofReal_tsum_of_nonneg (fun n => NNReal.coe_nonneg _)
    hasSum_dampedVar.summable, hasSum_dampedVar.tsum_eq]

theorem gaussianReal_zero_one_ne_dirac_zero : gaussianReal 0 1 ≠ Measure.dirac (0 : ℝ) := by
  intro h
  rw [← gaussianReal_zero_var] at h
  have h4 := congrArg (fun P : Measure ℝ => Var[fun x => x; P]) h
  simp only [variance_fun_id_gaussianReal] at h4
  norm_num at h4

theorem dirac_zero_coords_ne_infinitePi :
    (Measure.dirac (0 : WeakDual ℝ RapidDecrease)).map (fun ω (n : ℕ) => ω (unitSeq n)) ≠
      Measure.infinitePi (fun _ : ℕ => gaussianReal 0 1) := by
  intro h
  have h2 := congrArg (fun P : Measure (ℕ → ℝ) => P.map (fun x => x 0)) h
  rw [Measure.map_map (measurable_pi_apply 0) measurable_coords, Measure.infinitePi_map_eval,
    Measure.map_dirac' ((measurable_pi_apply 0).comp measurable_coords)] at h2
  apply gaussianReal_zero_one_ne_dirac_zero
  rw [← h2]
  rfl

theorem whiteNoise_coords_map_ne_infinitePi_two
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω (n : ℕ) => ω (unitSeq n)) ≠
      Measure.infinitePi (fun _ : ℕ => gaussianReal 0 2) := by
  intro h
  have h2 := congrArg (fun P : Measure (ℕ → ℝ) => P.map (fun x => x 0)) h
  rw [Measure.map_map (measurable_pi_apply 0) measurable_coords,
    Measure.infinitePi_map_eval] at h2
  have h3 : ν.map (fun ω => ω (unitSeq 0)) = gaussianReal 0 2 := h2
  rw [whiteNoise_coord_map hν] at h3
  have h4 := congrArg (fun P : Measure ℝ => Var[fun x => x; P]) h3
  simp only [variance_fun_id_gaussianReal] at h4
  norm_num at h4

theorem whiteNoise_damped_coords_map_ne_unsquared
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω (n : ℕ) => ((n : ℝ) + 1)⁻¹ * ω (unitSeq n)) ≠
      EllTwoGaussian.productGaussian (fun n => ((n : ℝ≥0) + 1)⁻¹) := by
  rw [whiteNoise_damped_coords_map hν]
  intro h
  have h2 := congrArg (fun P : Measure (ℕ → ℝ) => P.map (fun x => x 1)) h
  simp only [EllTwoGaussian.productGaussian, Measure.infinitePi_map_eval] at h2
  have h4 := congrArg (fun P : Measure ℝ => Var[fun x => x; P]) h2
  simp only [variance_fun_id_gaussianReal, coe_dampedVar] at h4
  norm_num at h4

theorem whiteNoise_weighted_law_ne_dirac
    (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω => EllTwoGaussian.toEll2 (fun n => ((n : ℝ) + 1)⁻¹ * ω (unitSeq n))) ≠
      Measure.dirac 0 := by
  rw [whiteNoise_weighted_law hν]
  intro h
  have h1 := EllTwoGaussian.gaussianCharFunctionHolds_ell2 dampedVar summable_dampedVar
  rw [h] at h1
  exact EllTwoGaussian.not_gaussianCharFunctionHolds_dirac dampedVar summable_dampedVar
    (by simp [dampedVar]) h1

example : ell2Cov (unitSeq 3) (unitSeq 3) = 1 := by rw [ell2Cov_unitSeq]; simp
example : ell2Cov (unitSeq 2) (unitSeq 5) = 0 := by rw [ell2Cov_unitSeq]; simp

example : bilinGram ell2Cov (fun i : Fin 3 => unitSeq i) = 1 :=
  bilinGram_unitSeq Fin.val_injective

example : (dampedVar 1 : ℝ) = 1 / 4 := by rw [coe_dampedVar]; norm_num

example (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    IndepFun (fun ω : WeakDual ℝ RapidDecrease => ω (unitSeq 0))
      (fun ω => ω (unitSeq 1)) ν :=
  (whiteNoise_coords_iIndepFun hν).indepFun (by decide)

example (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ν.map (fun ω => ω (unitSeq 7)) = gaussianReal 0 1 :=
  whiteNoise_coord_map hν 7

example (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ∀ᵐ ω ∂ν, Memℓp (fun n : ℕ => ((1 : ℝ) / 2) ^ n * ω (unitSeq n)) 2 := by
  refine (whiteNoise_scaled_ae_memℓp_iff hν _).2 ?_
  simp_rw [← pow_mul]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num) |>.comp_injective
    (fun a b h => by simpa using h)

end PhysProof.RapidDecreaseWhiteNoise

namespace PhysProof.RapidDecreaseWhiteNoise

assert_no_sorry whiteNoise_coords_map_eq_infinitePi
assert_no_sorry whiteNoise_weighted_law

assert_pure_kernel ell2Cov_unitSeq
assert_pure_kernel bilinGram_unitSeq
assert_pure_kernel bilinGram_unitSeq_const_ne_one
assert_pure_kernel gaussianVec_one_eq_pi
assert_pure_kernel isProbabilityMeasure_of_extends
assert_pure_kernel measurable_coords
assert_pure_kernel map_evalAt_unitSeq
assert_pure_kernel whiteNoise_coords_map_eq_infinitePi
assert_pure_kernel whiteNoise_coord_map
assert_pure_kernel whiteNoise_coords_iIndepFun
assert_pure_kernel whiteNoise_coords_exists
assert_pure_kernel not_summable_const_one_nnreal
assert_pure_kernel whiteNoise_coords_ae_not_memℓp
assert_pure_kernel whiteNoise_undamped_toEll2_eq_dirac
assert_pure_kernel scaledVar
assert_pure_kernel coe_scaledVar
assert_pure_kernel summable_scaledVar_iff
assert_pure_kernel measurable_scaledCoords
assert_pure_kernel whiteNoise_scaled_coords_map
assert_pure_kernel whiteNoise_scaled_ae_memℓp
assert_pure_kernel whiteNoise_scaled_ae_not_memℓp
assert_pure_kernel whiteNoise_scaled_ae_memℓp_iff
assert_pure_kernel whiteNoise_scaled_law
assert_pure_kernel whiteNoise_scaled_law_eq_dirac
assert_pure_kernel whiteNoise_scaled_gaussianCharFunctionHolds
assert_pure_kernel dampedVar
assert_pure_kernel coe_dampedVar
assert_pure_kernel scaledVar_damped
assert_pure_kernel summable_damped_sq
assert_pure_kernel summable_dampedVar
assert_pure_kernel whiteNoise_damped_coords_map
assert_pure_kernel whiteNoise_weighted_ae_memℓp
assert_pure_kernel whiteNoise_weighted_law
assert_pure_kernel hasSum_dampedVar
assert_pure_kernel whiteNoise_weighted_meanEnergy
assert_pure_kernel gaussianReal_zero_one_ne_dirac_zero
assert_pure_kernel dirac_zero_coords_ne_infinitePi
assert_pure_kernel whiteNoise_coords_map_ne_infinitePi_two
assert_pure_kernel whiteNoise_damped_coords_map_ne_unsquared
assert_pure_kernel whiteNoise_weighted_law_ne_dirac

end PhysProof.RapidDecreaseWhiteNoise
