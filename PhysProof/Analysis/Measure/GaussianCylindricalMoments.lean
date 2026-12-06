import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Util.AssertNoSorry
import PhysProof.Analysis.Measure.GaussianCylindrical
import PhysProof.Analysis.Measure.RapidDecreaseWhiteNoise
import PhysProof.Util.AssertPureKernel

/-! Moments of a Minlos Gaussian on the weak dual and the Wiener isometry — Formalizes `not_memLp_id_top_gaussianReal`, `gaussianReal_singleton_ne_half`. -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal InnerProductSpace

namespace PhysProof

namespace GaussianCylindricalMoments

theorem not_memLp_id_top_gaussianReal {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ MemLp id ∞ (gaussianReal 0 v) := by
  intro h
  have hM : eLpNormEssSup id (gaussianReal 0 v) ≠ ∞ := by
    have := h.eLpNorm_ne_top
    rwa [eLpNorm_exponent_top aestronglyMeasurable_id] at this
  set M := eLpNormEssSup id (gaussianReal 0 v) with hMdef
  have hae : ∀ᵐ x ∂(volume : Measure ℝ), ‖x‖ₑ ≤ M :=
    (gaussianReal_absolutelyContinuous' 0 hv).ae_le ae_le_eLpNormEssSup
  have hnull : volume (Set.Ioi M.toReal) = 0 := by
    refine measure_mono_null (fun x (hx : M.toReal < x) => ?_) (ae_iff.1 hae)
    show ¬ ‖x‖ₑ ≤ M
    rw [not_le, Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_toReal hM]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hx |>.trans_le
      (le_abs_self x))).2 (hx.trans_le (le_abs_self x))
  rw [Real.volume_Ioi] at hnull
  exact ENNReal.top_ne_zero hnull

theorem gaussianReal_singleton_ne_half (m : ℝ) (v : ℝ≥0) (x : ℝ) :
    gaussianReal m v {x} ≠ 2⁻¹ := by
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var, Measure.dirac_apply' _ (measurableSet_singleton x)]
    by_cases hm : m = x
    · subst hm
      rw [Set.indicator_of_mem (Set.mem_singleton m), Pi.one_apply]
      intro h
      have h' := congrArg ENNReal.toReal h
      norm_num at h'
    · rw [Set.indicator_of_notMem (by simpa using hm)]
      exact fun h => absurd h.symm (by simp)
  · rw [gaussianReal_absolutelyContinuous m hv Real.volume_singleton]
    exact fun h => absurd h.symm (by simp)

end GaussianCylindricalMoments

open GaussianCylindricalMoments

section StrongDualOfWeakDual

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem WeakDual.exists_eq_eval_of_strongDual (L : StrongDual ℝ (WeakDual ℝ E)) :
    ∃ f : E, ∀ ω : WeakDual ℝ E, L ω = ω f := by
  obtain ⟨f, hf⟩ := LinearMap.dualEmbedding_surjective (topDualPairing ℝ E) L
  exact ⟨f, fun ω => by rw [← hf]; rfl⟩

end StrongDualOfWeakDual

namespace CylindricalMeasure

section Generic

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

theorem Extends.isProbabilityMeasure {ν : Measure (WeakDual ℝ E)} {μ : CylindricalMeasure E}
    (h : Extends ν μ) : IsProbabilityMeasure ν := by
  have h0 := h 0 (fun i => Fin.elim0 i)
  constructor
  have h1 : (ν.map (WeakDual.evalAt (fun i : Fin 0 => (Fin.elim0 i : E)))) Set.univ = 1 := by
    rw [h0]; exact measure_univ
  rwa [Measure.map_apply (WeakDual.measurable_evalAt _) MeasurableSet.univ,
    Set.preimage_univ] at h1

theorem Extends.map_eval {ν : Measure (WeakDual ℝ E)} {μ : CylindricalMeasure E}
    (h : Extends ν μ) (f : E) :
    ν.map (fun ω : WeakDual ℝ E => ω f) =
      (μ.marginal 1 (fun _ => f)).map (fun v : Fin 1 → ℝ => v 0) := by
  rw [← h 1 (fun _ => f), Measure.map_map (measurable_pi_apply 0)
    (WeakDual.measurable_evalAt _)]
  rfl

theorem Extends.integral_eval {ν : Measure (WeakDual ℝ E)} {μ : CylindricalMeasure E}
    (h : Extends ν μ) (f : E) :
    ∫ ω, ω f ∂ν = ∫ v, v 0 ∂(μ.marginal 1 (fun _ => f)) := by
  rw [← h 1 (fun _ => f), integral_map (WeakDual.measurable_evalAt _).aemeasurable
    (continuous_apply 0).aestronglyMeasurable]
  rfl

theorem Extends.integral_eval_mul_eval {ν : Measure (WeakDual ℝ E)} {μ : CylindricalMeasure E}
    (h : Extends ν μ) (f g : E) :
    ∫ ω, ω f * ω g ∂ν = μ.twoPoint f g := by
  unfold twoPoint
  rw [← h 2 ![f, g], integral_map (f := fun v : Fin 2 → ℝ => v 0 * v 1)
    (WeakDual.measurable_evalAt _).aemeasurable (by fun_prop)]
  rfl

theorem Extends.memLp_eval_iff {ν : Measure (WeakDual ℝ E)} {μ : CylindricalMeasure E}
    (h : Extends ν μ) (f : E) (p : ℝ≥0∞) :
    MemLp (fun ω : WeakDual ℝ E => ω f) p ν ↔
      MemLp id p ((μ.marginal 1 (fun _ => f)).map (fun v : Fin 1 → ℝ => v 0)) := by
  rw [← h.map_eval f, memLp_map_measure_iff aestronglyMeasurable_id
    (WeakDual.measurable_eval f).aemeasurable]
  rfl

end Generic

section Gaussian

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
variable (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f) (hpos : ∀ f, 0 ≤ B f f)

theorem map_eval_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    ν.map (fun ω : WeakDual ℝ E => ω f) = gaussianReal 0 (B f f).toNNReal := by
  rw [hν.map_eval, gaussian_marginal_one, Measure.map_map (measurable_pi_apply 0)
    (by fun_prop)]
  rw [show ((fun v : Fin 1 → ℝ => v 0) ∘ fun x (_ : Fin 1) => x) = id from rfl, Measure.map_id]

theorem memLp_eval_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) {p : ℝ≥0∞} (hp : p ≠ ∞) :
    MemLp (fun ω : WeakDual ℝ E => ω f) p ν := by
  have h := memLp_id_gaussianReal' (μ := 0) (v := (B f f).toNNReal) p hp
  rw [← map_eval_of_extends_gaussian B hsymm hpos hν f] at h
  exact (memLp_map_measure_iff aestronglyMeasurable_id
    (WeakDual.measurable_eval f).aemeasurable).1 h

theorem integral_eval_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) : ∫ ω, ω f ∂ν = 0 := by
  have h := integral_map (μ := ν) (WeakDual.measurable_eval f).aemeasurable
    (f := fun x : ℝ => x) aestronglyMeasurable_id
  rw [map_eval_of_extends_gaussian B hsymm hpos hν f, integral_id_gaussianReal] at h
  exact h.symm

theorem integral_eval_mul_eval_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f g : E) :
    ∫ ω, ω f * ω g ∂ν = B f g := by
  rw [hν.integral_eval_mul_eval, gaussian_twoPoint]

theorem integral_eval_sq_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    ∫ ω, (ω f) ^ 2 ∂ν = B f f := by
  simp_rw [sq]
  exact integral_eval_mul_eval_of_extends_gaussian B hsymm hpos hν f f

theorem not_memLp_eval_top_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) {f : E} (hf : B f f ≠ 0) :
    ¬ MemLp (fun ω : WeakDual ℝ E => ω f) ∞ ν := by
  intro h
  have h' : MemLp id ∞ (ν.map fun ω : WeakDual ℝ E => ω f) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (WeakDual.measurable_eval f).aemeasurable).2 h
  rw [map_eval_of_extends_gaussian B hsymm hpos hν f] at h'
  refine not_memLp_id_top_gaussianReal ?_ h'
  rw [Ne, Real.toNNReal_eq_zero, not_le]
  exact lt_of_le_of_ne (hpos f) (Ne.symm hf)

theorem isGaussian_of_extends_gaussian {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) : IsGaussian ν := by
  have := hν.isProbabilityMeasure
  refine ⟨fun L => ?_⟩
  obtain ⟨f, hf⟩ := WeakDual.exists_eq_eval_of_strongDual L
  have hL : (⇑L : WeakDual ℝ E → ℝ) = fun ω => ω f := funext hf
  have hmean : ∫ ω, L ω ∂ν = 0 := by
    simp only [hf]; exact integral_eval_of_extends_gaussian B hsymm hpos hν f
  have hvar : Var[⇑L; ν] = B f f := by
    rw [hL]
    have h := variance_map (X := (id : ℝ → ℝ)) (μ := ν) (Y := fun ω : WeakDual ℝ E => ω f)
      (by rw [map_eval_of_extends_gaussian B hsymm hpos hν f]; exact aemeasurable_id)
      (WeakDual.measurable_eval f).aemeasurable
    rw [map_eval_of_extends_gaussian B hsymm hpos hν f, variance_id_gaussianReal] at h
    rw [← Function.id_comp (fun ω : WeakDual ℝ E => ω f), ← h, Real.coe_toNNReal _ (hpos f)]
  rw [hmean, hvar, hL, map_eval_of_extends_gaussian B hsymm hpos hν f]

end Gaussian

section Wiener

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

def evalToLp (ν : Measure (WeakDual ℝ E))
    (hL2 : ∀ f : E, MemLp (fun ω : WeakDual ℝ E => ω f) 2 ν) : E →ₗ[ℝ] Lp ℝ 2 ν where
  toFun f := (hL2 f).toLp (fun ω => ω f)
  map_add' f g := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => by simp)
  map_smul' c f := by
    rw [← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (ae_of_all _ fun ω => by simp)

theorem evalToLp_ae_eq (ν : Measure (WeakDual ℝ E))
    (hL2 : ∀ f : E, MemLp (fun ω : WeakDual ℝ E => ω f) 2 ν) (f : E) :
    evalToLp ν hL2 f =ᵐ[ν] fun ω => ω f :=
  (hL2 f).coeFn_toLp

theorem inner_evalToLp (ν : Measure (WeakDual ℝ E))
    (hL2 : ∀ f : E, MemLp (fun ω : WeakDual ℝ E => ω f) 2 ν) (f g : E) :
    ⟪evalToLp ν hL2 f, evalToLp ν hL2 g⟫_ℝ = ∫ ω, ω f * ω g ∂ν := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [evalToLp_ae_eq ν hL2 f, evalToLp_ae_eq ν hL2 g] with ω hf hg
  rw [Real.inner_apply, hf, hg]

variable (B : LinearMap.BilinForm ℝ E) (hsymm : ∀ f g, B f g = B g f) (hpos : ∀ f, 0 ≤ B f f)

def wienerMap {ν : Measure (WeakDual ℝ E)} (hν : Extends ν (gaussian B hsymm hpos)) :
    E →ₗ[ℝ] Lp ℝ 2 ν :=
  evalToLp ν fun f => memLp_eval_of_extends_gaussian B hsymm hpos hν f (by norm_num)

theorem wienerMap_ae_eq {ν : Measure (WeakDual ℝ E)} (hν : Extends ν (gaussian B hsymm hpos))
    (f : E) : wienerMap B hsymm hpos hν f =ᵐ[ν] fun ω => ω f :=
  evalToLp_ae_eq ν _ f

theorem inner_wienerMap {ν : Measure (WeakDual ℝ E)} (hν : Extends ν (gaussian B hsymm hpos))
    (f g : E) : ⟪wienerMap B hsymm hpos hν f, wienerMap B hsymm hpos hν g⟫_ℝ = B f g := by
  rw [wienerMap, inner_evalToLp, integral_eval_mul_eval_of_extends_gaussian B hsymm hpos hν]

theorem norm_wienerMap_sq {ν : Measure (WeakDual ℝ E)} (hν : Extends ν (gaussian B hsymm hpos))
    (f : E) : ‖wienerMap B hsymm hpos hν f‖ ^ 2 = B f f := by
  rw [← real_inner_self_eq_norm_sq, inner_wienerMap]

theorem norm_wienerMap {ν : Measure (WeakDual ℝ E)} (hν : Extends ν (gaussian B hsymm hpos))
    (f : E) : ‖wienerMap B hsymm hpos hν f‖ = Real.sqrt (B f f) := by
  rw [← norm_wienerMap_sq B hsymm hpos hν f, Real.sqrt_sq (norm_nonneg _)]

theorem norm_wienerMap_sub_sq {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f g : E) :
    ‖wienerMap B hsymm hpos hν f - wienerMap B hsymm hpos hν g‖ ^ 2 = B (f - g) (f - g) := by
  rw [← map_sub, norm_wienerMap_sq]

theorem wienerMap_eq_zero_iff {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) (f : E) :
    wienerMap B hsymm hpos hν f = 0 ↔ B f f = 0 := by
  rw [← norm_eq_zero, norm_wienerMap, Real.sqrt_eq_zero (hpos f)]

theorem injective_wienerMap_iff {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) :
    Function.Injective (wienerMap B hsymm hpos hν) ↔ ∀ f, B f f = 0 → f = 0 := by
  rw [injective_iff_map_eq_zero]
  simp only [wienerMap_eq_zero_iff B hsymm hpos hν]

theorem continuous_wienerMap_iff [IsTopologicalAddGroup E] {ν : Measure (WeakDual ℝ E)}
    (hν : Extends ν (gaussian B hsymm hpos)) :
    Continuous (wienerMap B hsymm hpos hν) ↔ Continuous fun f => B f f := by
  constructor
  · intro hW
    have : (fun f => B f f) = fun f => ‖wienerMap B hsymm hpos hν f‖ ^ 2 :=
      funext fun f => (norm_wienerMap_sq B hsymm hpos hν f).symm
    rw [this]
    exact (continuous_norm.comp hW).pow 2
  · intro hQ
    refine continuous_of_continuousAt_zero (wienerMap B hsymm hpos hν) ?_
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    have h0 : Real.sqrt (B 0 0) = 0 := by simp
    have h := (hQ.sqrt).tendsto 0
    rw [h0] at h
    refine h.congr fun f => ?_
    rw [norm_wienerMap]

end Wiener

section RealLine

theorem norm_wienerMap_real {c : ℝ} (hc : 0 ≤ c) {ν : Measure (WeakDual ℝ ℝ)}
    (hν : Extends ν (gaussian (scaledMul c) (scaledMul_symm c) (scaledMul_nonneg hc))) (x : ℝ) :
    ‖wienerMap _ _ _ hν x‖ = Real.sqrt c * |x| := by
  rw [norm_wienerMap, scaledMul_apply, Real.sqrt_mul hc, Real.sqrt_mul_self_eq_abs]

theorem exists_wienerMap_real {c : ℝ} (hc : 0 < c) :
    ∃ ν : Measure (WeakDual ℝ ℝ), IsProbabilityMeasure ν ∧
      ∃ hν : Extends ν (gaussian (scaledMul c) (scaledMul_symm c) (scaledMul_nonneg hc.le)),
        ∀ x : ℝ, ‖wienerMap _ _ _ hν x‖ = Real.sqrt c * |x| := by
  obtain ⟨ν, hprob, hν, -, -⟩ := minlos_gaussian_real hc
  exact ⟨ν, hprob, hν, norm_wienerMap_real hc.le hν⟩

theorem norm_wienerMap_real_four {ν : Measure (WeakDual ℝ ℝ)}
    (hν : Extends ν (gaussian (scaledMul 4) (scaledMul_symm 4)
      (scaledMul_nonneg (by norm_num)))) :
    ‖wienerMap _ _ _ hν 1‖ = 2 ∧ ‖wienerMap _ _ _ hν 1‖ ≠ scaledMul 4 1 1 := by
  have h2 : ‖wienerMap _ _ _ hν 1‖ = 2 := by
    rw [norm_wienerMap_real (by norm_num) hν, abs_one, mul_one,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨h2, ?_⟩
  rw [h2, scaledMul_apply]
  norm_num

theorem integral_eval_mul_eval_dirac_ne :
    ∫ ω, ω 1 * ω 1 ∂(Measure.dirac (0 : WeakDual ℝ ℝ)) ≠ scaledMul 1 1 1 := by
  have hf : StronglyMeasurable (fun ω : WeakDual ℝ ℝ => ω 1 * ω 1) :=
    ((WeakDual.measurable_eval (1 : ℝ)).mul (WeakDual.measurable_eval (1 : ℝ))).stronglyMeasurable
  rw [integral_dirac' _ _ hf, scaledMul_apply]
  change (0 : ℝ) * 0 ≠ 1 * (1 * 1)
  norm_num

theorem not_forall_norm_wienerMap_eq_variance :
    ¬ ∀ (ν : Measure (WeakDual ℝ ℝ))
      (hν : Extends ν (gaussian (scaledMul 4) (scaledMul_symm 4)
        (scaledMul_nonneg (by norm_num)))),
      ‖wienerMap _ _ _ hν 1‖ = scaledMul 4 1 1 := by
  intro h
  obtain ⟨ν, -, hν, -, -⟩ := minlos_gaussian_real (c := 4) (by norm_num)
  exact (norm_wienerMap_real_four hν).2 (h ν hν)

theorem not_forall_integral_eval_mul_eval_eq :
    ¬ ∀ (ν : Measure (WeakDual ℝ ℝ)) [IsProbabilityMeasure ν],
      ∫ ω, ω 1 * ω 1 ∂ν = scaledMul 1 1 1 := by
  intro h
  exact integral_eval_mul_eval_dirac_ne (h (Measure.dirac 0))

theorem not_isGaussian_two_point :
    IsProbabilityMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : WeakDual ℝ ℝ) +
        Measure.dirac (StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)))) ∧
      ¬ IsGaussian ((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : WeakDual ℝ ℝ) +
        Measure.dirac (StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)))) := by
  refine ⟨⟨?_⟩, fun h => ?_⟩
  · rw [Measure.smul_apply, Measure.add_apply, measure_univ, measure_univ, one_add_one_eq_two,
      smul_eq_mul, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  set L : StrongDual ℝ (WeakDual ℝ ℝ) :=
    ⟨(topDualPairing ℝ ℝ).flip 1, WeakBilin.eval_continuous _ 1⟩ with hLdef
  have hmeas : Measurable (L : WeakDual ℝ ℝ → ℝ) := WeakDual.measurable_eval (1 : ℝ)
  have hmap := h.map_eq_gaussianReal L
  have h0 : (((2⁻¹ : ℝ≥0∞) • (Measure.dirac (0 : WeakDual ℝ ℝ) +
      Measure.dirac (StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)))).map L) {0} = 2⁻¹ := by
    rw [Measure.map_smul _ hmeas.aemeasurable, Measure.map_add _ _ hmeas,
      Measure.map_dirac' hmeas, Measure.map_dirac' hmeas]
    have hL0 : L 0 = 0 := map_zero L
    have hL1 : L (StrongDual.toWeakDual (ContinuousLinearMap.id ℝ ℝ)) = 1 := rfl
    rw [hL0, hL1, Measure.smul_apply, Measure.add_apply,
      Measure.dirac_apply_of_mem (Set.mem_singleton 0),
      Measure.dirac_apply' _ (measurableSet_singleton 0),
      Set.indicator_of_notMem (by norm_num)]
    simp
  rw [hmap] at h0
  exact gaussianReal_singleton_ne_half _ _ 0 h0

end RealLine

section WhiteNoise

open RapidDecrease

theorem ell2Cov_unitSeq (n m : ℕ) :
    ell2Cov (unitSeq n) (unitSeq m) = if n = m then 1 else 0 := by
  rw [ell2Cov_apply, weightLp_unitSeq, weightLp_unitSeq]
  simp only [rapidWeight, pow_zero, one_smul]
  exact inner_single_single n m

variable {ν : Measure (WeakDual ℝ RapidDecrease)}
  (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg))
include hν

theorem norm_wienerMap_whiteNoise (f : RapidDecrease) :
    ‖wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν f‖ = ‖weightLp 0 f‖ := by
  rw [norm_wienerMap, ell2Cov_self, rapidSeminorm_apply, Real.sqrt_sq (norm_nonneg _)]

theorem norm_wienerMap_whiteNoise_sq_eq_tsum (f : RapidDecrease) :
    ‖wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν f‖ ^ 2 = ∑' n, f.seq n ^ 2 := by
  rw [norm_wienerMap_sq, ell2Cov_eq_tsum]
  simp only [sq]

theorem dist_wienerMap_whiteNoise (f g : RapidDecrease) :
    ‖wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν f -
        wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν g‖ = ‖weightLp 0 f - weightLp 0 g‖ := by
  rw [← map_sub, ← map_sub, norm_wienerMap_whiteNoise hν]

theorem wienerMap_whiteNoise_eq_zero_iff (f : RapidDecrease) :
    wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν f = 0 ↔ f = 0 := by
  rw [← norm_eq_zero, norm_wienerMap_whiteNoise hν, ← rapidSeminorm_apply,
    rapidSeminorm_zero_eq_zero_iff]

theorem injective_wienerMap_whiteNoise :
    Function.Injective (wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν) :=
  (injective_iff_map_eq_zero _).2 fun f hf => (wienerMap_whiteNoise_eq_zero_iff hν f).1 hf

theorem continuous_wienerMap_whiteNoise :
    Continuous (wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν) :=
  (continuous_wienerMap_iff _ _ _ hν).2 continuous_ell2Cov_self

theorem orthonormal_wienerMap_unitSeq :
    Orthonormal ℝ (fun n => wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν (unitSeq n)) := by
  classical
  rw [orthonormal_iff_ite]
  intro i j
  rw [inner_wienerMap, ell2Cov_unitSeq]

theorem map_eval_unitSeq_whiteNoise (n : ℕ) :
    ν.map (fun ω : WeakDual ℝ RapidDecrease => ω (unitSeq n)) = gaussianReal 0 1 := by
  rw [map_eval_of_extends_gaussian _ _ _ hν, ell2Cov_unitSeq]
  simp

theorem isGaussian_whiteNoise : IsGaussian ν :=
  isGaussian_of_extends_gaussian _ _ _ hν

theorem not_finiteDimensional_L2_whiteNoise : ¬ FiniteDimensional ℝ (Lp ℝ 2 ν) := fun _ =>
  Module.Finite.not_linearIndependent_of_infinite _
    (orthonormal_wienerMap_unitSeq hν).linearIndependent

theorem norm_wienerMap_unitSeq_ne_rapidSeminorm_one :
    ‖wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν (unitSeq 1)‖ ≠
      rapidSeminorm 1 (unitSeq 1) := by
  rw [(orthonormal_wienerMap_unitSeq hν).1 1, rapidSeminorm_unitSeq]
  simp only [rapidWeight]
  norm_num

omit hν in
theorem whiteNoise_wienerIsometry :
    ∃ ν : Measure (WeakDual ℝ RapidDecrease), IsProbabilityMeasure ν ∧
      Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg) ∧
      ∃ W : RapidDecrease →L[ℝ] Lp ℝ 2 ν,
        (∀ f, W f =ᵐ[ν] fun ω => ω f) ∧
        (∀ f g, ‖W f - W g‖ = ‖weightLp 0 f - weightLp 0 g‖) ∧
        Orthonormal ℝ (fun n => W (unitSeq n)) := by
  obtain ⟨ν, hprob, hν, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  exact ⟨ν, hprob, hν, ⟨wienerMap _ _ _ hν, continuous_wienerMap_whiteNoise hν⟩,
    wienerMap_ae_eq _ _ _ hν, dist_wienerMap_whiteNoise hν, orthonormal_wienerMap_unitSeq hν⟩

omit hν in
theorem not_forall_memLp_eval_top_whiteNoise :
    ¬ ∀ (ν : Measure (WeakDual ℝ RapidDecrease))
      (_ : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)),
      MemLp (fun ω : WeakDual ℝ RapidDecrease => ω (unitSeq 0)) ∞ ν := by
  intro h
  obtain ⟨ν, -, hν, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  exact not_memLp_eval_top_of_extends_gaussian _ _ _ hν
    (by rw [ell2Cov_unitSeq]; norm_num) (h ν hν)

omit hν in
theorem not_forall_norm_wienerMap_whiteNoise_eq_weightLp_one :
    ¬ ∀ (ν : Measure (WeakDual ℝ RapidDecrease))
      (hν : Extends ν (gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) (f : RapidDecrease),
      ‖wienerMap ell2Cov ell2Cov_symm ell2Cov_nonneg hν f‖ = ‖weightLp 1 f‖ := by
  intro h
  obtain ⟨ν, -, hν, -⟩ := RapidDecreaseWhiteNoise.whiteNoise_exists
  exact norm_wienerMap_unitSeq_ne_rapidSeminorm_one hν (h ν hν (unitSeq 1))

end WhiteNoise

end CylindricalMeasure

example {ν : MeasureTheory.Measure (WeakDual ℝ ℝ)}
    (hν : CylindricalMeasure.Extends ν (CylindricalMeasure.gaussian
      (CylindricalMeasure.scaledMul 3) (CylindricalMeasure.scaledMul_symm 3)
      (CylindricalMeasure.scaledMul_nonneg (by norm_num)))) :
    ProbabilityTheory.IsGaussian ν ∧
      ν.map (fun ω : WeakDual ℝ ℝ => ω 2) = ProbabilityTheory.gaussianReal 0 12 := by
  refine ⟨CylindricalMeasure.isGaussian_of_extends_gaussian _ _ _ hν, ?_⟩
  rw [CylindricalMeasure.map_eval_of_extends_gaussian _ _ _ hν,
    CylindricalMeasure.scaledMul_apply]
  congr 1
  rw [show (3 : ℝ) * (2 * 2) = ((12 : ℝ≥0) : ℝ) by norm_num, Real.toNNReal_coe]

example {ν : MeasureTheory.Measure (WeakDual ℝ RapidDecrease)}
    (hν : CylindricalMeasure.Extends ν
      (CylindricalMeasure.gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ⟪CylindricalMeasure.wienerMap _ _ _ hν (RapidDecrease.unitSeq 3),
        CylindricalMeasure.wienerMap _ _ _ hν (RapidDecrease.unitSeq 5)⟫_ℝ = 0 ∧
      ‖CylindricalMeasure.wienerMap _ _ _ hν (RapidDecrease.unitSeq 3)‖ = 1 := by
  refine ⟨?_, (CylindricalMeasure.orthonormal_wienerMap_unitSeq hν).1 3⟩
  rw [CylindricalMeasure.inner_wienerMap, CylindricalMeasure.ell2Cov_unitSeq]
  norm_num

example {ν : MeasureTheory.Measure (WeakDual ℝ ℝ)}
    (hν : CylindricalMeasure.Extends ν (CylindricalMeasure.gaussian
      (CylindricalMeasure.scaledMul 2) (CylindricalMeasure.scaledMul_symm 2)
      (CylindricalMeasure.scaledMul_nonneg (by norm_num)))) :
    ∫ ω, ω 1 * ω 3 ∂ν = 6 := by
  rw [CylindricalMeasure.integral_eval_mul_eval_of_extends_gaussian _ _ _ hν,
    CylindricalMeasure.scaledMul_apply]
  norm_num

example {ν : MeasureTheory.Measure (WeakDual ℝ RapidDecrease)}
    (hν : CylindricalMeasure.Extends ν
      (CylindricalMeasure.gaussian ell2Cov ell2Cov_symm ell2Cov_nonneg)) :
    ¬ MeasureTheory.MemLp (fun ω : WeakDual ℝ RapidDecrease => ω (RapidDecrease.unitSeq 0)) ⊤ ν :=
  CylindricalMeasure.not_memLp_eval_top_of_extends_gaussian _ _ _ hν
    (by rw [CylindricalMeasure.ell2Cov_unitSeq]; norm_num)

assert_no_sorry CylindricalMeasure.Extends.integral_eval_mul_eval
assert_no_sorry CylindricalMeasure.wienerMap
assert_no_sorry CylindricalMeasure.whiteNoise_wienerIsometry
assert_no_sorry CylindricalMeasure.isGaussian_of_extends_gaussian

assert_pure_kernel GaussianCylindricalMoments.not_memLp_id_top_gaussianReal
assert_pure_kernel CylindricalMeasure.Extends.isProbabilityMeasure
assert_pure_kernel CylindricalMeasure.Extends.map_eval
assert_pure_kernel CylindricalMeasure.Extends.integral_eval
assert_pure_kernel CylindricalMeasure.Extends.integral_eval_mul_eval
assert_pure_kernel CylindricalMeasure.Extends.memLp_eval_iff
assert_pure_kernel CylindricalMeasure.map_eval_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.memLp_eval_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.integral_eval_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.integral_eval_mul_eval_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.integral_eval_sq_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.not_memLp_eval_top_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.evalToLp
assert_pure_kernel CylindricalMeasure.evalToLp_ae_eq
assert_pure_kernel CylindricalMeasure.inner_evalToLp
assert_pure_kernel CylindricalMeasure.wienerMap
assert_pure_kernel CylindricalMeasure.wienerMap_ae_eq
assert_pure_kernel CylindricalMeasure.inner_wienerMap
assert_pure_kernel CylindricalMeasure.norm_wienerMap_sq
assert_pure_kernel CylindricalMeasure.norm_wienerMap
assert_pure_kernel CylindricalMeasure.norm_wienerMap_sub_sq
assert_pure_kernel CylindricalMeasure.continuous_wienerMap_iff
assert_pure_kernel CylindricalMeasure.norm_wienerMap_real
assert_pure_kernel CylindricalMeasure.exists_wienerMap_real
assert_pure_kernel CylindricalMeasure.norm_wienerMap_real_four
assert_pure_kernel CylindricalMeasure.integral_eval_mul_eval_dirac_ne
assert_pure_kernel CylindricalMeasure.ell2Cov_unitSeq
assert_pure_kernel CylindricalMeasure.norm_wienerMap_whiteNoise
assert_pure_kernel CylindricalMeasure.norm_wienerMap_whiteNoise_sq_eq_tsum
assert_pure_kernel CylindricalMeasure.dist_wienerMap_whiteNoise
assert_pure_kernel CylindricalMeasure.wienerMap_whiteNoise_eq_zero_iff
assert_pure_kernel CylindricalMeasure.injective_wienerMap_whiteNoise
assert_pure_kernel CylindricalMeasure.continuous_wienerMap_whiteNoise
assert_pure_kernel CylindricalMeasure.orthonormal_wienerMap_unitSeq
assert_pure_kernel CylindricalMeasure.map_eval_unitSeq_whiteNoise
assert_pure_kernel CylindricalMeasure.not_finiteDimensional_L2_whiteNoise
assert_pure_kernel CylindricalMeasure.norm_wienerMap_unitSeq_ne_rapidSeminorm_one
assert_pure_kernel CylindricalMeasure.whiteNoise_wienerIsometry
assert_pure_kernel GaussianCylindricalMoments.gaussianReal_singleton_ne_half
assert_pure_kernel WeakDual.exists_eq_eval_of_strongDual
assert_pure_kernel CylindricalMeasure.isGaussian_of_extends_gaussian
assert_pure_kernel CylindricalMeasure.wienerMap_eq_zero_iff
assert_pure_kernel CylindricalMeasure.injective_wienerMap_iff
assert_pure_kernel CylindricalMeasure.not_forall_norm_wienerMap_eq_variance
assert_pure_kernel CylindricalMeasure.not_forall_integral_eval_mul_eval_eq
assert_pure_kernel CylindricalMeasure.not_isGaussian_two_point
assert_pure_kernel CylindricalMeasure.isGaussian_whiteNoise
assert_pure_kernel CylindricalMeasure.not_forall_memLp_eval_top_whiteNoise
assert_pure_kernel CylindricalMeasure.not_forall_norm_wienerMap_whiteNoise_eq_weightLp_one

end PhysProof
